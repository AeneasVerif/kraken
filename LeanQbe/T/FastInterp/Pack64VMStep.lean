/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64VMStepSpec
public import LeanQbe.T.FastInterp.Pack64Op
public import LeanQbe.T.FastInterp.Pack64Dec
public import LeanQbe.T.FastInterp.Pack64SuperChain

/-!
# Fuel-Free Packed 8-Byte Bytecode VM Stepper (`Pack64VMStep`)

Pure-Lean packed VM single/super/macro-step flat dispatcher (`stepPacked`, `stepPackedOp`,
`CallBank.execCallKNext`, `CallBank.execRetKNext`, `stepPackCold`, `stepPackLimbStd`) executing
`PackedProg` (`Pack64`) over pre-scaled `pcByte = pc * 8` with `op`-first `pcNext := pcByte +
env.step2` anti-TailMerge dispatch (`1` opcode `jmp *` table, `<= 6` runtime C args, `0`
`@[extern]`/`unsafe`). Re-exports `Pack64VMStepSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

@[expose, always_inline] public def packSext8 (x : UInt64) : Int64 :=
  ((x <<< (56 : UInt8).toUInt64).toInt64) >>> (56 : UInt8).toUInt64.toInt64

@[expose, always_inline] public def packSext8Cmp (a b : UInt64) : Bool :=
  packSext8 b ≤ packSext8 a

@[expose, always_inline] public def packSext64 (sh : UInt8) (x : UInt64) : Int64 :=
  let s := sh.toUInt64
  ((x <<< s).toInt64) >>> s.toInt64

@[expose, always_inline] public def packSet1 (pcNext : USize) (hi mem : ByteArray)
    (bank : CallBank) (hhi : hi.size < USize.size)
    (d : Slot) (v : UInt64) (hd : Frame.SlotOk hi d) : PackOut :=
  .next pcNext (Frame.set hi d v hd hhi) mem bank

@[expose, always_inline] public def packSet2 (pcNext : USize) (hi mem : ByteArray)
    (bank : CallBank) (hhi : hi.size < USize.size)
    (d0 d1 : Slot) (v0 v1 : UInt64)
    (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1) : PackOut :=
  let hi1 := Frame.set hi d0 v0 hd0 hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
  have hd1' : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [hsz1]; exact hd1
  .next pcNext (Frame.set hi1 d1 v1 hd1' (hsz1 ▸ hhi)) mem bank

@[expose, always_inline] public def packBr (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (pcNext : USize) (hi mem : ByteArray) (bank : CallBank) (cond : Bool) : PackOut :=
  if cond then .next (pimm w o hf hz).toUSize hi mem bank
  else .next pcNext hi mem bank

@[expose, always_inline] public def packLdPool (consts : ByteArray) (idx : UInt8)
    (hcb : idx.toNat * 8 + 8 ≤ consts.size) : UInt64 :=
  consts.ugetUInt64LE (idx.toUSize * 8) (pack_u8_mul8_le hcb)

@[expose, always_inline] public def packLdPool16 (consts : ByteArray) (idx : UInt16)
    (hcb : idx.toNat * 8 + 8 ≤ consts.size) : UInt64 :=
  consts.ugetUInt64LE (idx.toUSize * 8) (pack_u16_mul8_le hcb)

public theorem cast_hins {P : Prog} {s : VM.State} {i1 i2 : Instr}
    (heq : i1 = i2) (h : VM.InstrSafe P s i1) : VM.InstrSafe P s i2 :=
  heq ▸ h

public theorem pack_call_arg {P : Prog} {fns : Array FnInfo} (hfns : fns = P.fns)
    {s : VM.State} {fnIdx : UInt32} {ab rb : Slot}
    (h : VM.InstrSafe P s (.call fnIdx ab rb)) :
    fnIdx.toNat < fns.size := by
  cases hfns; exact h.1

public theorem pack_call_slice {P : Prog} {fns : Array FnInfo} (hfns : fns = P.fns)
    {s : VM.State} {fnIdx : UInt32} {ab rb : Slot}
    (h : VM.InstrSafe P s (.call fnIdx ab rb)) :
    Frame.SliceOk s.hi ab (fns[fnIdx.toNat]'(pack_call_arg hfns h)).arity := by
  cases hfns; exact (h.2 h.1).1

public theorem pack_call_ar {P : Prog} {fns : Array FnInfo} (hfns : fns = P.fns)
    {s : VM.State} {fnIdx : UInt32} {ab rb : Slot}
    (h : VM.InstrSafe P s (.call fnIdx ab rb)) :
    (fns[fnIdx.toNat]'(pack_call_arg hfns h)).arity.toNat ≤
      (fns[fnIdx.toNat]'(pack_call_arg hfns h)).numSlots.toNat := by
  cases hfns; exact (h.2 h.1).2

@[expose, always_inline] public def pg1 (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (hi : ByteArray) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk hi (ps1 w o hf hz)) : UInt64 :=
  Frame.get hi (ps1 w o hf hz) hs hhi

@[expose, always_inline] public def pg2 (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (hi : ByteArray) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk hi (ps2 w o hf hz)) : UInt64 :=
  Frame.get hi (ps2 w o hf hz) hs hhi

@[expose, always_inline] public def pg3 (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (hi : ByteArray) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk hi (ps3 w o hf hz)) : UInt64 :=
  Frame.get hi (ps3 w o hf hz) hs hhi

@[expose, always_inline] public def pg4 (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (hi : ByteArray) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk hi (ps4 w o hf hz)) : UInt64 :=
  Frame.get hi (ps4 w o hf hz) hs hhi

@[expose, always_inline] public def pg5 (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (hi : ByteArray) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk hi (ps5 w o hf hz)) : UInt64 :=
  Frame.get hi (ps5 w o hf hz) hs hhi

/-- Out-of-line cold instruction fallback delegating via `env.cold[idx]` directly to
`stepBankAux` and scaling any `.next` PC to `pcByte = pc <<< 3`
(`6` runtime C arguments: `env`, `pc`, `hi`, `mem`, `bank`, `idx`). -/
@[expose, noinline] public def stepPackCold (P : Prog) (env : PackEnv)
    (hfns : env.fns = P.fns) (hct : env.callTables = P.callTables)
    (hfsb : env.fnStackBytes = P.fnStackBytes) (hro : env.roBase = P.roBase)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (idx : UInt32) (hidx : idx.toNat < env.cold.size)
    (hsafe : VM.InstrSafe P ⟨pc, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[idx.toNat]'hidx)) :
    BankOut :=
  have hidx' : idx.toUSize.toNat < env.cold.size := pack_u32_toUSize_lt hidx
  have hsafe' : VM.InstrSafe P ⟨pc, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold.uget idx.toUSize hidx') := by
    simpa [Array.uget, UInt32.toNat_toUSize] using hsafe
  bankOutToByte (stepBankAux P env.fns hfns env.callTables hct env.fnStackBytes hfsb env.roBase hro
    pc hi mem bank hmem hhi hbank (env.cold.uget idx.toUSize hidx') hsafe')

public theorem isCallOrRet_decodeBaseWord (k : BaseKind) (w : ByteArray) (off : USize)
    (hf : off.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) :
    isCallOrRet (decodeBaseWord k w off hf hz) = false := by
  cases k <;> rfl

public theorem stepBank_of_instr_eq {P : Prog} {c : BankCfg} (hc : BankSafe P c)
    {ins : Instr} (heq : P.code.uget c.pc hc.hpc = ins)
    (hins : VM.InstrSafe P c.toState ins) :
    stepBank P c hc =
      stepBankAux P P.fns rfl P.callTables rfl P.fnStackBytes rfl P.roBase rfl
        c.pc c.hi c.mem c.bank hc.hmem hc.hhi hc.hbank ins hins := by
  unfold stepBank
  revert hins
  have heq' : P.code[c.pc.toNat]'hc.hpc = ins := heq
  rw [← heq']
  intro hins'
  rfl

public theorem stepBank_of_baseAux {P : Prog} {pc : USize} {hi mem : ByteArray}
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
  rw [stepBank_of_instr_eq hc hcode (hcode ▸ hc.hins)]
  unfold stepBankAux
  have hcr := isCallOrRet_decodeBaseWord k w off hf hz
  simp only [hcr, ↓reduceDIte]
  rw [stepBankNonCall_eq_stepSafeAux P P.fns rfl pc hi mem hc.hmem hc.hhi _ hcr, haux]
  rfl

public theorem superPair_info {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pc : USize} (hpc : pc.toNat < P.code.size)
    (hf1 : (pc * 8).toNat + 8 ≤ w.size) {k1 k2 : BaseKind}
    (hd : ∃ desc, superDescOfOp? (@pb0 w (pc * 8) hf1) = some desc ∧
      desc.shape = .pair k1 k2)
    (hnc1 : k1.usesConsts = false := by decide) :
    ∃ (_ : pc.toNat + 1 < P.code.size)
      (hf2 : ((pc + 1) * 8).toNat + 8 ≤ w.size),
      @pb0 w ((pc + 1) * 8) hf2 = k2.opcode ∧
      P.code.uget pc hpc =
        decodeBaseWord k1 w (pc * 8) hf1 (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1) := by
  subst hw
  have hm := (checkPacked_sound hchk).1
  obtain ⟨desc, hdesc, hshape⟩ := hd
  have hcode1 : P.code.uget pc hpc =
      decodeBaseWord k1 pp.words (pc * 8) hf1 (checkMeta_words_lt hm) := by
    have hraw := decodeBaseWord_of_checkPacked hchk hpc hdesc (by rw [hshape]; exact hnc1)
    rw [hshape] at hraw
    exact hraw.symm
  have ⟨hwv, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hidx1 : pc.toNat * 8 = (pc * 8).toNat := (pack_pc_mul8_toNat hm hpc).symm
  have hdescW : superDescOfOp? (pp.words[pc.toNat * 8]'(by omega)) = some desc := by
    rw [← pb0_eq_getElem hf1 hidx1]; exact hdesc
  have hmatch := hvs pc.toNat hpc desc hdescW
  rw [hshape] at hmatch
  obtain ⟨_h1Nat, _, _, _, hbyte2⟩ := hmatch
  have hpc1 : (pc + 1).toNat < P.code.size := by
    rw [pack_pc_add1_toNat hm _h1Nat]; exact _h1Nat
  have hf2 : ((pc + 1) * 8).toNat + 8 ≤ pp.words.size := by
    rw [pack_pc_mul8_toNat hm hpc1, hwv]; omega
  have hidx2 : (pc.toNat + 1) * 8 = ((pc + 1) * 8).toNat := by
    rw [pack_pc_mul8_toNat hm hpc1, pack_pc_add1_toNat hm _h1Nat]
  have hop2 : @pb0 pp.words ((pc + 1) * 8) hf2 = k2.opcode := by
    rw [pb0_eq_getElem hf2 hidx2]; exact hbyte2
  exact ⟨_h1Nat, hf2, hop2, hcode1⟩

public theorem superPair_first_align {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pc : USize} (hpc : pc.toNat < P.code.size)
    (hf1 : (pc * 8).toNat + 8 ≤ w.size) {k1 k2 : BaseKind}
    (hd : ∃ desc, superDescOfOp? (@pb0 w (pc * 8) hf1) = some desc ∧
      desc.shape = .pair k1 k2)
    (hbr1 : k1.isFallthrough = false) :
    (simm w (pc * 8) hf1 (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1) &&& 7) = 0 := by
  subst hw
  have hm := (checkPacked_sound hchk).1
  obtain ⟨desc, hdesc, hshape⟩ := hd
  have ⟨hwv, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hidx1 : pc.toNat * 8 = (pc * 8).toNat := (pack_pc_mul8_toNat hm hpc).symm
  have hdescW : superDescOfOp? (pp.words[pc.toNat * 8]'(by omega)) = some desc := by
    rw [← pb0_eq_getElem hf1 hidx1]; exact hdesc
  have hmatch := hvs pc.toNat hpc desc hdescW
  rw [hshape] at hmatch
  obtain ⟨_, _, _, hal1, _⟩ := hmatch
  have hb := hal1 hbr1
  have hget : pp.words[(pc * 8).toNat + 4]'(by omega) =
      pp.words[pc.toNat * 8 + 4]'(by omega) := by
    congr 1; omega
  exact u32_and7_of_lsb_byte (by rw [hget]; exact hb)

public theorem superTriple_info {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pc : USize} (hpc : pc.toNat < P.code.size)
    (hf1 : (pc * 8).toNat + 8 ≤ w.size) {k1 k2 k3 : BaseKind}
    (hd : ∃ desc, superDescOfOp? (@pb0 w (pc * 8) hf1) = some desc ∧
      desc.shape = .triple k1 k2 k3)
    (hnc1 : k1.usesConsts = false := by decide) :
    ∃ (_ : pc.toNat + 2 < P.code.size)
      (hf2 : ((pc + 1) * 8).toNat + 8 ≤ w.size)
      (hf3 : ((pc + 2) * 8).toNat + 8 ≤ w.size),
      @pb0 w ((pc + 1) * 8) hf2 = k2.opcode ∧
      @pb0 w ((pc + 2) * 8) hf3 = k3.opcode ∧
      P.code.uget pc hpc =
        decodeBaseWord k1 w (pc * 8) hf1 (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1) := by
  subst hw
  have hm := (checkPacked_sound hchk).1
  obtain ⟨desc, hdesc, hshape⟩ := hd
  have hcode1 : P.code.uget pc hpc =
      decodeBaseWord k1 pp.words (pc * 8) hf1 (checkMeta_words_lt hm) := by
    have hraw := decodeBaseWord_of_checkPacked hchk hpc hdesc (by rw [hshape]; exact hnc1)
    rw [hshape] at hraw
    exact hraw.symm
  have ⟨hwv, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hidx1 : pc.toNat * 8 = (pc * 8).toNat := (pack_pc_mul8_toNat hm hpc).symm
  have hdescW : superDescOfOp? (pp.words[pc.toNat * 8]'(by omega)) = some desc := by
    rw [← pb0_eq_getElem hf1 hidx1]; exact hdesc
  have hmatch := hvs pc.toNat hpc desc hdescW
  rw [hshape] at hmatch
  obtain ⟨_h2Nat, _, _, _, _, hbyte2, hbyte3⟩ := hmatch
  have hpc1 : (pc + 1).toNat < P.code.size := by
    rw [pack_pc_add1_toNat hm (by omega)]; omega
  have hpc2 : (pc + 2).toNat < P.code.size := by
    rw [pack_pc_add2_toNat hm _h2Nat]; exact _h2Nat
  have hf2 : ((pc + 1) * 8).toNat + 8 ≤ pp.words.size := by
    rw [pack_pc_mul8_toNat hm hpc1, hwv]; omega
  have hf3 : ((pc + 2) * 8).toNat + 8 ≤ pp.words.size := by
    rw [pack_pc_mul8_toNat hm hpc2, hwv]; omega
  have hidx2 : (pc.toNat + 1) * 8 = ((pc + 1) * 8).toNat := by
    rw [pack_pc_mul8_toNat hm hpc1, pack_pc_add1_toNat hm (by omega)]
  have hidx3 : (pc.toNat + 2) * 8 = ((pc + 2) * 8).toNat := by
    rw [pack_pc_mul8_toNat hm hpc2, pack_pc_add2_toNat hm _h2Nat]
  have hop2 : @pb0 pp.words ((pc + 1) * 8) hf2 = k2.opcode := by
    rw [pb0_eq_getElem hf2 hidx2]; exact hbyte2
  have hop3 : @pb0 pp.words ((pc + 2) * 8) hf3 = k3.opcode := by
    rw [pb0_eq_getElem hf3 hidx3]; exact hbyte3
  exact ⟨_h2Nat, hf2, hf3, hop2, hop3, hcode1⟩

public theorem baseWord_code_at_off {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pc' : USize} (hpc' : pc'.toNat < P.code.size)
    (hf' : (pc' * 8).toNat + 8 ≤ w.size) {k : BaseKind}
    (hop : @pb0 w (pc' * 8) hf' = k.opcode)
    (hnc : k.usesConsts = false := by decide) :
    P.code.uget pc' hpc' =
      decodeBaseWord k w (pc' * 8) hf' (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1) := by
  subst hw
  have hdec := decodeWord_of_checkPacked_base hchk hpc' (hop ▸ superDescOfOp?_baseKind k)
  exact decodeBaseWord_of_decodeWord hop hdec hnc

public theorem baseWord_tgt_align_at_off {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pc' : USize} (hpc' : pc'.toNat < P.code.size)
    (hf' : (pc' * 8).toNat + 8 ≤ w.size) {k : BaseKind}
    (hop : @pb0 w (pc' * 8) hf' = k.opcode) (hbr : k.isFallthrough = false) :
    (simm w (pc' * 8) hf' (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1) &&& 7) = 0 := by
  subst hw
  have hdec := decodeWord_of_checkPacked_base hchk hpc' (hop ▸ superDescOfOp?_baseKind k)
  exact decodeBaseWord_tgt_align hop hdec hbr

public theorem superDescOfOp?_some_cases {op : UInt8} {d : SuperDesc}
    (h : superDescOfOp? op = some d) :
    op.toNat ≤ 40 ∨
      op ∈ ([43, 52, 53, 54, 55, 56, 59, 60, 62, 63, 64, 69, 71, 73, 76, 79,
             143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155,
             156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168,
             169, 170, 171, 172, 173] : List UInt8) := by
  have hall : ∀ b : UInt8, (superDescOfOp? b).isSome = true →
      b.toNat ≤ 40 ∨
      b ∈ ([43, 52, 53, 54, 55, 56, 59, 60, 62, 63, 64, 69, 71, 73, 76, 79,
            143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155,
            156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168,
            169, 170, 171, 172, 173] : List UInt8) := by
    intro ⟨b⟩; revert b; decide
  exact hall op (by rw [h]; rfl)

public theorem execCallSp_congr_fns {P : Prog} {fns : Array FnInfo} {fsb : Array UInt32}
    (hfns : fns = P.fns) (hfsb : fsb = P.fnStackBytes)
    (pc : USize) (hi : ByteArray) (bank : CallBank) (fnIdx : UInt32) (ab rb : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (h1 : fnIdx.toNat < fns.size) (h2 : Frame.SliceOk hi ab (fns[fnIdx.toNat]'h1).arity)
    (h3 : (fns[fnIdx.toNat]'h1).arity.toNat ≤ (fns[fnIdx.toNat]'h1).numSlots.toNat)
    (h1' : fnIdx.toNat < P.fns.size) (h2' : Frame.SliceOk hi ab (P.fns[fnIdx.toNat]'h1').arity)
    (h3' : (P.fns[fnIdx.toNat]'h1').arity.toNat ≤ (P.fns[fnIdx.toNat]'h1').numSlots.toNat) :
    CallBank.execCallSp fns fsb pc hi bank fnIdx ab rb hhi hbank h1 h2 h3 =
      CallBank.execCallSp P.fns P.fnStackBytes pc hi bank fnIdx ab rb hhi hbank h1' h2' h3' := by
  revert h1 h2 h3; rw [hfns, hfsb]; intros; rfl

public theorem execCallSp_congr {P : Prog} {fns : Array FnInfo} {fsb : Array UInt32}
    (hfns : fns = P.fns) (hfsb : fsb = P.fnStackBytes)
    (pc : USize) (hi : ByteArray) (bank : CallBank) {f1 f2 : UInt32} (hfeq : f1 = f2)
    (ab rb : Slot) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (h1 : f1.toNat < fns.size) (h2 : Frame.SliceOk hi ab (fns[f1.toNat]'h1).arity)
    (h3 : (fns[f1.toNat]'h1).arity.toNat ≤ (fns[f1.toNat]'h1).numSlots.toNat)
    (h1' : f2.toNat < P.fns.size) (h2' : Frame.SliceOk hi ab (P.fns[f2.toNat]'h1').arity)
    (h3' : (P.fns[f2.toNat]'h1').arity.toNat ≤ (P.fns[f2.toNat]'h1').numSlots.toNat) :
    CallBank.execCallSp fns fsb pc hi bank f1 ab rb hhi hbank h1 h2 h3 =
      CallBank.execCallSp P.fns P.fnStackBytes pc hi bank f2 ab rb hhi hbank h1' h2' h3' := by
  subst hfeq; subst hfns; subst hfsb; rfl

public theorem execRetSp_congr {P : Prog} {fns : Array FnInfo} {fsb : Array UInt32}
    (hfns : fns = P.fns) (hfsb : fsb = P.fnStackBytes)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank) (rb : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (h1 h1' : Frame.SliceOk hi rb bank.retCount)
    (h2 h2' : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount) :
    CallBank.execRetSp fns fsb pc hi mem bank rb hhi hbank h1 h2 =
      CallBank.execRetSp P.fns P.fnStackBytes pc hi mem bank rb hhi hbank h1' h2' := by
  subst hfns; subst hfsb; rfl

public theorem pack_uget_eq {α : Type} {a b : Array α} {i : USize} {j : Nat}
    (hab : a = b) (hij : i.toNat = j) (ha : i.toNat < a.size) (hb : j < b.size) :
    a.uget i ha = b[j]'hb := by
  subst hab; subst hij; rfl

public theorem pack_getElem_congr {α : Type} {a b : Array α} {i j : Nat}
    (hab : a = b) (hij : i = j) (ha : i < a.size) (hb : j < b.size) :
    a[i]'ha = b[j]'hb := by
  subst hab; subst hij; rfl

/-- Zero-allocation, zero-spill CPS tail-call handler for `call` (`opcode 70`), taking strictly
`6` runtime C arguments `(env, w, pcByte, hi, mem, bank)` (`P`/`pp` hidden in `PackLoopInv`). -/
@[expose, specialize, noinline] public def CallBank.execCallK
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 70)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = 70 := hOpEx.2
  have hcall : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (.call (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)) :=
    let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    cast_hins (dec_op70 hOp hdec) hins
  have hpcB : pcByte = (pcByte >>> 3) * 8 := by
    obtain ⟨P, pp, hchk, _, _, hpB⟩ := inv
    exact packHaltsByte_pcByte (checkPacked_sound hchk).1 hpB
  have hlt32 : pcByte.toNat + 8 < 2 ^ 32 := by
    have hz' : w.size < packWordsLimit := hz
    unfold packWordsLimit at hz'; omega
  CallBank.execCallSpByteCPS env.fns env.fnStackBytes pcByte hi bank (pimm w pcByte hf hz)
    (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
    hhi hbank hpcB hlt32 hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2
    fun pc' hi' bank' hEq =>
      have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
        have hm := (checkPacked_sound hchk).1
        have hpcB' := packHaltsByte_pcByte hm hpB
        have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
        have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
        refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
        have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
        subst hpcSame
        refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
        have hdec : decodeWord w env.consts env.cold pcByte hf hz =
            some (P.code.uget (pcByte >>> 3) hc.hpc) := by
          subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcB' hf hOp rfl
        have h := dec_op70 hOp hdec
        have hcall' := cast_hins h hc.hins
        rw [stepBank_of_instr_eq hc h hcall']
        dsimp only [bankOutToByte, stepBankAux, isCallOrRet]
        simp only [Bool.true_eq_false, ↓reduceDIte]
        have hce := execCallSp_congr_fns hfns hfsb
          (pcByte >>> 3) hi bank (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
          hc.hhi hc.hbank hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2
          hcall'.1 (hcall'.2 hcall'.1).1 (hcall'.2 hcall'.1).2
        rw [hce.symm.trans hEq]
      k env w (pc' <<< 3) hi' mem bank' hn'.1 hn'.2

/-- Zero-allocation 6-arg CPS tail-call wrapper for `call` (`opcode 70`) accepting
`pcNext = pcByte + 8` so `pcByte` stays dead across `runPackedLoop`'s flat dispatch switch. -/
@[expose, specialize, noinline] public def CallBank.execCallKNext
    (env : PackEnv) (w : ByteArray) (pcNext : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w (pcNext - 8) hi mem bank)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = 70)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcNext - 8, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  CallBank.execCallK env w (pcNext - 8) hi mem bank inv hOpEx k

/-- Zero-allocation, zero-spill CPS tail-call handler for `callTable` (`opcode 131`), taking
strictly `6` runtime C arguments `(env, w, pcByte, hi, mem, bank)`. -/
@[expose, specialize, noinline] public def CallBank.execCallTableK
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = callTableOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = callTableOpcode := hOpEx.2
  let imm := pimm w pcByte hf hz
  let tblIdx := imm &&& 0xffff
  have hct : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (.callTable tblIdx (ps1 w pcByte hf hz) (ps2 w pcByte hf hz) (ps3 w pcByte hf hz)
        ((imm >>> 16) &&& 0xff).toUInt16 (imm >>> 24).toUInt16) :=
    let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    cast_hins (dec_op131 hOp hdec) hins
  have htbl' : tblIdx.toUSize.toNat < env.callTables.size := by
    rw [VM.u32_toUSize_toNat]; exact hct.2.1
  let tbl := env.callTables.uget tblIdx.toUSize htbl'
  have htblEq : tbl = env.callTables[tblIdx.toNat]'hct.2.1 :=
    pack_uget_eq rfl (VM.u32_toUSize_toNat tblIdx) htbl' hct.2.1
  let vidx := pg1 w pcByte hf hz hi hhi hct.1
  have hv := hct.2.2 hhi hct.1 hct.2.1
  have hv32 : vidx.toNat < 2 ^ 32 := hv.1
  have hv' : vidx.toUSize.toNat < tbl.size := by
    rw [VM.u64_toUSize_toNat_of_lt hv32, htblEq]; exact hv.2.1
  let fnIdx := tbl.uget vidx.toUSize hv'
  have hfnEq : fnIdx = (env.callTables[tblIdx.toNat]'hct.2.1)[vidx.toNat]'hv.2.1 :=
    pack_uget_eq htblEq (VM.u64_toUSize_toNat_of_lt hv32) hv' hv.2.1
  have hfs := hv.2.2 hv.2.1
  have hcal := hfs.2 hfs.1
  have hfn : fnIdx.toNat < env.fns.size := by rw [hfnEq]; exact hfs.1
  have hcalEq : env.fns[fnIdx.toNat]'hfn =
      env.fns[((env.callTables[tblIdx.toNat]'hct.2.1)[vidx.toNat]'hv.2.1).toNat]'hfs.1 :=
    pack_getElem_congr rfl (congrArg UInt32.toNat hfnEq) hfn hfs.1
  have hpcB : pcByte = (pcByte >>> 3) * 8 := by
    obtain ⟨P, pp, hchk, _, _, hpB⟩ := inv
    exact packHaltsByte_pcByte (checkPacked_sound hchk).1 hpB
  have hlt32 : pcByte.toNat + 8 < 2 ^ 32 := by
    have hz' : w.size < packWordsLimit := hz
    unfold packWordsLimit at hz'; omega
  CallBank.execCallSpByteCPS env.fns env.fnStackBytes pcByte hi bank fnIdx
    (ps2 w pcByte hf hz) (ps3 w pcByte hf hz)
    hhi hbank hpcB hlt32 hfn (hcalEq ▸ hcal.2.2.1) (hcalEq ▸ hcal.2.2.2)
    fun pc' hi' bank' hEq =>
      have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
        have hm := (checkPacked_sound hchk).1
        have hpcB' := packHaltsByte_pcByte hm hpB
        have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
        have hcts : env.callTables = P.callTables := henv ▸ checkMeta_callTables_eq hm
        have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
        refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
        have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
        subst hpcSame
        refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
        have hdec : decodeWord w env.consts env.cold pcByte hf hz =
            some (P.code.uget (pcByte >>> 3) hc.hpc) := by
          subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcB' hf hOp rfl
        have h := dec_op131 hOp hdec
        have hct' := cast_hins h hc.hins
        rw [stepBank_of_instr_eq hc h hct']
        dsimp only [BankCfg.toState] at hct' ⊢
        rw [stepBankAux_callTable_eq]
        have hfnEqP : fnIdx =
            (P.callTables[tblIdx.toNat]'hct'.2.1)[
              (Frame.get hi (ps1 w pcByte hf hz) hct'.1 hc.hhi).toNat]'(
              hct'.2.2 hc.hhi hct'.1 hct'.2.1).2.1 :=
          hfnEq.trans (pack_getElem_congr (pack_getElem_congr hcts rfl _ _) rfl _ _)
        have hce := execCallSp_congr hfns hfsb
          (pcByte >>> 3) hi bank hfnEqP (ps2 w pcByte hf hz) (ps3 w pcByte hf hz)
          hc.hhi hc.hbank hfn (hcalEq ▸ hcal.2.2.1) (hcalEq ▸ hcal.2.2.2)
          ((hct'.2.2 hc.hhi hct'.1 hct'.2.1).2.2 _).1
          ((((hct'.2.2 hc.hhi hct'.1 hct'.2.1).2.2 _).2 _).2.2.1)
          ((((hct'.2.2 hc.hhi hct'.1 hct'.2.1).2.2 _).2 _).2.2.2)
        have hce' := hce.symm.trans hEq
        exact (congrArg (fun r : USize × ByteArray × CallBank =>
          BankOut.next (r.1 <<< 3) r.2.1 mem r.2.2) hce').symm
      k env w (pc' <<< 3) hi' mem bank' hn'.1 hn'.2

/-- Zero-allocation 6-arg CPS tail-call wrapper for `callTable` (`opcode 131`) accepting
`pcNext = pcByte + 8` so `pcByte` stays dead across `runPackedLoop`'s flat dispatch switch. -/
@[expose, specialize, noinline] public def CallBank.execCallTableKNext
    (env : PackEnv) (w : ByteArray) (pcNext : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w (pcNext - 8) hi mem bank)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = callTableOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcNext - 8, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  CallBank.execCallTableK env w (pcNext - 8) hi mem bank inv hOpEx k

/-- Zero-allocation, zero-spill CPS tail-call handler for `ret` (`opcode 68`), taking strictly
`6` runtime C arguments `(env, w, pcByte, hi, mem, bank)` (`P`/`pp` hidden in `PackLoopInv`). -/
@[expose, specialize, noinline] public def CallBank.execRetK
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 68)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = 68 := hOpEx.2
  have hret : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (.ret (ps1 w pcByte hf hz)) :=
    let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    cast_hins (dec_op68 hOp hdec) hins
  CallBank.execRetSpByteCPS env.fns env.fnStackBytes pcByte hi mem bank
    (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2
    (fun rs mem' _ => (rs, mem'))
    (fun pcByte' hi' mem' bank' hEx =>
      have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
        obtain ⟨pc', rfl, hEq⟩ := hEx
        have hm := (checkPacked_sound hchk).1
        have hpcB := packHaltsByte_pcByte hm hpB
        have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
        have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
        refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
        have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
        subst hpcSame
        refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
        have hdec : decodeWord w env.consts env.cold pcByte hf hz =
            some (P.code.uget (pcByte >>> 3) hc.hpc) := by
          subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcB hf hOp rfl
        have h := dec_op68 hOp hdec
        rw [stepBank_of_instr_eq hc h (cast_hins h hc.hins)]
        dsimp only [stepBankAux, isCallOrRet]
        simp only [Bool.true_eq_false, ↓reduceDIte]
        have hre := execRetSp_congr hfns hfsb (pcByte >>> 3) hi mem bank
          (ps1 w pcByte hf hz) hc.hhi hc.hbank hret.1 hret.1 hret.2 hret.2
        rw [← hre, hEq]; rfl
      k env w pcByte' hi' mem' bank' hn'.1 hn'.2)

/-- Zero-allocation 6-arg CPS tail-call wrapper for `ret` (`opcode 68`) accepting
`pcNext = pcByte + 8` so `pcByte` stays dead across `runPackedLoop`'s flat dispatch switch. -/
@[expose, specialize, noinline] public def CallBank.execRetKNext
    (env : PackEnv) (w : ByteArray) (pcNext : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w (pcNext - 8) hi mem bank)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = 68)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcNext - 8, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  CallBank.execRetK env w (pcNext - 8) hi mem bank inv hOpEx k

/-- Out-of-line unpacked cold `call` (`opcode 70`) slow-path handler returning `BankOut` in-frame
(`stackActive`, `frames`/`ctl` growth, small parked buffer, overflow, or `arity ∉ {1, 2, 3}`).
Taking unpacked `CallBank` fields prevents LCNF eta-reusing `bank` on `else`, guaranteeing zero
`lean_inc`/`lean_dec` on the exclusive inline fast path. -/
@[expose, noinline] public def CallBank.execCallSlowU
    (env : @& PackEnv) (w : @& ByteArray) (pcNext : USize) (hi mem : ByteArray)
    (frames : Array ByteArray) (ctl : ByteArray) (overflow : List VM.SavedFrame)
    (depth : USize) (retCount : UInt16) (sp : UInt64)
    (inv : PackLoopInv env w (pcNext - 8) hi mem ⟨frames, ctl, overflow, depth, retCount, sp⟩)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = 70) : BankOut :=
  let pcByte := pcNext - 8
  let bank : CallBank := ⟨frames, ctl, overflow, depth, retCount, sp⟩
  have hp := packLoopInv_props inv
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = 70 := hOpEx.2
  have hcall : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (.call (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)) :=
    let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    cast_hins (dec_op70 hOp hdec) hins
  have hpcB : pcByte = (pcByte >>> 3) * 8 := by
    obtain ⟨P, pp, hchk, _, _, hpB⟩ := inv
    exact packHaltsByte_pcByte (checkPacked_sound hchk).1 hpB
  have hlt32 : pcByte.toNat + 8 < 2 ^ 32 := by
    have hz' : w.size < packWordsLimit := hz
    unfold packWordsLimit at hz'; omega
  CallBank.execCallSpByteCPS env.fns env.fnStackBytes pcByte hi bank (pimm w pcByte hf hz)
    (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
    hhi hbank hpcB hlt32 hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2
    fun pc' hi' bank' _ => .next (pc' <<< 3) hi' mem bank'

/-- Out-of-line 6-arg `callTable` (`opcode 131`) handler returning `BankOut` in-frame. -/
@[expose, noinline] public def CallBank.execCallTableDirect
    (env : @& PackEnv) (w : @& ByteArray) (pcNext : USize)
    (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w (pcNext - 8) hi mem bank)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = callTableOpcode) : BankOut :=
  let pcByte := pcNext - 8
  have hp := packLoopInv_props inv
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = callTableOpcode := hOpEx.2
  let imm := pimm w pcByte hf hz
  let tblIdx := imm &&& 0xffff
  have hct : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (.callTable tblIdx (ps1 w pcByte hf hz) (ps2 w pcByte hf hz) (ps3 w pcByte hf hz)
        ((imm >>> 16) &&& 0xff).toUInt16 (imm >>> 24).toUInt16) :=
    let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    cast_hins (dec_op131 hOp hdec) hins
  have htbl' : tblIdx.toUSize.toNat < env.callTables.size := by
    rw [VM.u32_toUSize_toNat]; exact hct.2.1
  let tbl := env.callTables.uget tblIdx.toUSize htbl'
  have htblEq : tbl = env.callTables[tblIdx.toNat]'hct.2.1 :=
    pack_uget_eq rfl (VM.u32_toUSize_toNat tblIdx) htbl' hct.2.1
  let vidx := pg1 w pcByte hf hz hi hhi hct.1
  have hv := hct.2.2 hhi hct.1 hct.2.1
  have hv32 : vidx.toNat < 2 ^ 32 := hv.1
  have hv' : vidx.toUSize.toNat < tbl.size := by
    rw [VM.u64_toUSize_toNat_of_lt hv32, htblEq]; exact hv.2.1
  let fnIdx := tbl.uget vidx.toUSize hv'
  have hfnEq : fnIdx = (env.callTables[tblIdx.toNat]'hct.2.1)[vidx.toNat]'hv.2.1 :=
    pack_uget_eq htblEq (VM.u64_toUSize_toNat_of_lt hv32) hv' hv.2.1
  have hfs := hv.2.2 hv.2.1
  have hcal := hfs.2 hfs.1
  have hfn : fnIdx.toNat < env.fns.size := by rw [hfnEq]; exact hfs.1
  have hcalEq : env.fns[fnIdx.toNat]'hfn =
      env.fns[((env.callTables[tblIdx.toNat]'hct.2.1)[vidx.toNat]'hv.2.1).toNat]'hfs.1 :=
    pack_getElem_congr rfl (congrArg UInt32.toNat hfnEq) hfn hfs.1
  have hpcB : pcByte = (pcByte >>> 3) * 8 := by
    obtain ⟨P, pp, hchk, _, _, hpB⟩ := inv
    exact packHaltsByte_pcByte (checkPacked_sound hchk).1 hpB
  have hlt32 : pcByte.toNat + 8 < 2 ^ 32 := by
    have hz' : w.size < packWordsLimit := hz
    unfold packWordsLimit at hz'; omega
  CallBank.execCallSpByteCPS env.fns env.fnStackBytes pcByte hi bank fnIdx
    (ps2 w pcByte hf hz) (ps3 w pcByte hf hz)
    hhi hbank hpcB hlt32 hfn (hcalEq ▸ hcal.2.2.1) (hcalEq ▸ hcal.2.2.2)
    fun pc' hi' bank' _ => .next (pc' <<< 3) hi' mem bank'

/-- Out-of-line unpacked cold `ret` (`opcode 68`) slow-path handler returning `BankOut` in-frame
(`.done` exit, max-depth/overflow, huge uncached frame, or `retCount > 1`). Taking unpacked
`CallBank` fields guarantees zero `lean_inc`/`lean_dec` on the exclusive inline fast path. -/
@[expose, noinline] public def CallBank.execRetSlowU
    (env : @& PackEnv) (w : @& ByteArray) (pcNext : USize) (hi mem : ByteArray)
    (frames : Array ByteArray) (ctl : ByteArray) (overflow : List VM.SavedFrame)
    (depth : USize) (retCount : UInt16) (sp : UInt64)
    (inv : PackLoopInv env w (pcNext - 8) hi mem ⟨frames, ctl, overflow, depth, retCount, sp⟩)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = 68) : BankOut :=
  let pcByte := pcNext - 8
  let bank : CallBank := ⟨frames, ctl, overflow, depth, retCount, sp⟩
  have hp := packLoopInv_props inv
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = 68 := hOpEx.2
  have hret : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (.ret (ps1 w pcByte hf hz)) :=
    let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    cast_hins (dec_op68 hOp hdec) hins
  CallBank.execRetSpByteCPS env.fns env.fnStackBytes pcByte hi mem bank
    (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2
    (fun rs mem' _ => .done rs mem')
    (fun pcByte' hi' mem' bank' _ => .next pcByte' hi' mem' bank')

/-- `PackLoopInv`-based cold fallback (`0` `P`/`pp` params, eq to `stepPackCold`). -/
@[expose, noinline] public def stepPackColdInv (env : @& PackEnv) (pc : USize)
    (hi mem : ByteArray) (bank : CallBank)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (idx : UInt32) (hidx : idx.toNat < env.cold.size)
    (hsafe : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pc, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[idx.toNat]'hidx)) : BankOut :=
  have hidx' : idx.toUSize.toNat < env.cold.size := pack_u32_toUSize_lt hidx
  have hsafe' : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, env.fnStackBytes, 0, env.roBase⟩
      ⟨pc, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold.uget idx.toUSize hidx') := by
    refine instrSafe_congr_fns (P1 := ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩) rfl rfl ?_
    simpa [Array.uget, UInt32.toNat_toUSize] using hsafe
  bankOutToByte (stepBankAux ⟨#[], env.fns, #[], env.callTables, env.fnStackBytes, 0, env.roBase⟩
    env.fns rfl env.callTables rfl env.fnStackBytes rfl env.roBase rfl
    pc hi mem bank hmem hhi hbank (env.cold.uget idx.toUSize hidx') hsafe')

public theorem stepPackCold_eq_bankOutToByte {P : Prog} {env : PackEnv}
    (hfns : env.fns = P.fns) (hct : env.callTables = P.callTables)
    (hfsb : env.fnStackBytes = P.fnStackBytes) (hro : env.roBase = P.roBase)
    {c : BankCfg} (hc : BankSafe P c)
    {idx : UInt32} (hidx : idx.toNat < env.cold.size)
    (heq : env.cold[idx.toNat]'hidx = P.code.uget c.pc hc.hpc)
    (hsafe : VM.InstrSafe P c.toState (env.cold[idx.toNat]'hidx)) :
    stepPackCold P env hfns hct hfsb hro c.pc c.hi c.mem c.bank hc.hmem hc.hhi hc.hbank
      idx hidx hsafe =
      bankOutToByte (stepBank P c hc) := by
  unfold stepPackCold
  have h1 : P.code.uget c.pc hc.hpc = env.cold.uget idx.toUSize (pack_u32_toUSize_lt hidx) := by
    simpa [Array.uget, UInt32.toNat_toUSize] using heq.symm
  rw [stepBank_of_instr_eq hc h1 (by simpa [Array.uget, UInt32.toNat_toUSize] using hsafe)]
  cases env
  dsimp only at hfns hct hfsb hro hsafe ⊢
  subst hfns; subst hct; subst hfsb; subst hro
  rfl

public theorem callBankOk_head_ret0 {bank : CallBank} (hbank : CallBankOk bank)
    (hrc : bank.retCount = 0) :
    match bank.toStack with
    | [] => True
    | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount := by
  have hslice0 : ∀ (hi : ByteArray) (rb : UInt16), Frame.SliceOk hi rb bank.retCount := by
    intro hi rb
    rw [hrc]
    exact ⟨by have := rb.toNat_lt; change rb.toNat + 0 ≤ 65536; omega, fun _ hi0 => by cases hi0⟩
  cases hts : bank.toStack with
  | nil => trivial
  | cons s rest =>
    refine ⟨?_, hslice0 s.hi s.retBase⟩
    unfold CallBank.toStack at hts
    cases hov : bank.overflow with
    | cons sf ovRest =>
      rw [hov] at hts
      simp only [List.cons_append, List.cons.injEq] at hts
      rcases hts with ⟨rfl, _⟩
      exact hbank.2.2.2.2.2.1 sf (hov ▸ List.Mem.head ovRest)
    | nil =>
      rw [hov, List.nil_append] at hts
      have hfd_lt : flatDepth bank.depth < bank.frames.size := hbank.2.1
      cases hd : flatDepth bank.depth with
      | zero => rw [hd] at hts; cases hts
      | succ d =>
        rw [hd] at hts
        simp only [flatStack, List.cons.injEq] at hts
        rcases hts with ⟨rfl, _⟩
        dsimp only
        have hdlt : d < bank.frames.size := by omega
        simp only [Array.getD, hdlt, ↓reduceDIte]
        exact hbank.2.2.2.2.1 d hdlt

/-! ## Out-of-Line Macro-Kernel Dispatchers (`130 = StdKernel`) -/

/-- Out-of-line unified stdlib kernel macro-op dispatcher (`opcode 130`, `6` runtime C args:
`env, w, pcByte, hi, mem, bank`). Dispatches `MemKernel`, `LimbAddKernel`, `ScanKernel`,
`Leb128Kernel`, `MemBitKernel`, `IndirectScanKernel`, `SortShiftKernel`, and `AddMulKernel`
directly via `env.stdKernels[kIdx]`, preserving bit-exact `VM.runSafeSlow` equality. -/
@[expose, noinline] public def stepPackLimbStd (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = mkPackEnv pp)
    (w : @& ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size)
    (hOp : pb0 w hf = stdKernelOpcode) : BankOut :=
  have hm := (checkPacked_sound hchk).1
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hpcB := packHaltsByte_pcByte hm hp
  have hs := packHaltsByte_bankSafe hm hp
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hct : env.callTables = P.callTables := henv ▸ checkMeta_callTables_eq hm
  have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
  have hro : env.roBase = P.roBase := henv ▸ checkMeta_roBase_eq hm
  let coldFallback (hi' mem' : ByteArray) (hhiEq : hi' = hi) (hmemEq : mem' = mem) : BankOut :=
    have hdec : decodeWord w env.consts env.cold pcByte hf hz =
        some (P.code.uget (pcByte >>> 3) hs.hpc) := by
      subst henv; exact decodeBase_of_op_byte hchk hw hs.hpc hpcB hf hOp rfl
    have hidx := decodeWord_stdKernel_bound hOp hdec
    have hsafe : VM.InstrSafe P ⟨pcByte >>> 3, hi', mem', bank.toStack, bank.retCount⟩
        (env.cold[(pimm w pcByte hf hz).toNat]'hidx) := by
      subst hhiEq; subst hmemEq
      exact cast_hins (decodeWord_stdKernel_ins hOp hdec).symm hs.hins
    stepPackCold P env hfns hct hfsb hro (pcByte >>> 3) hi' mem' bank (hmemEq ▸ hs.hmem)
      (hhiEq ▸ hs.hhi) hs.hbank (pimm w pcByte hf hz) hidx hsafe
  have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
  have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = stdKernelOpcode := by
    subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
  have hstd := checkPacked_stdKernel_sound hchk hs.hpc hOp'
  let kIdxU := (pfn23 w pcByte hf hz).toUSize
  have hk : kIdxU.toNat < env.stdKernels.size := by
    have h1 : (pfn23 w pcByte hf hz).toNat < env.stdKernels.size := by
      subst henv; subst hw
      rw [pfn23_off_eq hpcB hf hf' hz]
      exact hstd.1
    simpa [kIdxU, UInt16.toNat_toUSize] using h1
  let ent := env.stdKernels.uget kIdxU hk
  have hentEq : ent =
      pp.stdKernels[(pfn23 pp.words ((pcByte >>> 3) * 8) hf'
        (checkMeta_words_lt hm)).toNat]'hstd.1 := by
    subst henv; subst hw
    have hki : kIdxU.toNat =
        (pfn23 pp.words ((pcByte >>> 3) * 8) hf' (checkMeta_words_lt hm)).toNat := by
      simp only [kIdxU, UInt16.toNat_toUSize, pfn23_off_eq hpcB hf hf' (checkMeta_words_lt hm)]
    simp only [ent, Array.uget, hki, mkPackEnv]
  have hfn : ent.fnIdx.toUSize.toNat < env.fns.size := by
    rw [hfns, UInt32.toNat_toUSize, hentEq]
    exact hstd.2.2.1
  let fn := env.fns.uget ent.fnIdx.toUSize hfn
  match hrun : execStdKernelHi ent.desc hi mem hs.hhi with
  | .ok exitOff hi' mem' =>
    .next ((UInt32.ofNat (fn.entry.toNat + exitOff)).toUSize <<< 3) hi' mem' bank
  | .fallback hi' mem' =>
    have hEq := execStdKernelHi_fallback_eq hrun
    coldFallback hi' mem' hEq.1 hEq.2

/-- Whole-function guarded `Pack64Float64` macro-op step (`opcode 130`, `subop = 8`).
Executes pure-integer bit-exact `float64BankStep` (`f64u_add` / `f64u_mul`) on validated canonical
entries (proved bit-exact in `Pack64Float64Lemmas.stepPackFloat64_refines`); falls back to
`stepPackCold` on guard failure. -/
@[expose, noinline] public def stepPackFloat64 (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = mkPackEnv pp)
    (w : @& ByteArray) (hw : w = pp.words)
    (op : Float64Op) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size)
    (hOp : pb0 w hf = stdKernelOpcode)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount) :
    BankOut :=
  have hm := (checkPacked_sound hchk).1
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hpcB := packHaltsByte_pcByte hm hp
  have hs := packHaltsByte_bankSafe hm hp
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hct : env.callTables = P.callTables := henv ▸ checkMeta_callTables_eq hm
  have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
  have hro : env.roBase = P.roBase := henv ▸ checkMeta_roBase_eq hm
  match float64BankStep op hi mem bank hs.hhi hs.hbank hstk with
  | some out => bankOutToByte out
  | none =>
    have hdec : decodeWord w env.consts env.cold pcByte hf hz =
        some (P.code.uget (pcByte >>> 3) hs.hpc) := by
      subst henv; exact decodeBase_of_op_byte hchk hw hs.hpc hpcB hf hOp rfl
    have hidx := decodeWord_stdKernel_bound hOp hdec
    have hsafe := cast_hins (decodeWord_stdKernel_ins hOp hdec).symm hs.hins
    stepPackCold P env hfns hct hfsb hro (pcByte >>> 3) hi mem bank hs.hmem hs.hhi hs.hbank
      (pimm w pcByte hf hz) hidx hsafe

/-- `PackLoopInv`-based stdlib kernel dispatcher (`0` `P`/`pp` params, 6 C args). -/
@[expose, noinline] public def stepPackLimbStdInv (env : PackEnv) (w : @& ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size) (hOp : pb0 w hf = stdKernelOpcode) : BankOut :=
  have hp := packLoopInv_props inv
  have hmem : mem.size < USize.size := hp.1
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  let coldFallback (hi' mem' : ByteArray) (hhiEq : hi' = hi) (hmemEq : mem' = mem) : BankOut :=
    have hidx : (pimm w pcByte hf hz).toNat < env.cold.size :=
      let ⟨_, hdec, _⟩ := packLoopInv_decBase inv hOp rfl
      decodeWord_stdKernel_bound hOp hdec
    have hsafe : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
        ⟨pcByte >>> 3, hi', mem', bank.toStack, bank.retCount⟩
        (env.cold[(pimm w pcByte hf hz).toNat]'hidx) := by
      subst hhiEq; subst hmemEq
      obtain ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
      exact cast_hins (decodeWord_stdKernel_ins hOp hdec).symm hins
    stepPackColdInv env (pcByte >>> 3) hi' mem' bank (hmemEq ▸ hmem) (hhiEq ▸ hhi) hbank
      (pimm w pcByte hf hz) hidx hsafe
  let kIdxU := (pfn23 w pcByte hf hz).toUSize
  have hk : kIdxU.toNat < env.stdKernels.size := by
    obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
    have hm := (checkPacked_sound hchk).1
    have hpcB := packHaltsByte_pcByte hm hpB
    have hs := packHaltsByte_bankSafe hm hpB
    have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
    have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = stdKernelOpcode := by
      subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
    have hstd := checkPacked_stdKernel_sound hchk hs.hpc hOp'
    have h1 : (pfn23 w pcByte hf hz).toNat < env.stdKernels.size := by
      subst henv; subst hw
      rw [pfn23_off_eq hpcB hf hf' hz]
      exact hstd.1
    simpa [kIdxU, UInt16.toNat_toUSize] using h1
  let ent := env.stdKernels.uget kIdxU hk
  have hfn : ent.fnIdx.toUSize.toNat < env.fns.size := by
    obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
    have hm := (checkPacked_sound hchk).1
    have hpcB := packHaltsByte_pcByte hm hpB
    have hs := packHaltsByte_bankSafe hm hpB
    have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
    have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
    have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = stdKernelOpcode := by
      subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
    have hstd := checkPacked_stdKernel_sound hchk hs.hpc hOp'
    have hentEq : ent =
        pp.stdKernels[(pfn23 pp.words ((pcByte >>> 3) * 8) hf'
          (checkMeta_words_lt hm)).toNat]'hstd.1 := by
      subst henv; subst hw
      have hki : kIdxU.toNat =
          (pfn23 pp.words ((pcByte >>> 3) * 8) hf' (checkMeta_words_lt hm)).toNat := by
        simp only [kIdxU, UInt16.toNat_toUSize, pfn23_off_eq hpcB hf hf' (checkMeta_words_lt hm)]
      simp only [ent, Array.uget, hki, mkPackEnv]
    rw [hfns, UInt32.toNat_toUSize, hentEq]
    exact hstd.2.2.1
  let fn := env.fns.uget ent.fnIdx.toUSize hfn
  match hrun : execStdKernelHi ent.desc hi mem hhi with
  | .ok exitOff hi' mem' =>
    .next ((UInt32.ofNat (fn.entry.toNat + exitOff)).toUSize <<< 3) hi' mem' bank
  | .fallback hi' mem' =>
    have hEq := execStdKernelHi_fallback_eq hrun
    coldFallback hi' mem' hEq.1 hEq.2

/-! ## STLF-Free Register-Forwarded Superinstruction Bridge Lemmas -/

public theorem instrSafe_decodeBaseWord_prog {P1 P2 : Prog} (k : BaseKind) (w : ByteArray)
    (off : USize) (hf : off.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) {s : VM.State}
    (h : VM.InstrSafe P1 s (decodeBaseWord k w off hf hz)) :
    VM.InstrSafe P2 s (decodeBaseWord k w off hf hz) := by
  cases k <;> exact h

public theorem packLoopInv_chain2 {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank)
    {hf1 : pcByte.toNat + 8 ≤ w.size} {op : UInt8} (hOp : pb0 w hf1 = op)
    {k1 k2 : BaseKind} {ch : SuperChain} {sd : UInt8}
    (hdesc : superDescOfOp? op = some ⟨op, .pair k1 k2, ch, sd⟩)
    (hnc1 : k1.usesConsts = false := by decide)
    (hnc2 : k2.usesConsts = false := by decide) :
    Chain2Inv w pcByte hi mem k1 k2 ch := by
  obtain ⟨P, pp, hchk, _, hw, hpB⟩ := inv
  have hm := (checkPacked_sound hchk).1
  exact ⟨hnc2, P, pp, bank, hchk, hw, packHaltsByte_pcByte hm hpB, packHaltsByte_bankHalts hm hpB,
    hf1, ⟨op, .pair k1 k2, ch, sd⟩, hOp ▸ hdesc, rfl, rfl, hnc1⟩

public theorem packLoopInv_chain2C8 {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank)
    {hf1 : pcByte.toNat + 8 ≤ w.size} {op : UInt8} (hOp : pb0 w hf1 = op)
    {k1 k2 : BaseKind} {op2 : UInt8} {ch : SuperChain} {sd : UInt8}
    (hdesc : superDescOfOp? op = some ⟨op, .pair k1 k2, ch, sd⟩)
    (hop2 : k2.opcode = op2 := by rfl)
    (hnc1 : k1.usesConsts = false := by decide) :
    Chain2C8Inv env.consts w pcByte hi mem k1 op2 ch := by
  obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
  have hm := (checkPacked_sound hchk).1
  exact ⟨P, pp, bank, hchk, congrArg PackEnv.consts henv, hw, packHaltsByte_pcByte hm hpB,
    packHaltsByte_bankHalts hm hpB, hf1, ⟨op, .pair k1 k2, ch, sd⟩, k2, hOp ▸ hdesc, rfl, hop2,
    rfl, hnc1⟩

public theorem packLoopInv_chain2C8First {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank)
    {hf1 : pcByte.toNat + 8 ≤ w.size} {op : UInt8} (hOp : pb0 w hf1 = op)
    {k2 : BaseKind} {ch : SuperChain} {sd : UInt8}
    (hdesc : superDescOfOp? op = some ⟨op, .pair .jtstC8 k2, ch, sd⟩)
    (hnc2 : k2.usesConsts = false := by decide) :
    Chain2C8FirstInv env.consts w pcByte hi mem k2 ch := by
  obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
  have hm := (checkPacked_sound hchk).1
  exact ⟨hnc2, P, pp, bank, hchk, congrArg PackEnv.consts henv, hw, packHaltsByte_pcByte hm hpB,
    packHaltsByte_bankHalts hm hpB, hf1, ⟨op, .pair .jtstC8 k2, ch, sd⟩, hOp ▸ hdesc, rfl, rfl⟩

public theorem packLoopInv_chain3 {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank)
    {hf1 : pcByte.toNat + 8 ≤ w.size} {op : UInt8} (hOp : pb0 w hf1 = op)
    {k1 k2 k3 : BaseKind} {ch : SuperChain} {sd : UInt8}
    (hdesc : superDescOfOp? op = some ⟨op, .triple k1 k2 k3, ch, sd⟩)
    (hnc1 : k1.usesConsts = false := by decide)
    (hnc2 : k2.usesConsts = false := by decide) (hnc3 : k3.usesConsts = false := by decide) :
    Chain3Inv w pcByte hi mem k1 k2 k3 ch := by
  obtain ⟨P, pp, hchk, _, hw, hpB⟩ := inv
  have hm := (checkPacked_sound hchk).1
  exact ⟨hnc2, hnc3, P, pp, bank, hchk, hw, packHaltsByte_pcByte hm hpB,
    packHaltsByte_bankHalts hm hpB, hf1, ⟨op, .triple k1 k2 k3, ch, sd⟩, hOp ▸ hdesc, rfl, rfl,
    hnc1⟩

public theorem packLoopInv_op_safe {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank)
    {hf : pcByte.toNat + 8 ≤ w.size} {hz : w.size < packWordsLimit}
    {op : UInt8} (hOp : pb0 w hf = op) (hns : superDescOfOp? op = none)
    {ins : Instr}
    (hdec : ∀ ins0, decodeWord w env.consts env.cold pcByte hf hz = some ins0 → ins0 = ins) :
    VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩ ins := by
  obtain ⟨ins0, hd, hs⟩ := packLoopInv_decBase inv hOp hns
  exact hdec ins0 hd ▸ hs

public theorem packLoopInv_op_prop {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank)
    {hf : pcByte.toNat + 8 ≤ w.size} {hz : w.size < packWordsLimit}
    {op : UInt8} (hOp : pb0 w hf = op) (hns : superDescOfOp? op = none) {Q : Prop}
    (hf_q : ∀ ins0, decodeWord w env.consts env.cold pcByte hf hz = some ins0 → Q) : Q := by
  obtain ⟨ins0, hd, _⟩ := packLoopInv_decBase inv hOp hns
  exact hf_q ins0 hd

/-! ## Flat 256-Way `PackOp` Single-Switch Dispatch (`stepPacked`) -/

/-- Module-local `@[noinline]` `UInt8 → PackOp` decoder sharing `PackOp.ofByteBody` so both
single-TU `Pack64VMStep.c` and ThinLTO `Pack64VMStep + Pack64VM` builds fold it to `zext i8`
with zero external calls and zero `Pack64Op` link dependency. -/
@[expose, noinline] public def packOpOfByte (b : UInt8) : PackOp :=
  PackOp.ofByteBody b

section PackArms
variable (w : ByteArray) (o pcNext : USize) (hi mem : ByteArray) (bank : CallBank)
  (hf : o.toNat + 8 ≤ w.size) (hhi : hi.size < USize.size) (hz : w.size < packWordsLimit)

@[expose, always_inline] public def packBinRR
    (h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) ∧
      Frame.SlotOk hi (ps3 w o hf hz)) (f : UInt64 → UInt64 → UInt64) : PackOut :=
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz)
    (f (pg2 w o hf hz hi hhi h.2.1) (pg3 w o hf hz hi hhi h.2.2)) h.1

@[expose, always_inline] public def packBinRI
    (h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz))
    (f : UInt64 → UInt64 → UInt64) : PackOut :=
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz)
    (f (pg2 w o hf hz hi hhi h.2) (pimm w o hf hz).toUInt64) h.1

@[expose, always_inline] public def packUnR
    (h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz))
    (f : UInt64 → UInt64) : PackOut :=
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz) (f (pg2 w o hf hz hi hhi h.2)) h.1

@[expose, always_inline] public def packShiftI
    (h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz))
    (f : UInt64 → UInt8 → UInt64) : PackOut :=
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz)
    (f (pg2 w o hf hz hi hhi h.2) (pb3 w o hf hz)) h.1

@[expose, always_inline] public def packPool16 (env : PackEnv)
    (hcb : (pimm w o hf hz).toUInt16.toNat * 8 + 8 ≤ env.consts.size)
    (h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz))
    (f : UInt64 → UInt64 → UInt64) : PackOut :=
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz)
    (f (pg2 w o hf hz hi hhi h.2) (packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb)) h.1

@[expose, always_inline] public def packPool8Cmp (env : PackEnv)
    (hcb : (pb3 w o hf hz).toNat * 8 + 8 ≤ env.consts.size)
    (h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz))
    (f : UInt64 → UInt64 → Bool) : PackOut :=
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz)
    (f (pg2 w o hf hz hi hhi h.2) (packLdPool env.consts (pb3 w o hf hz) hcb)).toUInt64 h.1

@[expose, always_inline] public def packBrRR
    (h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz))
    (f : UInt64 → UInt64 → Bool) : PackOut :=
  packBr w o hf hz pcNext hi mem bank (f (pg1 w o hf hz hi hhi h.1) (pg2 w o hf hz hi hhi h.2))

@[expose, always_inline] public def packBrRI8
    (h : Frame.SlotOk hi (ps1 w o hf hz)) (f : UInt64 → UInt8 → Bool) : PackOut :=
  packBr w o hf hz pcNext hi mem bank (f (pg1 w o hf hz hi hhi h) (pb2 w o hf hz))

@[expose, always_inline] public def packBrPool8 (env : PackEnv)
    (hcb : (pb2 w o hf hz).toNat * 8 + 8 ≤ env.consts.size)
    (h : Frame.SlotOk hi (ps1 w o hf hz)) (f : UInt64 → UInt64 → Bool) : PackOut :=
  packBr w o hf hz pcNext hi mem bank
    (f (pg1 w o hf hz hi hhi h) (packLdPool env.consts (pb2 w o hf hz) hcb))

@[expose, always_inline] public def packArm0 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 0) : PackOut :=
  packBrRR w o pcNext hi mem bank hf hhi hz (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op0 hOp))
    (· < ·)
@[expose, always_inline] public def packArm1 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 1) : PackOut :=
  packBrRI8 w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op1 hOp)) (fun a b => a == b.toUInt64)
@[expose, always_inline] public def packArm3 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 3) : PackOut :=
  packBrRR w o pcNext hi mem bank hf hhi hz (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op3 hOp))
    (fun a b => b ≤ a)
@[expose, always_inline] public def packArm4 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 4) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op4 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 2) +
    (pimm w o hf hz).toUInt64
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz)
    (ld4 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) h.1
@[expose, always_inline] public def packArm6 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 6) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op6 hOp)
  .next pcNext hi (st4 mem (pg2 w o hf hz hi hhi h.2.1).toUSize (pg1 w o hf hz hi hhi h.1)
    (h.2.2 hhi h.2.1) hmem) bank
@[expose, always_inline] public def packArm9 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 9) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op9 hOp)) (· + ·)
@[expose, always_inline] public def packArm10 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 10) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op10 hOp)
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz) (pimm w o hf hz).toUInt64 h
@[expose, always_inline] public def packArm11 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 11) : PackOut :=
  packBinRI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op11 hOp)) (· + ·)
@[expose, always_inline] public def packArm12 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 12) : PackOut :=
  packShiftI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op12 hOp)) (fun a b => a >>> b.toUInt64)
@[expose, always_inline] public def packArm13 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 13) : PackOut :=
  packBrRI8 w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op13 hOp)) (fun a _ => a != 0)
@[expose, always_inline] public def packArm16 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 16) : PackOut :=
  packUnR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op16 hOp)) (fun a => a)
@[expose, always_inline] public def packArm17 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 17) : PackOut :=
  packBinRI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op17 hOp)) (fun a b => (a + b) &&& 0xffffffff)
@[expose, always_inline] public def packArm18 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 18) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op18 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz)
    (ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) h.1
@[expose, always_inline] public def packArm21 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 21) : PackOut :=
  packShiftI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op21 hOp))
    (fun a b => (a <<< b.toUInt64) &&& 0xffffffff)
@[expose, always_inline] public def packArm22 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 22) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op22 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 2) +
    (pimm w o hf hz).toUInt64
  .next pcNext hi (st4 mem addr.toUSize (pg1 w o hf hz hi hhi h.1)
    (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) bank
@[expose, always_inline] public def packArm25 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 25) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op25 hOp)
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz)
    (ld4 mem (pg2 w o hf hz hi hhi h.2.1).toUSize (h.2.2 hhi h.2.1) hmem) h.1
@[expose, always_inline] public def packArm26 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 26) : PackOut :=
  packBinRI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op26 hOp)) (· &&& ·)
@[expose, always_inline] public def packArm27 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 27) : PackOut :=
  packBrRI8 w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op27 hOp)) (fun a b => a != b.toUInt64)
@[expose, always_inline] public def packArm28 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 28) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op28 hOp)
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz)
    (ld8 mem (pg2 w o hf hz hi hhi h.2.1).toUSize (h.2.2 hhi h.2.1) hmem) h.1
@[expose, always_inline] public def packArm29 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 29) : PackOut :=
  packShiftI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op29 hOp)) (fun a b => a <<< b.toUInt64)
@[expose, always_inline] public def packArm31 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 31) : PackOut :=
  packBinRI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op31 hOp)) (· ^^^ ·)
@[expose, always_inline] public def packArm32 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 32) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op32 hOp)) (· ||| ·)
@[expose, always_inline] public def packArm34 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 34) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op34_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op34 hOp hd) hs
  packBrPool8 w o pcNext hi mem bank hf hhi hz env hcb h (· != ·)
@[expose, always_inline] public def packArm35 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 35) : PackOut :=
  packBrRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op35 hOp)) (· == ·)
@[expose, always_inline] public def packArm37 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 37) : PackOut :=
  packUnR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op37 hOp)) (· &&& 0xffffffff)
@[expose, always_inline] public def packArm39 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 39) : PackOut :=
  packBinRI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op39 hOp)) (· - ·)
@[expose, always_inline] public def packArm41 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 41) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op41 hOp)
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz)
    (ld1 mem (pg2 w o hf hz hi hhi h.2.1).toUSize (h.2.2 hhi h.2.1)) h.1
@[expose, always_inline] public def packArm42 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 42) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op42 hOp)
  .next pcNext hi (st8 mem (pg2 w o hf hz hi hhi h.2.1).toUSize (pg1 w o hf hz hi hhi h.1)
    (h.2.2 hhi h.2.1) hmem) bank
@[expose, always_inline] public def packArm44 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 44) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op44 hOp)) (· ^^^ ·)
@[expose, always_inline] public def packArm46 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 46) : PackOut :=
  packBrRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op46 hOp)) (· != ·)
@[expose, always_inline] public def packArm47 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 47) : PackOut :=
  packBinRI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op47 hOp)) (fun a b => (a * b) &&& 0xffffffff)
@[expose, always_inline] public def packArm48 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 48) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op48 hOp)) (· &&& ·)
@[expose, always_inline] public def packArm50 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 50) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op50_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op50 hOp hd) hs
  packBrPool8 w o pcNext hi mem bank hf hhi hz env hcb h (fun a c => (a &&& c) != 0)
@[expose, always_inline] public def packArm51 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 51) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op51 hOp)) (fun a b => (a + b) &&& 0xffffffff)
@[expose, always_inline] public def packArm57 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 57) : PackOut :=
  packBinRI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op57 hOp)) (· * ·)
@[expose, always_inline] public def packArm58 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 58) : PackOut :=
  packBinRI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op58 hOp)) (fun a b => (a - b) &&& 0xffffffff)
@[expose, always_inline] public def packArm61 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 61) : PackOut :=
  packBrRI8 w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op61 hOp)) (fun a b => (a &&& b.toUInt64) != 0)
@[expose, always_inline] public def packArm65 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 65) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op65 hOp)) (· - ·)
@[expose, always_inline] public def packArm66 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 66) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op66 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2.1 + (pimm w o hf hz).toUInt64
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz)
    (ld1 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1)) h.1
@[expose, always_inline] public def packArm67 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 67) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op67_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op67 hOp hd) hs
  packBrPool8 w o pcNext hi mem bank hf hhi hz env hcb h (· == ·)
@[expose, always_inline] public def packArm72 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 72) : PackOut :=
  packBrRI8 w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op72 hOp)) (fun a b => (a &&& b.toUInt64) == 0)
@[expose, always_inline] public def packArm74 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 74) : PackOut :=
  packBinRI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op74 hOp)) (fun a b => (decide (b ≤ a)).toUInt64)
@[expose, always_inline] public def packArm75 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 75) : PackOut :=
  packBinRI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op75 hOp)) (· ||| ·)
@[expose, always_inline] public def packArm77 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 77) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op77 hOp)
  .next pcNext hi (st1 mem (pg2 w o hf hz hi hhi h.2.1).toUSize (pg1 w o hf hz hi hhi h.1)
    (h.2.2 hhi h.2.1)) bank
@[expose, always_inline] public def packArm78 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 78) : PackOut :=
  packBinRI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op78 hOp)) (fun a b => (decide (a < b)).toUInt64)
@[expose, always_inline] public def packArm80 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 80) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op80 hOp)) (· * ·)
@[expose, always_inline] public def packArm81 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 81) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op81 hOp)) (fun a b => a >>> (b &&& 63))
@[expose, always_inline] public def packArm82 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 82) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op82_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op82 hOp hd) hs
  packPool16 w o pcNext hi mem bank hf hhi hz env hcb h (· &&& ·)
@[expose, always_inline] public def packArm83 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 83) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op83 hOp)) (fun a b => a <<< (b &&& 63))
@[expose, always_inline] public def packArm84 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 84) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op84 hOp)) (fun a b => (a - b) &&& 0xffffffff)
@[expose, always_inline] public def packArm85 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 85) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op85 hOp)
  let va := pg3 w o hf hz hi hhi h.2.2.1
  let s1 := va + pg4 w o hf hz hi hhi h.2.2.2.1
  let s2 := s1 + (decide (pg5 w o hf hz hi hhi h.2.2.2.2 != 0)).toUInt64
  let r1 : UInt64 := (decide (s1 < va)).toUInt64 ||| (decide (s2 < s1)).toUInt64
  packSet2 pcNext hi mem bank hhi (ps1 w o hf hz) (ps2 w o hf hz) s2 r1 h.1 h.2.1
@[expose, always_inline] public def packArm86 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 86) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op86_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op86 hOp hd) hs
  packPool8Cmp w o pcNext hi mem bank hf hhi hz env hcb h (fun a c => decide (c ≤ a))
@[expose, always_inline] public def packArm87 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 87) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op87_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op87 hOp hd) hs
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz)
    (packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb) h
@[expose, always_inline] public def packArm88 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 88) : PackOut :=
  packBinRI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op88 hOp))
    (fun a b => (packSext8Cmp a b).toUInt64)
@[expose, always_inline] public def packArm89 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 89) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op89 hOp)
  let va := pg3 w o hf hz hi hhi h.2.2.1
  let vb := pg4 w o hf hz hi hhi h.2.2.2
  packSet2 pcNext hi mem bank hhi (ps1 w o hf hz) (ps2 w o hf hz) (va * vb)
    (VM.vmMulHi64 va vb) h.1 h.2.1
@[expose, always_inline] public def packArm90 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 90) : PackOut :=
  packBinRI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op90 hOp)) (fun a b => (a == b).toUInt64)
@[expose, always_inline] public def packArm91 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 91) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op91 hOp)
  let v := ld1 mem (pg1 w o hf hz hi hhi h.1 + pg2 w o hf hz hi hhi h.2.1).toUSize
    (h.2.2 hhi h.1 h.2.1)
  packBr w o hf hz pcNext hi mem bank ((v &&& 0x80) == 0)
@[expose, always_inline] public def packArm92 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 92) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op92_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op92 hOp hd) hs
  packPool16 w o pcNext hi mem bank hf hhi hz env hcb h (· ||| ·)
@[expose, always_inline] public def packArm93 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 93) : PackOut :=
  packUnR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op93 hOp)) (~~~·)
@[expose, always_inline] public def packArm94 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 94) : PackOut :=
  packBinRI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op94 hOp)) (fun a b => (a != b).toUInt64)
@[expose, always_inline] public def packArm95 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 95) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op95 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
  .next pcNext hi (st8 mem addr.toUSize (pg1 w o hf hz hi hhi h.1) (h.2.2 hhi h.2.1) hmem) bank
@[expose, always_inline] public def packArm96 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 96) : PackOut :=
  packUnR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op96 hOp)) (· &&& 0xff)
@[expose, always_inline] public def packArm97 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 97) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op97_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op97 hOp hd) hs
  packBrPool8 w o pcNext hi mem bank hf hhi hz env hcb h (fun a c => (a &&& c) == 0)
@[expose, always_inline] public def packArm98 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 98) : PackOut :=
  packBrRI8 w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op98 hOp)) (fun a _ => (a &&& 0x80) != 0)
@[expose, always_inline] public def packArm99 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 99) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op99_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op99 hOp hd) hs
  packPool8Cmp w o pcNext hi mem bank hf hhi hz env hcb h (fun a c => decide (a < c))
@[expose, always_inline] public def packArm100 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 100) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op100 hOp)) (fun a b => (a == b).toUInt64)
@[expose, always_inline] public def packArm102 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 102) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op102 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2.1 + (pimm w o hf hz).toUInt64
  .next pcNext hi (st1 mem addr.toUSize (pg1 w o hf hz hi hhi h.1)
    (h.2.2.2 hhi h.2.1 h.2.2.1)) bank
@[expose, always_inline] public def packArm103 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 103) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op103 hOp)
  let i := ps1 w o hf hz
  let lim := ps2 w o hf hz
  let vi := Frame.get hi i h.1 hhi + 1
  let hi' := Frame.set hi i vi h.1 hhi
  have hsz' : hi'.size = hi.size := Frame.set_size hi i vi h.1 hhi
  have hlim : Frame.SlotOk hi' lim := by unfold Frame.SlotOk; rw [hsz']; exact h.2
  let vlim := Frame.get hi' lim hlim (hsz' ▸ hhi)
  if vi < vlim then .next (pimm w o hf hz).toUSize hi' mem bank
  else .next pcNext hi' mem bank
@[expose, always_inline] public def packArm104 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 104) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op104 hOp))
    (fun a b => (decide (b ≤ a)).toUInt64)
@[expose, always_inline] public def packArm105 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 105) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op105 hOp))
    (fun a b => (decide (b < a)).toUInt64)
@[expose, always_inline] public def packArm106 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 106) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op106 hOp))
    (fun a b => (decide (a ≤ b)).toUInt64)
@[expose, always_inline] public def packArm107 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 107) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op107 hOp)
  let va := pg3 w o hf hz hi hhi h.2.2.1
  let vb := pg4 w o hf hz hi hhi h.2.2.2.1
  let cin : UInt64 := (decide (pg5 w o hf hz hi hhi h.2.2.2.2 != 0)).toUInt64
  let r1 : UInt64 := (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
  packSet2 pcNext hi mem bank hhi (ps1 w o hf hz) (ps2 w o hf hz) (va - vb - cin) r1 h.1 h.2.1
@[expose, always_inline] public def packArm110 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 110) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op110 hOp))
    (fun a b => (decide (a < b)).toUInt64)
@[expose, always_inline] public def packArm111 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 111) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op111 hOp)) (fun a b => (a != b).toUInt64)
@[expose, always_inline] public def packArm112 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 112) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op112 hOp)
  let v := ld1 mem (pg1 w o hf hz hi hhi h.1 + pg2 w o hf hz hi hhi h.2.1).toUSize
    (h.2.2 hhi h.1 h.2.1)
  packBr w o hf hz pcNext hi mem bank (v - 1 < 0x7f)
@[expose, always_inline] public def packArm113 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 113) : PackOut :=
  packBrRI8 w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op113 hOp))
    (fun a _ => (a &&& 0xff) - 1 < 0x7f)
@[expose, always_inline] public def packArm114 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 114) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op114_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op114 hOp hd) hs
  packPool16 w o pcNext hi mem bank hf hhi hz env hcb h (· + ·)
@[expose, always_inline] public def packArm115 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 115) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op115_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op115 hOp hd) hs
  packPool16 w o pcNext hi mem bank hf hhi hz env hcb h (· * ·)
@[expose, always_inline] public def packArm116 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 116) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op116_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op116 hOp hd) hs
  packPool16 w o pcNext hi mem bank hf hhi hz env hcb h (· - ·)
@[expose, always_inline] public def packArm117 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 117) : PackOut :=
  packShiftI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op117 hOp))
    (fun a sh => (packSext64 sh a).toUInt64)
@[expose, always_inline] public def packArm118 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 118) : PackOut :=
  packShiftI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op118 hOp))
    (fun a amt =>
      let sh := (pb4 w o hf hz).toUInt64
      (((a <<< sh).toInt64) >>> (sh + amt.toUInt64).toInt64).toUInt64)
@[expose, always_inline] public def packArm119 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 119) : PackOut :=
  packUnR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op119 hOp)) (0 - ·)
@[expose, always_inline] public def packArm120 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 120) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op120 hOp))
    (fun a b => (a <<< (b &&& 31)) &&& 0xffffffff)
@[expose, always_inline] public def packArm121 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 121) : PackOut :=
  packBinRR w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op121 hOp)) (fun a b => a >>> (b &&& 31))
@[expose, always_inline] public def packArm123 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 123) : PackOut :=
  packShiftI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op123 hOp))
    (fun a sh => (decide (packSext64 sh a < packSext64 sh (pimm w o hf hz).toUInt64)).toUInt64)
@[expose, always_inline] public def packArm126 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 126) : PackOut :=
  packShiftI w o pcNext hi mem bank hf hhi hz
    (packLoopInv_op_safe inv hOp rfl (fun _ => dec_op126 hOp))
    (fun a sh => (decide (packSext64 sh (pimm w o hf hz).toUInt64 ≤ packSext64 sh a)).toUInt64)
@[expose, always_inline] public def packArm136 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 136) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op136 hOp)
  let v := if pg2 w o hf hz hi hhi h.2.1 != 0 then pg3 w o hf hz hi hhi h.2.2.1
    else pg4 w o hf hz hi hhi h.2.2.2
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm137 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 137) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op137 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 3) +
    (pimm w o hf hz).toUInt64
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz)
    (ld8 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) h.1
@[expose, always_inline] public def packArm138 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 138) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op138 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 3) +
    (pimm w o hf hz).toUInt64
  .next pcNext hi (st8 mem addr.toUSize (pg1 w o hf hz hi hhi h.1)
    (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) bank
@[expose, always_inline] public def packArm139 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 139) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op139 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz)
    (ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) h.1
@[expose, always_inline] public def packArm140 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 140) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op140 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
  .next pcNext hi (st4 mem addr.toUSize (pg1 w o hf hz hi hhi h.1) (h.2.2 hhi h.2.1) hmem) bank
@[expose, always_inline] public def packArm141 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 141) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op141 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz)
    (ld1 mem addr.toUSize (h.2.2 hhi h.2.1)) h.1
@[expose, always_inline] public def packArm132 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = stackAddrOpcode) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op132 hOp)
  packSet1 pcNext hi mem bank hhi (ps1 w o hf hz) (bank.sp + (pimm w o hf hz).toUInt64) h
@[expose, always_inline] public def packArm142 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 142) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op142 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
  .next pcNext hi (st1 mem addr.toUSize (pg1 w o hf hz hi hhi h.1) (h.2.2 hhi h.2.1)) bank
end PackArms

/-- Single-switch 256-constructor `PackOp` dispatcher parameterized by `(op, hOp)` and pre-computed
`pcNext = pcByte + env.step2` so `pcByte` is dead past word-1 decode (defeating LLVM
`MachineSink` + `BranchFolding::TailMerge` double-jump hubs) and `stepPacked_sound` performs direct
`cases op` ι-reduction with zero `splitter` / `congr_eq_*` synthesis. -/
@[expose, always_inline] public def stepPackedOp (env : PackEnv) (w : ByteArray)
    (pcByte pcNext : USize)
    (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank) (hf : pcByte.toNat + 8 ≤ w.size)
    (op : PackOp) (hOp : packOpOfByte (pb0 w hf) = op) : PackOut :=
  have hp := packLoopInv_props inv
  have hmem : mem.size < USize.size := hp.1
  have hhi : hi.size < USize.size := hp.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  let mkNext := fun pc' hi' mem' => PackOut.next pc' hi' mem' bank
  match op, hOp with
  | .op0, hOp => packArm0 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op1, hOp => packArm1 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op2, hOp =>
    execSup2 w pcByte (pcNext + 16) hi mem
      (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op3, hOp => packArm3 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op4, hOp => packArm4 w pcByte pcNext hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op5, hOp =>
    execSup5 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op6, hOp => packArm6 w pcByte pcNext hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op7, hOp =>
    execSup7 w pcByte (pcNext + 16) hi mem
      (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op8, hOp =>
    execSup8 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op9, hOp => packArm9 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op10, hOp => packArm10 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op11, hOp => packArm11 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op12, hOp => packArm12 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op13, hOp => packArm13 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op14, hOp =>
    execSup14 w pcByte (pcNext + 16) hi mem
      (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op15, hOp =>
    execSup15 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op16, hOp => packArm16 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op17, hOp => packArm17 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op18, hOp => packArm18 w pcByte pcNext hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op19, hOp =>
    execSup19 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op20, hOp =>
    execSup20 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op21, hOp => packArm21 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op22, hOp => packArm22 w pcByte pcNext hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op23, hOp =>
    execSup23 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op24, hOp =>
    execSup24 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op25, hOp => packArm25 w pcByte pcNext hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op26, hOp => packArm26 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op27, hOp => packArm27 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op28, hOp => packArm28 w pcByte pcNext hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op29, hOp => packArm29 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op30, hOp =>
    execSup30 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op31, hOp => packArm31 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op32, hOp => packArm32 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op33, hOp =>
    execSup33 w pcByte (pcNext + 16) hi mem
      (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op34, hOp => packArm34 w pcByte pcNext hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op35, hOp => packArm35 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op36, hOp =>
    execSup36 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op37, hOp => packArm37 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op38, hOp =>
    execSup38 w pcByte (pcNext + 16) hi mem
      (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op39, hOp => packArm39 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op40, hOp =>
    execSup40 w pcByte (pcNext + 16) hi mem
      (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op41, hOp => packArm41 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op42, hOp => packArm42 w pcByte pcNext hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op43, hOp =>
    execSup43 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op44, hOp => packArm44 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op45, _ => .next (pimm w pcByte hf hz).toUSize hi mem bank
  | .op46, hOp => packArm46 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op47, hOp => packArm47 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op48, hOp => packArm48 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op50, hOp => packArm50 w pcByte pcNext hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op51, hOp => packArm51 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op52, hOp =>
    execSup52 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op53, hOp =>
    execSup53 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op54, hOp =>
    execSup54 w pcByte (pcNext + 16) hi mem
      (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op55, hOp =>
    execSup55 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op56, hOp =>
    execSup56 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op57, hOp => packArm57 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op58, hOp =>
    packArm58 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op59, hOp =>
    execSup59 w pcByte (pcNext + 16) hi mem
      (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op60, hOp =>
    execSup60 w pcByte (pcNext + 16) hi mem
      (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op61, hOp => packArm61 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op62, hOp =>
    execSup62 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op63, hOp =>
    execSup63 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op64, hOp =>
    execSup64 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op65, hOp => packArm65 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op66, hOp => packArm66 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op67, hOp => packArm67 w pcByte pcNext hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op68, _ => .doRet pcNext
  | .op69, hOp =>
    execSup69 w pcByte (pcNext + 16) hi mem
      (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op70, _ => .doCall pcNext
  | .op71, hOp =>
    execSup71 w pcByte (pcNext + 16) hi mem
      (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op72, hOp => packArm72 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op73, hOp =>
    execSup73 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op74, hOp => packArm74 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op75, hOp => packArm75 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op76, hOp =>
    execSup76 w pcByte (pcNext + 16) hi mem
      (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op77, hOp => packArm77 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op78, hOp =>
    packArm78 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op79, hOp =>
    execSup79 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op80, hOp => packArm80 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op81, hOp => packArm81 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op82, hOp => packArm82 w pcByte pcNext hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op83, hOp => packArm83 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op84, hOp =>
    packArm84 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op85, hOp => packArm85 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op86, hOp => packArm86 w pcByte pcNext hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op87, hOp => packArm87 w pcByte pcNext hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op88, hOp => packArm88 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op89, hOp => packArm89 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op90, hOp => packArm90 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op91, hOp => packArm91 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op92, hOp => packArm92 w pcByte pcNext hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op93, hOp => packArm93 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op94, hOp => packArm94 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op95, hOp => packArm95 w pcByte pcNext hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op96, hOp => packArm96 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op97, hOp => packArm97 w pcByte pcNext hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op98, hOp => packArm98 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op99, hOp => packArm99 w pcByte pcNext hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op100, hOp => packArm100 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op102, hOp => packArm102 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op103, hOp => packArm103 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op104, hOp => packArm104 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op105, hOp => packArm105 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op106, hOp => packArm106 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op107, hOp => packArm107 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op110, hOp => packArm110 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op111, hOp => packArm111 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op112, hOp => packArm112 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op113, hOp => packArm113 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op114, hOp => packArm114 w pcByte pcNext hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op115, hOp => packArm115 w pcByte pcNext hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op116, hOp =>
    packArm116 w pcByte pcNext hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op117, hOp => packArm117 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op118, hOp => packArm118 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op119, hOp => packArm119 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op120, hOp => packArm120 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op121, hOp => packArm121 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op123, hOp => packArm123 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op126, hOp => packArm126 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op130, _ => .doKernel pcNext
  | .op131, _ => .doCallTable pcNext
  | .op132, hOp => packArm132 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op136, hOp => packArm136 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op137, hOp => packArm137 w pcByte pcNext hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op138, hOp => packArm138 w pcByte pcNext hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op139, hOp => packArm139 w pcByte pcNext hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op140, hOp => packArm140 w pcByte pcNext hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op141, hOp => packArm141 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op142, hOp => packArm142 w pcByte pcNext hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op143, hOp =>
    execSup143 env.consts w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2C8 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op144, hOp =>
    execSup144 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op145, hOp =>
    execSup145 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op146, hOp =>
    execSup146 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op147, hOp =>
    execSup147 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op148, hOp =>
    execSup148 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op149, hOp =>
    execSup149 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op150, hOp =>
    execSup150 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op151, hOp =>
    execSup151 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op152, hOp =>
    execSup152 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op153, hOp =>
    execSup153 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op154, hOp =>
    execSup154 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op155, hOp =>
    execSup155 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op156, hOp =>
    execSup156 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op157, hOp =>
    execSup157 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op158, hOp =>
    execSup158 w pcByte (pcNext + 16) hi mem
      (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op159, hOp =>
    execSup159 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op160, hOp =>
    execSup160 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op161, hOp =>
    execSup161 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op162, hOp =>
    execSup162 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op163, hOp =>
    execSup163 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op164, hOp =>
    execSup164 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op165, hOp =>
    execSup165 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op166, hOp =>
    execSup166 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op167, hOp =>
    execSup167 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op168, hOp =>
    execSup168 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op169, hOp =>
    execSup169 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op170, hOp =>
    execSup170 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op171, hOp =>
    execSup171 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op172, hOp =>
    execSup172 w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op173, hOp =>
    execSup173 env.consts w pcByte (pcNext + 8) hi mem
      (packLoopInv_chain2C8First inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op255, _ => .doCold pcNext
  | _, _ => .next pcNext hi mem bank

/-- Flat single-switch 256-constructor `PackOp` dispatch over pre-scaled `pcByte = pc * 8`
(6 runtime C arguments: `env`, `w`, `pcByte`, `hi`, `mem`, `bank`; `1` opcode `jmp *` table;
`op`-first `pcNext := pcByte + env.step2` header defeating LLVM `BranchFolding::TailMerge`). -/
@[expose, always_inline] public def stepPacked (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank) : PackOut :=
  have hf : pcByte.toNat + 8 ≤ w.size := (packLoopInv_props inv).2.2.2.2
  let op := packOpOfByte (pb0 w hf)
  let pcNext : USize := pcByte + 8
  stepPackedOp env w pcByte pcNext hi mem bank inv hf op rfl

private theorem stepPackedOp_bank_eq {env : PackEnv} {w : ByteArray} {pcByte pcNext : USize}
    {hi mem : ByteArray} {bank : CallBank}
    {inv : PackLoopInv env w pcByte hi mem bank} {hf : pcByte.toNat + 8 ≤ w.size}
    (op : PackOp) (hOp : packOpOfByte (pb0 w hf) = op)
    {pcByte' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hres : stepPackedOp env w pcByte pcNext hi mem bank inv hf op hOp =
      .next pcByte' hi' mem' bank') :
    bank' = bank := by
  cases op <;>
    (unfold stepPackedOp at hres; dsimp only at hres) <;>
    first
    | (cases hres; rfl)
    | (dsimp only [packArm0, packArm1, packArm3, packArm4, packArm6, packArm9, packArm10,
        packArm11, packArm12, packArm13, packArm16, packArm17, packArm18, packArm21, packArm22,
        packArm25, packArm26, packArm27, packArm28, packArm29, packArm31, packArm32, packArm34,
        packArm35, packArm37, packArm39, packArm41, packArm42, packArm44, packArm46, packArm47,
        packArm48, packArm50, packArm51, packArm57, packArm58, packArm61, packArm65, packArm66,
        packArm67, packArm72, packArm74, packArm75, packArm77, packArm78, packArm80, packArm81,
        packArm82, packArm83, packArm84, packArm85, packArm86, packArm87, packArm88, packArm89,
        packArm90, packArm91, packArm92, packArm93, packArm94, packArm95, packArm96, packArm97,
        packArm98, packArm99, packArm100, packArm102, packArm103, packArm104,
        packArm105, packArm106, packArm107, packArm110, packArm111,
        packArm112, packArm113, packArm114, packArm115, packArm116, packArm117, packArm118,
        packArm119, packArm120, packArm121, packArm123,
        packArm126, packArm136, packArm137, packArm138, packArm139, packArm140, packArm141,
        packArm142, packBinRR, packBinRI, packUnR, packShiftI, packPool16, packPool8Cmp,
        packBrRR, packBrRI8, packBrPool8, packSet1, packSet2, packBr] at hres;
       first | (cases hres; rfl) | (split at hres <;> (cases hres; rfl)))
    | (dsimp only [execSup2, execSup5, execSup7,
        execSup8, execSup14, execSup15,
        execSup19, execSup20, execSup23,
        execSup24, execSup30, execSup33,
        execSup36, execSup38, execSup40,
        execSup43, execSup52,
        execSup53, execSup54, execSup55,
        execSup56, execSup59, execSup60,
        execSup62, execSup63, execSup64,
        execSup69, execSup71, execSup73,
        execSup76, execSup79, execSup143,
        execSup144, execSup145, execSup146,
        execSup147, execSup148, execSup149,
        execSup150, execSup151, execSup152,
        execSup153, execSup154, execSup155,
        execSup156, execSup157, execSup158,
        execSup159, execSup160, execSup161,
        execSup162, execSup163, execSup164,
        execSup165, execSup166, execSup167,
        execSup168, execSup169, execSup170,
        execSup171, execSup172, execSup173] at hres;
       first | (split at hres <;> (cases hres; rfl)) | (cases hres; rfl))
    | cases hres

public theorem stepPacked_bank_eq {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank}
    {inv : PackLoopInv env w pcByte hi mem bank}
    {pcByte' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hres : stepPacked env w pcByte hi mem bank inv = .next pcByte' hi' mem' bank') :
    bank' = bank :=
  stepPackedOp_bank_eq _ rfl hres

end LeanQbe.T.FastInterp
