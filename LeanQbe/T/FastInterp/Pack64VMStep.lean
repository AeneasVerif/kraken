/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64
public import LeanQbe.T.FastInterp.Pack64Dec
public import LeanQbe.T.FastInterp.VMStep
public import LeanQbe.T.FastInterp.CallBank
public import LeanQbe.T.FastInterp.SuperOpLemmas

/-!
# Fuel-Free Packed 8-Byte Bytecode VM Stepper (`Pack64VMStep`)

Pure-Lean packed VM single/super-step dispatcher (`stepPacked`, `stepPackSecondary`,
`stepSuperPair`, `stepSuperTriple`, `stepPackCold`) executing `PackedProg` (`Pack64`) in a
`disp41` primary switch (`0..40` + `255` dense 256-entry table, `41..126` secondary dispatch,
`K=32` mined CFG-safe superinstructions, inlined `packSet1`/`packSet2`/`packBr`/`packLdPool*`
helpers for zero shared join-point funnels) over pooled flat `Frame` buffers, `Mem` linear memory,
and single-bundle `CallBank` (`<= 6` register ABI arguments), plus `PackEnv.limbs` and the
`n`-step `PackedStepRel` transition relation + induction harness.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-- Immutable packed VM runtime environment (`fns`, 64-bit `consts` pool, `cold` escape table,
and validated `limbs` side-table for `LimbKernel` macro-op dispatch). -/
public structure PackEnv where
  fns : Array FnInfo
  consts : ByteArray
  cold : Array Instr
  limbs : Array LimbKernelDesc
  deriving Inhabited

@[expose, always_inline] public def packSext8 (x : UInt64) : Int64 :=
  ((x <<< (56 : UInt8).toUInt64).toInt64) >>> (56 : UInt8).toUInt64.toInt64

@[expose, always_inline] public def packSext8Cmp (a b : UInt64) : Bool :=
  packSext8 b ≤ packSext8 a

@[expose, always_inline] public def packSext64 (sh : UInt8) (x : UInt64) : Int64 :=
  let s := sh.toUInt64
  ((x <<< s).toInt64) >>> s.toInt64

@[expose, always_inline] public def packSet1 (pc : USize) (hi mem : ByteArray)
    (bank : CallBank) (hhi : hi.size < USize.size)
    (d : Slot) (v : UInt64) (hd : Frame.SlotOk hi d) : BankOut :=
  .next (pc + 1) (Frame.set hi d v hd hhi) mem bank

@[expose, always_inline] public def packSet2 (pc : USize) (hi mem : ByteArray)
    (bank : CallBank) (hhi : hi.size < USize.size)
    (d0 d1 : Slot) (v0 v1 : UInt64)
    (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1) : BankOut :=
  let hi1 := Frame.set hi d0 v0 hd0 hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
  have hd1' : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [hsz1]; exact hd1
  .next (pc + 1) (Frame.set hi1 d1 v1 hd1' (hsz1 ▸ hhi)) mem bank

@[expose, always_inline] public def packBr (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank) (cond : Bool) : BankOut :=
  if cond then .next (pimm w o hf hz).toUSize hi mem bank
  else .next (pc + 1) hi mem bank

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
`stepBankAux` (`6` runtime C arguments: `env`, `pc`, `hi`, `mem`, `bank`, `idx`). -/
@[expose, noinline] public def stepPackCold (P : Prog) (env : PackEnv)
    (hfns : env.fns = P.fns) (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (idx : UInt32) (hidx : idx.toNat < env.cold.size)
    (hsafe : VM.InstrSafe P ⟨pc, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[idx.toNat]'hidx)) :
    BankOut :=
  have hidx' : idx.toUSize.toNat < env.cold.size := pack_u32_toUSize_lt hidx
  have hsafe' : VM.InstrSafe P ⟨pc, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold.uget idx.toUSize hidx') := by
    simpa [Array.uget, UInt32.toNat_toUSize] using hsafe
  stepBankAux P env.fns hfns pc hi mem bank hmem hhi hbank
    (env.cold.uget idx.toUSize hidx') hsafe'


public theorem pack_pc_add1_toNat {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (h : pc.toNat + 1 < P.code.size) :
    (pc + 1).toNat = pc.toNat + 1 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h1_lt : 1 < 2 ^ System.Platform.numBits := by omega
  have hsum : pc.toNat + 1 < 2 ^ System.Platform.numBits := by omega
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % USize.size = 1
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using h1_lt)
  rw [USize.toNat_add, h1, Nat.mod_eq_of_lt hsum]

public theorem pack_pc_add2_toNat {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (h : pc.toNat + 2 < P.code.size) :
    (pc + 2).toNat = pc.toNat + 2 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h2_lt : 2 < 2 ^ System.Platform.numBits := by omega
  have hsum : pc.toNat + 2 < 2 ^ System.Platform.numBits := by omega
  have h2 : (2 : USize).toNat = 2 := by
    change 2 % USize.size = 2
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using h2_lt)
  rw [USize.toNat_add, h2, Nat.mod_eq_of_lt hsum]

public theorem superDescOfOp?_baseKind (k : BaseKind) : superDescOfOp? k.opcode = none := by
  cases k <;> decide

private theorem pb0_eq_getElem {w : ByteArray} {off : USize} {idx : Nat}
    (hf : off.toNat + 8 ≤ w.size) (hi : idx = off.toNat) :
    @pb0 w off hf = w[idx]'(by omega) := by
  cases hi; rfl

public theorem decodeBase_of_op {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pc : USize} (hpc : pc.toNat < P.code.size)
    (hf : (pc * 8).toNat + 8 ≤ w.size) {op : UInt8}
    (hOp : @pb0 w (pc * 8) hf = op) (hns : superDescOfOp? op = none) :
    decodeWord w pp.consts pp.cold (pc * 8) hf
      (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1) = some (P.code.uget pc hpc) := by
  subst hw
  exact decodeWord_of_checkPacked_base hchk hpc (hOp ▸ hns)

/-- Multi-step transition relation connecting `stepPacked` (`1`, `2`, `3`, or `n` VM steps for
macro-ops such as `LimbKernel`) to `stepBank`. -/
public inductive PackedStepRel (P : Prog) : BankCfg → BankOut → Prop where
  | one {c : BankCfg} (hc : BankSafe P c) (out : BankOut) :
      stepBank P c hc = out → PackedStepRel P c out
  | trans {c c1 : BankCfg} (hc : BankSafe P c)
      (h1 : stepBank P c hc = .next c1.pc c1.hi c1.mem c1.bank) (out : BankOut) :
      PackedStepRel P c1 out → PackedStepRel P c out

private theorem packedStepRel_append_aux {P : Prog} {c : BankCfg} {out1 : BankOut}
    (h1 : PackedStepRel P c out1) :
    ∀ {c1 : BankCfg} {out2 : BankOut},
      out1 = .next c1.pc c1.hi c1.mem c1.bank →
      PackedStepRel P c1 out2 → PackedStepRel P c out2 := by
  induction h1 with
  | one hc _ hstep =>
    intro c1 out2 hout h2
    exact .trans hc (hstep.trans hout) out2 h2
  | trans hc hs _ _ ih =>
    intro c1 out2 hout h2
    exact .trans hc hs out2 (ih hout h2)

/-- Transitive composition of two `PackedStepRel` chains (`n`-step macro-op building block). -/
public theorem PackedStepRel.append {P : Prog} {c c1 : BankCfg} {out : BankOut}
    (h1 : PackedStepRel P c (.next c1.pc c1.hi c1.mem c1.bank))
    (h2 : PackedStepRel P c1 out) :
    PackedStepRel P c out :=
  packedStepRel_append_aux h1 rfl h2

/-- Explicit `(n + 1)`-step `stepBank` chain builder for `PackedStepRel`. -/
public theorem PackedStepRel.of_bankSteps {P : Prog} :
    ∀ (n : Nat) (f : Nat → BankCfg),
      (∀ i, i ≤ n → ∃ hc : BankSafe P (f i),
        stepBank P (f i) hc =
          .next (f (i + 1)).pc (f (i + 1)).hi (f (i + 1)).mem (f (i + 1)).bank) →
      PackedStepRel P (f 0)
        (.next (f (n + 1)).pc (f (n + 1)).hi (f (n + 1)).mem (f (n + 1)).bank)
  | 0, f, hsteps => by
    obtain ⟨hc, hs⟩ := hsteps 0 (Nat.le_refl 0)
    exact .one hc _ hs
  | n + 1, f, hsteps => by
    obtain ⟨hc, hs⟩ := hsteps 0 (Nat.zero_le _)
    have hrest := PackedStepRel.of_bankSteps n (fun i => f (i + 1))
      (fun i hi => hsteps (i + 1) (Nat.succ_le_succ hi))
    exact .trans hc hs _ hrest

/-- `n`-iteration induction harness for `PackedStepRel`: composes `n + 1` consecutive multi-step
transitions preserving `Inv` (ready for `LimbKernel` loop wiring in `Pack64VM`). -/
public theorem PackedStepRel.of_iter {P : Prog} (Inv : Nat → BankCfg → Prop)
    (hstep : ∀ i c, Inv (i + 1) c →
      ∃ c', PackedStepRel P c (.next c'.pc c'.hi c'.mem c'.bank) ∧ Inv i c') :
    ∀ (n : Nat) (c : BankCfg), Inv (n + 1) c →
      ∃ cEnd, PackedStepRel P c (.next cEnd.pc cEnd.hi cEnd.mem cEnd.bank) ∧ Inv 0 cEnd
  | 0, c, hinv => hstep 0 c hinv
  | n + 1, c, hinv => by
    obtain ⟨c1, hrel1, hinv1⟩ := hstep (n + 1) c hinv
    obtain ⟨cEnd, hrel2, hinv0⟩ := PackedStepRel.of_iter Inv hstep n c1 hinv1
    exact ⟨cEnd, hrel1.append hrel2, hinv0⟩

/-- Exact-step predecessor extraction for `BankHaltsIn`. -/
public theorem bankHaltsIn_step_pred {P : Prog} {n : Nat} {c : BankCfg}
    (hn : BankHaltsIn P n c) (hc : BankSafe P c)
    {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hstep : stepBank P c hc = .next pc' hi' mem' bank') :
    ∃ m, n = m + 1 ∧ BankHaltsIn P m ⟨pc', hi', mem', bank'⟩ := by
  cases hn with
  | zero hc0 hdone =>
    obtain ⟨rs, mem, hd⟩ := hdone
    have hEq : BankOut.done rs mem = .next pc' hi' mem' bank' := hd.symm.trans hstep
    cases hEq
  | succ hc0 hnext =>
    exact ⟨_, rfl, hnext pc' hi' mem' bank' hstep⟩

/-- Memory-size preservation along any `n`-step `PackedStepRel` derivation. -/
public theorem PackedStepRel.mem_size {P : Prog} {c : BankCfg} {out : BankOut}
    (hrel : PackedStepRel P c out) :
    match out with
    | .done _ mem' => mem'.size = c.mem.size
    | .next _ _ mem' _ => mem'.size = c.mem.size := by
  induction hrel with
  | one hc out' hstep =>
    have hsz := stepBank_mem_size P _ hc
    rw [hstep] at hsz
    cases out' <;> exact hsz
  | trans hc h1 out' _ ih =>
    have hsz1 := stepBank_mem_size P _ hc
    rw [h1] at hsz1
    cases out' with
    | done _ _ => exact ih.trans hsz1
    | next _ _ _ _ => exact ih.trans hsz1

private theorem packedStepRel_next_aux {P : Prog} {c : BankCfg} {out : BankOut}
    (hrel : PackedStepRel P c out) (h : BankHalts P c)
    {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hout : out = .next pc' hi' mem' bank') :
    ∃ h' : BankHalts P ⟨pc', hi', mem', bank'⟩,
      Relation.TransGen (BankRel P) ⟨⟨pc', hi', mem', bank'⟩, h'⟩ ⟨c, h⟩ := by
  induction hrel with
  | one hc _ hstep =>
    have hstep' : stepBank P _ hc = .next pc' hi' mem' bank' := hstep.trans hout
    exact ⟨h.next hstep', Relation.TransGen.single hstep'⟩
  | trans hc h1 _ rest ih =>
    have h1' := h.next h1
    obtain ⟨h', htr⟩ := ih h1' hout
    exact ⟨h', Relation.TransGen.tail htr h1⟩

/-- Stepping forward along `PackedStepRel` preserves `BankHalts` and descends in
`Relation.TransGen (BankRel P)`. -/
public theorem PackedStepRel.next {P : Prog} {c : BankCfg} (h : BankHalts P c)
    {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hrel : PackedStepRel P c (.next pc' hi' mem' bank')) :
    ∃ h' : BankHalts P ⟨pc', hi', mem', bank'⟩,
      Relation.TransGen (BankRel P) ⟨⟨pc', hi', mem', bank'⟩, h'⟩ ⟨c, h⟩ :=
  packedStepRel_next_aux hrel h rfl

private theorem isCallOrRet_decodeBaseWord (k : BaseKind) (w : ByteArray) (off : USize)
    (hf : off.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) :
    isCallOrRet (decodeBaseWord k w off hf hz) = false := by
  cases k <;> rfl

public theorem stepBank_of_instr_eq {P : Prog} {c : BankCfg} (hc : BankSafe P c)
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
  rw [haux]
  rfl

public theorem superPair_info {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pc : USize} (hpc : pc.toNat < P.code.size)
    (hf1 : (pc * 8).toNat + 8 ≤ w.size) {k1 k2 : BaseKind}
    (hd : ∃ desc, superDescOfOp? (@pb0 w (pc * 8) hf1) = some desc ∧
      desc.shape = .pair k1 k2) :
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
    have hraw := decodeBaseWord_of_checkPacked hchk hpc hdesc
    rw [hshape] at hraw
    exact hraw.symm
  have ⟨hwv, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hidx1 : pc.toNat * 8 = (pc * 8).toNat := (pack_pc_mul8_toNat hm hpc).symm
  have hdescW : superDescOfOp? (pp.words[pc.toNat * 8]'(by omega)) = some desc := by
    rw [← pb0_eq_getElem hf1 hidx1]; exact hdesc
  have hmatch := hvs pc.toNat hpc desc hdescW
  rw [hshape] at hmatch
  obtain ⟨_h1Nat, _, _, hbyte2⟩ := hmatch
  have hpc1 : (pc + 1).toNat < P.code.size := by
    rw [pack_pc_add1_toNat hm _h1Nat]; exact _h1Nat
  have hf2 : ((pc + 1) * 8).toNat + 8 ≤ pp.words.size := by
    rw [pack_pc_mul8_toNat hm hpc1, hwv]; omega
  have hidx2 : (pc.toNat + 1) * 8 = ((pc + 1) * 8).toNat := by
    rw [pack_pc_mul8_toNat hm hpc1, pack_pc_add1_toNat hm _h1Nat]
  have hop2 : @pb0 pp.words ((pc + 1) * 8) hf2 = k2.opcode := by
    rw [pb0_eq_getElem hf2 hidx2]; exact hbyte2
  exact ⟨_h1Nat, hf2, hop2, hcode1⟩

public theorem superTriple_info {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pc : USize} (hpc : pc.toNat < P.code.size)
    (hf1 : (pc * 8).toNat + 8 ≤ w.size) {k1 k2 k3 : BaseKind}
    (hd : ∃ desc, superDescOfOp? (@pb0 w (pc * 8) hf1) = some desc ∧
      desc.shape = .triple k1 k2 k3) :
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
    have hraw := decodeBaseWord_of_checkPacked hchk hpc hdesc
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
    (hop : @pb0 w (pc' * 8) hf' = k.opcode) :
    P.code.uget pc' hpc' =
      decodeBaseWord k w (pc' * 8) hf' (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1) := by
  subst hw
  have hdec := decodeWord_of_checkPacked_base hchk hpc' (hop ▸ superDescOfOp?_baseKind k)
  exact decodeBaseWord_of_decodeWord hop hdec

public theorem superDescOfOp?_some_cases {op : UInt8} {d : SuperDesc}
    (h : superDescOfOp? op = some d) :
    op.toNat ≤ 40 ∨
      op ∈ ([43, 49, 52, 53, 54, 55, 56, 59, 60, 62, 63, 64, 69, 71, 73, 76, 79] : List UInt8) := by
  cases hidx : superIdxOfOp? op with
  | none =>
    unfold superDescOfOp? at h
    rw [hidx] at h
    cases h
  | some _ =>
    unfold superIdxOfOp? at hidx
    split at hidx <;> cases hidx <;>
      first | exact Or.inl (by decide) | exact Or.inr (by simp)

/-- Generic `@[always_inline]` pair superinstruction executor wired to `execSuperPair`. -/
@[expose, always_inline] public def stepSuperPair (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : BankHalts P ⟨pc, hi, mem, bank⟩)
    (hf1 : (pc * 8).toNat + 8 ≤ w.size)
    (k1 k2 : BaseKind) (hft1 : k1.isFallthrough = true)
    (hd : ∃ desc, superDescOfOp? (@pb0 w (pc * 8) hf1) = some desc ∧
      desc.shape = .pair k1 k2) : BankOut :=
  have hm := (checkPacked_sound hchk).1
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hs := hp.bankSafe
  have hinfo := superPair_info hchk hw hs.hpc hf1 hd
  have hf2 : ((pc + 1) * 8).toNat + 8 ≤ w.size := hinfo.2.1
  have hop2 : @pb0 w ((pc + 1) * 8) hf2 = k2.opcode := hinfo.2.2.1
  have hcode1 := hinfo.2.2.2
  have hins1 : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k1 w (pc * 8) hf1 hz) :=
    instrSafe_decodeBaseWord_irrel k1 w (pc * 8) hf1 hz pc pc hi mem bank.toStack [] bank.retCount 0
      (hcode1 ▸ hs.hins)
  have hstep2 : ∀ (hi1 mem1 : ByteArray),
      VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hs.hmem hs.hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w (pc * 8) hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 1, hi1, mem1, [], 0⟩
        (decodeBaseWord k2 w ((pc + 1) * 8) hf2 hz) := fun hi1 mem1 haux1 =>
    have hloop1 : stepBank P ⟨pc, hi, mem, bank⟩ hs = .next (pc + 1) hi1 mem1 bank :=
      stepBank_of_baseAux hs hcode1 haux1
    have hp1 := hp.next hloop1
    have hcode2 := baseWord_code_at_off hchk hw hp1.bankSafe.hpc hf2 hop2
    instrSafe_decodeBaseWord_irrel k2 w ((pc + 1) * 8) hf2 hz (pc + 1) (pc + 1) hi1 mem1
      bank.toStack [] bank.retCount 0 (hcode2 ▸ hp1.bankSafe.hins)
  execSuperPair P k1 k2 hft1 w (pc * 8) ((pc + 1) * 8) hf1 hf2 hz pc hi mem hs.hhi hs.hmem
    hins1 hstep2 fun _ _ _ _ _ pc2 hi2 mem2 _ _ _ _ _ => .next pc2 hi2 mem2 bank

public theorem stepSuperPair_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : BankHalts P ⟨pc, hi, mem, bank⟩)
    (hf1 : (pc * 8).toNat + 8 ≤ w.size)
    (k1 k2 : BaseKind) (hft1 : k1.isFallthrough = true)
    (hd : ∃ desc, superDescOfOp? (@pb0 w (pc * 8) hf1) = some desc ∧
      desc.shape = .pair k1 k2) :
    PackedStepRel P ⟨pc, hi, mem, bank⟩
      (stepSuperPair P pp hchk w hw pc hi mem bank hp hf1 k1 k2 hft1 hd) := by
  have hinfo := superPair_info hchk hw hp.bankSafe.hpc hf1 hd
  have hf2 := hinfo.2.1
  have hop2 := hinfo.2.2.1
  have hcode1 := hinfo.2.2.2
  unfold stepSuperPair
  apply execSuperPair_spec
  intro _ hi1 mem1 _ _ pc2 hi2 mem2 _ _ _ haux1 haux2
  have hloop1 := stepBank_of_baseAux hp.bankSafe hcode1 haux1
  have hp1 := hp.next hloop1
  have hcode2 := baseWord_code_at_off hchk hw hp1.bankSafe.hpc hf2 hop2
  have hloop2 := stepBank_of_baseAux hp1.bankSafe hcode2 haux2
  exact PackedStepRel.trans hp.bankSafe hloop1 (.next pc2 hi2 mem2 bank)
    (PackedStepRel.one hp1.bankSafe (.next pc2 hi2 mem2 bank) hloop2)

/-- Generic `@[always_inline]` triple superinstruction executor wired to `execSuperTriple`. -/
@[expose, always_inline] public def stepSuperTriple (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : BankHalts P ⟨pc, hi, mem, bank⟩)
    (hf1 : (pc * 8).toNat + 8 ≤ w.size)
    (k1 k2 k3 : BaseKind) (hft1 : k1.isFallthrough = true) (hft2 : k2.isFallthrough = true)
    (hd : ∃ desc, superDescOfOp? (@pb0 w (pc * 8) hf1) = some desc ∧
      desc.shape = .triple k1 k2 k3) : BankOut :=
  have hm := (checkPacked_sound hchk).1
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hs := hp.bankSafe
  have hinfo := superTriple_info hchk hw hs.hpc hf1 hd
  have hf2 : ((pc + 1) * 8).toNat + 8 ≤ w.size := hinfo.2.1
  have hf3 : ((pc + 2) * 8).toNat + 8 ≤ w.size := hinfo.2.2.1
  have hop2 : @pb0 w ((pc + 1) * 8) hf2 = k2.opcode := hinfo.2.2.2.1
  have hop3 : @pb0 w ((pc + 2) * 8) hf3 = k3.opcode := hinfo.2.2.2.2.1
  have hcode1 := hinfo.2.2.2.2.2
  have hins1 : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k1 w (pc * 8) hf1 hz) :=
    instrSafe_decodeBaseWord_irrel k1 w (pc * 8) hf1 hz pc pc hi mem bank.toStack [] bank.retCount 0
      (hcode1 ▸ hs.hins)
  have hstep2 : ∀ (hi1 mem1 : ByteArray),
      VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hs.hmem hs.hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w (pc * 8) hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 1, hi1, mem1, [], 0⟩
        (decodeBaseWord k2 w ((pc + 1) * 8) hf2 hz) := fun hi1 mem1 haux1 =>
    have hloop1 := stepBank_of_baseAux hs hcode1 haux1
    have hp1 := hp.next hloop1
    have hcode2 := baseWord_code_at_off hchk hw hp1.bankSafe.hpc hf2 hop2
    instrSafe_decodeBaseWord_irrel k2 w ((pc + 1) * 8) hf2 hz (pc + 1) (pc + 1) hi1 mem1
      bank.toStack [] bank.retCount 0 (hcode2 ▸ hp1.bankSafe.hins)
  have hstep3 : ∀ (hi1 mem1 : ByteArray) (hhi1 : hi1.size < USize.size)
      (hmem1 : mem1.size < USize.size)
      (haux1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hs.hmem hs.hhi
        superNilPoolOk false (fun h => Bool.noConfusion h)
        (decodeBaseWord k1 w (pc * 8) hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
      (hi2 mem2 : ByteArray),
      VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ hmem1 hhi1 superNilPoolOk
        false (fun h => Bool.noConfusion h) (decodeBaseWord k2 w ((pc + 1) * 8) hf2 hz)
        (hstep2 hi1 mem1 haux1) = .next (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 2, hi2, mem2, [], 0⟩
        (decodeBaseWord k3 w ((pc + 2) * 8) hf3 hz) :=
    fun hi1 mem1 _hhi1 _hmem1 haux1 hi2 mem2 haux2 =>
      have hloop1 := stepBank_of_baseAux hs hcode1 haux1
      have hp1 := hp.next hloop1
      have hcode2 := baseWord_code_at_off hchk hw hp1.bankSafe.hpc hf2 hop2
      have haux2' : VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩
          hp1.bankSafe.hmem hp1.bankSafe.hhi superNilPoolOk false
          (fun h => Bool.noConfusion h) (decodeBaseWord k2 w ((pc + 1) * 8) hf2 hz)
          (hstep2 hi1 mem1 haux1) = .next (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩ := haux2
      have hloop2 := stepBank_of_baseAux hp1.bankSafe hcode2 haux2'
      have hp2 := hp1.next hloop2
      have hcode3 := baseWord_code_at_off hchk hw hp2.bankSafe.hpc hf3 hop3
      instrSafe_decodeBaseWord_irrel k3 w ((pc + 2) * 8) hf3 hz (pc + 2) (pc + 2) hi2 mem2
        bank.toStack [] bank.retCount 0 (hcode3 ▸ hp2.bankSafe.hins)
  execSuperTriple P k1 k2 k3 hft1 hft2 w (pc * 8) ((pc + 1) * 8) ((pc + 2) * 8) hf1 hf2 hf3 hz
    pc hi mem hs.hhi hs.hmem hins1 hstep2 hstep3
    fun _ _ _ _ _ _ _ _ _ _ pc3 hi3 mem3 _ _ _ _ _ _ _ => .next pc3 hi3 mem3 bank

public theorem stepSuperTriple_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : BankHalts P ⟨pc, hi, mem, bank⟩)
    (hf1 : (pc * 8).toNat + 8 ≤ w.size)
    (k1 k2 k3 : BaseKind) (hft1 : k1.isFallthrough = true) (hft2 : k2.isFallthrough = true)
    (hd : ∃ desc, superDescOfOp? (@pb0 w (pc * 8) hf1) = some desc ∧
      desc.shape = .triple k1 k2 k3) :
    PackedStepRel P ⟨pc, hi, mem, bank⟩
      (stepSuperTriple P pp hchk w hw pc hi mem bank hp hf1 k1 k2 k3 hft1 hft2 hd) := by
  have hinfo := superTriple_info hchk hw hp.bankSafe.hpc hf1 hd
  have hf2 := hinfo.2.1
  have hf3 := hinfo.2.2.1
  have hop2 := hinfo.2.2.2.1
  have hop3 := hinfo.2.2.2.2.1
  have hcode1 := hinfo.2.2.2.2.2
  unfold stepSuperTriple
  apply execSuperTriple_spec
  intro _ hi1 mem1 _ _ _ hi2 mem2 _ _ pc3 hi3 mem3 _ _ _ _ haux1 haux2 haux3
  have hloop1 := stepBank_of_baseAux hp.bankSafe hcode1 haux1
  have hp1 := hp.next hloop1
  have hcode2 := baseWord_code_at_off hchk hw hp1.bankSafe.hpc hf2 hop2
  have hloop2 := stepBank_of_baseAux hp1.bankSafe hcode2 haux2
  have hp2 := hp1.next hloop2
  have hcode3 := baseWord_code_at_off hchk hw hp2.bankSafe.hpc hf3 hop3
  have hloop3 := stepBank_of_baseAux hp2.bankSafe hcode3 haux3
  exact PackedStepRel.trans hp.bankSafe hloop1 (.next pc3 hi3 mem3 bank)
    (PackedStepRel.trans hp1.bankSafe hloop2 (.next pc3 hi3 mem3 bank)
      (PackedStepRel.one hp2.bankSafe (.next pc3 hi3 mem3 bank) hloop3))

/-- Secondary dispatch (`41..126` base ops + secondary superops). -/
@[expose, always_inline] public def stepPackSecondary (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : BankHalts P ⟨pc, hi, mem, bank⟩)
    (hf : (pc * 8).toNat + 8 ≤ w.size) : BankOut :=
  have hs := hp.bankSafe
  have hmem : mem.size < USize.size := hs.hmem
  have hhi : hi.size < USize.size := hs.hhi
  have hbank : CallBankOk bank := hs.hbank
  have hm : checkMeta P pp = true := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hpc : pc.toNat < P.code.size := hs.hpc
  let o : USize := pc * 8
  let hdecBase (op : UInt8) (hOp : pb0 w hf = op) (hns : superDescOfOp? op = none) :
      decodeWord w env.consts env.cold o hf hz = some (P.code.uget pc hpc) := by
    subst henv; exact decodeBase_of_op hchk hw hpc hf hOp hns
  match hOp : pb0 w hf with
  | 41 =>
    have h := cast_hins (dec_op41 hOp (hdecBase 41 hOp rfl)) hp.bankSafe.hins
    let addr := pg2 w o hf hz hi hhi h.2.1
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) (ld1 mem addr.toUSize (h.2.2 hhi h.2.1)) h.1
  | 42 =>
    have h := cast_hins (dec_op42 hOp (hdecBase 42 hOp rfl)) hp.bankSafe.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1
    .next (pc + 1) hi (st8 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) bank
  | 43 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .movI32 .movI32 rfl
      ⟨⟨43, .pair .movI32 .movI32⟩, by rw [hOp]; rfl, rfl⟩
  | 44 =>
    have h := cast_hins (dec_op44 hOp (hdecBase 44 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 ^^^ pg3 w o hf hz hi hhi h.2.2) h.1
  | 45 => .next (pimm w o hf hz).toUSize hi mem bank
  | 46 =>
    have h := cast_hins (dec_op46 hOp (hdecBase 46 hOp rfl)) hp.bankSafe.hins
    packBr w o hf hz pc hi mem bank (pg1 w o hf hz hi hhi h.1 != pg2 w o hf hz hi hhi h.2)
  | 47 =>
    have h := cast_hins (dec_op47 hOp (hdecBase 47 hOp rfl)) hp.bankSafe.hins
    let v := (pg2 w o hf hz hi hhi h.2 * (pimm w o hf hz).toUInt64) &&& 0xffffffff
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 48 =>
    have h := cast_hins (dec_op48 hOp (hdecBase 48 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 &&& pg3 w o hf hz hi hhi h.2.2) h.1
  | 49 =>
    stepSuperTriple P pp hchk w hw pc hi mem bank hp hf .st8 .addI64 .jmp rfl rfl
      ⟨⟨49, .triple .st8 .addI64 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 50 =>
    have hcb := dec_op50_bound hOp (hdecBase 50 hOp rfl)
    have h := cast_hins (dec_op50 hOp (hdecBase 50 hOp rfl)) hp.bankSafe.hins
    packBr w o hf hz pc hi mem bank
      ((pg1 w o hf hz hi hhi h &&& packLdPool env.consts (pb2 w o hf hz) hcb) != 0)
  | 51 =>
    have h := cast_hins (dec_op51 hOp (hdecBase 51 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      ((pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2) &&& 0xffffffff) h.1
  | 52 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .addI64 .ld8 rfl
      ⟨⟨52, .pair .addI64 .ld8⟩, by rw [hOp]; rfl, rfl⟩
  | 53 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .lshrI .juge rfl
      ⟨⟨53, .pair .lshrI .juge⟩, by rw [hOp]; rfl, rfl⟩
  | 54 =>
    stepSuperTriple P pp hchk w hw pc hi mem bank hp hf .addM64 .ld1 .jeqI8 rfl rfl
      ⟨⟨54, .triple .addM64 .ld1 .jeqI8⟩, by rw [hOp]; rfl, rfl⟩
  | 55 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .movI32 .jmp rfl
      ⟨⟨55, .pair .movI32 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 56 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .cmpIuge32 .jnz rfl
      ⟨⟨56, .pair .cmpIuge32 .jnz⟩, by rw [hOp]; rfl, rfl⟩
  | 57 =>
    have h := cast_hins (dec_op57 hOp (hdecBase 57 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 * (pimm w o hf hz).toUInt64) h.1
  | 58 =>
    have h := cast_hins (dec_op58 hOp (hdecBase 58 hOp rfl)) hp.bankSafe.hins
    let v := (pg2 w o hf hz hi hhi h.2 - (pimm w o hf hz).toUInt64) &&& 0xffffffff
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 59 =>
    stepSuperTriple P pp hchk w hw pc hi mem bank hp hf .st8 .addI32 .jmp rfl rfl
      ⟨⟨59, .triple .st8 .addI32 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 60 =>
    stepSuperTriple P pp hchk w hw pc hi mem bank hp hf .addM64 .ld8 .subb rfl rfl
      ⟨⟨60, .triple .addM64 .ld8 .subb⟩, by rw [hOp]; rfl, rfl⟩
  | 61 =>
    have h := cast_hins (dec_op61 hOp (hdecBase 61 hOp rfl)) hp.bankSafe.hins
    packBr w o hf hz pc hi mem bank ((pg1 w o hf hz hi hhi h &&& (pb2 w o hf hz).toUInt64) != 0)
  | 62 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .ld4x .addI64 rfl
      ⟨⟨62, .pair .ld4x .addI64⟩, by rw [hOp]; rfl, rfl⟩
  | 63 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .ld4x .st4 rfl
      ⟨⟨63, .pair .ld4x .st4⟩, by rw [hOp]; rfl, rfl⟩
  | 64 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .addM64 .ld4x rfl
      ⟨⟨64, .pair .addM64 .ld4x⟩, by rw [hOp]; rfl, rfl⟩
  | 65 =>
    have h := cast_hins (dec_op65 hOp (hdecBase 65 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 - pg3 w o hf hz hi hhi h.2.2) h.1
  | 66 =>
    have h := cast_hins (dec_op66 hOp (hdecBase 66 hOp rfl)) hp.bankSafe.hins
    let addr := pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2.1 +
      (pimm w o hf hz).toUInt64
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (ld1 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1)) h.1
  | 67 =>
    have hcb := dec_op67_bound hOp (hdecBase 67 hOp rfl)
    have h := cast_hins (dec_op67 hOp (hdecBase 67 hOp rfl)) hp.bankSafe.hins
    packBr w o hf hz pc hi mem bank
      (pg1 w o hf hz hi hhi h == packLdPool env.consts (pb2 w o hf hz) hcb)
  | 68 =>
    have h := cast_hins (dec_op68 hOp (hdecBase 68 hOp rfl)) hp.bankSafe.hins
    CallBank.execRet hi mem bank (ps1 w o hf hz) hhi hbank h.1 h.2
  | 69 =>
    stepSuperTriple P pp hchk w hw pc hi mem bank hp hf .ld4 .addI64 .andI32 rfl rfl
      ⟨⟨69, .triple .ld4 .addI64 .andI32⟩, by rw [hOp]; rfl, rfl⟩
  | 70 =>
    have h := cast_hins (dec_op70 hOp (hdecBase 70 hOp rfl)) hp.bankSafe.hins
    let r := CallBank.execCall env.fns pc hi bank (pimm w o hf hz) (ps1 w o hf hz) (ps2 w o hf hz)
      hhi hbank (pack_call_arg hfns h) (pack_call_slice hfns h) (pack_call_ar hfns h)
    .next r.1 r.2.1 mem r.2.2
  | 71 =>
    stepSuperTriple P pp hchk w hw pc hi mem bank hp hf .shlI32 .ld1x .jeqI8 rfl rfl
      ⟨⟨71, .triple .shlI32 .ld1x .jeqI8⟩, by rw [hOp]; rfl, rfl⟩
  | 72 =>
    have h := cast_hins (dec_op72 hOp (hdecBase 72 hOp rfl)) hp.bankSafe.hins
    packBr w o hf hz pc hi mem bank ((pg1 w o hf hz hi hhi h &&& (pb2 w o hf hz).toUInt64) == 0)
  | 73 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .addM64 .ld8 rfl
      ⟨⟨73, .pair .addM64 .ld8⟩, by rw [hOp]; rfl, rfl⟩
  | 74 =>
    have h := cast_hins (dec_op74 hOp (hdecBase 74 hOp rfl)) hp.bankSafe.hins
    let v := if (pimm w o hf hz).toUInt64 ≤ pg2 w o hf hz hi hhi h.2 then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 75 =>
    have h := cast_hins (dec_op75 hOp (hdecBase 75 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 ||| (pimm w o hf hz).toUInt64) h.1
  | 76 =>
    stepSuperTriple P pp hchk w hw pc hi mem bank hp hf .ld4x .ld1x .jneI8 rfl rfl
      ⟨⟨76, .triple .ld4x .ld1x .jneI8⟩, by rw [hOp]; rfl, rfl⟩
  | 77 =>
    have h := cast_hins (dec_op77 hOp (hdecBase 77 hOp rfl)) hp.bankSafe.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1
    .next (pc + 1) hi (st1 mem addr.toUSize vv (h.2.2 hhi h.2.1)) bank
  | 78 =>
    have h := cast_hins (dec_op78 hOp (hdecBase 78 hOp rfl)) hp.bankSafe.hins
    let v := if pg2 w o hf hz hi hhi h.2 < (pimm w o hf hz).toUInt64 then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 79 =>
    stepSuperTriple P pp hchk w hw pc hi mem bank hp hf .ld1x .cmpIsge8 .jnz rfl rfl
      ⟨⟨79, .triple .ld1x .cmpIsge8 .jnz⟩, by rw [hOp]; rfl, rfl⟩
  | 80 =>
    have h := cast_hins (dec_op80 hOp (hdecBase 80 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 * pg3 w o hf hz hi hhi h.2.2) h.1
  | 81 =>
    have h := cast_hins (dec_op81 hOp (hdecBase 81 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 >>> (pg3 w o hf hz hi hhi h.2.2 &&& 63)) h.1
  | 82 =>
    have hcb := dec_op82_bound hOp (hdecBase 82 hOp rfl)
    have h := cast_hins (dec_op82 hOp (hdecBase 82 hOp rfl)) hp.bankSafe.hins
    let c := packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& c) h.1
  | 83 =>
    have h := cast_hins (dec_op83 hOp (hdecBase 83 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 <<< (pg3 w o hf hz hi hhi h.2.2 &&& 63)) h.1
  | 84 =>
    have h := cast_hins (dec_op84 hOp (hdecBase 84 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      ((pg2 w o hf hz hi hhi h.2.1 - pg3 w o hf hz hi hhi h.2.2) &&& 0xffffffff) h.1
  | 85 =>
    have h := cast_hins (dec_op85 hOp (hdecBase 85 hOp rfl)) hp.bankSafe.hins
    let va := pg3 w o hf hz hi hhi h.2.2.1
    let s1 := va + pg4 w o hf hz hi hhi h.2.2.2.1
    let s2 := s1 + (decide (pg5 w o hf hz hi hhi h.2.2.2.2 != 0)).toUInt64
    let r1 : UInt64 := (decide (s1 < va)).toUInt64 ||| (decide (s2 < s1)).toUInt64
    packSet2 pc hi mem bank hhi (ps1 w o hf hz) (ps2 w o hf hz) s2 r1 h.1 h.2.1
  | 86 =>
    have hcb := dec_op86_bound hOp (hdecBase 86 hOp rfl)
    have h := cast_hins (dec_op86 hOp (hdecBase 86 hOp rfl)) hp.bankSafe.hins
    let v := if packLdPool env.consts (pb3 w o hf hz) hcb ≤ pg2 w o hf hz hi hhi h.2 then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 87 =>
    have hcb := dec_op87_bound hOp (hdecBase 87 hOp rfl)
    have h := cast_hins (dec_op87 hOp (hdecBase 87 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb) h
  | 88 =>
    have h := cast_hins (dec_op88 hOp (hdecBase 88 hOp rfl)) hp.bankSafe.hins
    let v := if packSext8Cmp (pg2 w o hf hz hi hhi h.2) (pimm w o hf hz).toUInt64 then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 89 =>
    have h := cast_hins (dec_op89 hOp (hdecBase 89 hOp rfl)) hp.bankSafe.hins
    let va := pg3 w o hf hz hi hhi h.2.2.1
    let vb := pg4 w o hf hz hi hhi h.2.2.2
    packSet2 pc hi mem bank hhi (ps1 w o hf hz) (ps2 w o hf hz) (va * vb)
      (VM.vmMulHi64 va vb) h.1 h.2.1
  | 90 =>
    have h := cast_hins (dec_op90 hOp (hdecBase 90 hOp rfl)) hp.bankSafe.hins
    let v := if pg2 w o hf hz hi hhi h.2 == (pimm w o hf hz).toUInt64 then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 91 =>
    have h := cast_hins (dec_op91 hOp (hdecBase 91 hOp rfl)) hp.bankSafe.hins
    let v := ld1 mem (pg1 w o hf hz hi hhi h.1 + pg2 w o hf hz hi hhi h.2.1).toUSize
      (h.2.2 hhi h.1 h.2.1)
    packBr w o hf hz pc hi mem bank ((v &&& 0x80) == 0)
  | 92 =>
    have hcb := dec_op92_bound hOp (hdecBase 92 hOp rfl)
    have h := cast_hins (dec_op92 hOp (hdecBase 92 hOp rfl)) hp.bankSafe.hins
    let c := packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 ||| c) h.1
  | 93 =>
    have h := cast_hins (dec_op93 hOp (hdecBase 93 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) (~~~pg2 w o hf hz hi hhi h.2) h.1
  | 94 =>
    have h := cast_hins (dec_op94 hOp (hdecBase 94 hOp rfl)) hp.bankSafe.hins
    let v := if pg2 w o hf hz hi hhi h.2 != (pimm w o hf hz).toUInt64 then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 95 =>
    have h := cast_hins (dec_op95 hOp (hdecBase 95 hOp rfl)) hp.bankSafe.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
    .next (pc + 1) hi (st8 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) bank
  | 96 =>
    have h := cast_hins (dec_op96 hOp (hdecBase 96 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& 0xff) h.1
  | 97 =>
    have hcb := dec_op97_bound hOp (hdecBase 97 hOp rfl)
    have h := cast_hins (dec_op97 hOp (hdecBase 97 hOp rfl)) hp.bankSafe.hins
    packBr w o hf hz pc hi mem bank
      ((pg1 w o hf hz hi hhi h &&& packLdPool env.consts (pb2 w o hf hz) hcb) == 0)
  | 98 =>
    have h := cast_hins (dec_op98 hOp (hdecBase 98 hOp rfl)) hp.bankSafe.hins
    packBr w o hf hz pc hi mem bank ((pg1 w o hf hz hi hhi h &&& 0x80) != 0)
  | 99 =>
    have hcb := dec_op99_bound hOp (hdecBase 99 hOp rfl)
    have h := cast_hins (dec_op99 hOp (hdecBase 99 hOp rfl)) hp.bankSafe.hins
    let v := if pg2 w o hf hz hi hhi h.2 < packLdPool env.consts (pb3 w o hf hz) hcb then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 100 =>
    have h := cast_hins (dec_op100 hOp (hdecBase 100 hOp rfl)) hp.bankSafe.hins
    let v := if pg2 w o hf hz hi hhi h.2.1 == pg3 w o hf hz hi hhi h.2.2 then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 101 =>
    have h := cast_hins (dec_op101 hOp (hdecBase 101 hOp rfl)) hp.bankSafe.hins
    let v :=
      if (pg2 w o hf hz hi hhi h.2).toInt64 < (pimm w o hf hz).toUInt64.toInt64 then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 102 =>
    have h := cast_hins (dec_op102 hOp (hdecBase 102 hOp rfl)) hp.bankSafe.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2.1 +
      (pimm w o hf hz).toUInt64
    .next (pc + 1) hi (st1 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1)) bank
  | 103 =>
    have h := cast_hins (dec_op103 hOp (hdecBase 103 hOp rfl)) hp.bankSafe.hins
    let i := ps1 w o hf hz
    let lim := ps2 w o hf hz
    let vi := Frame.get hi i h.1 hhi + 1
    let hi' := Frame.set hi i vi h.1 hhi
    have hsz' : hi'.size = hi.size := Frame.set_size hi i vi h.1 hhi
    have hlim : Frame.SlotOk hi' lim := by unfold Frame.SlotOk; rw [hsz']; exact h.2
    let vlim := Frame.get hi' lim hlim (hsz' ▸ hhi)
    if vi < vlim then .next (pimm w o hf hz).toUSize hi' mem bank
    else .next (pc + 1) hi' mem bank
  | 104 =>
    have h := cast_hins (dec_op104 hOp (hdecBase 104 hOp rfl)) hp.bankSafe.hins
    let v := if pg3 w o hf hz hi hhi h.2.2 ≤ pg2 w o hf hz hi hhi h.2.1 then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 105 =>
    have h := cast_hins (dec_op105 hOp (hdecBase 105 hOp rfl)) hp.bankSafe.hins
    let v := if pg3 w o hf hz hi hhi h.2.2 < pg2 w o hf hz hi hhi h.2.1 then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 106 =>
    have h := cast_hins (dec_op106 hOp (hdecBase 106 hOp rfl)) hp.bankSafe.hins
    let v := if pg2 w o hf hz hi hhi h.2.1 ≤ pg3 w o hf hz hi hhi h.2.2 then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 107 =>
    have h := cast_hins (dec_op107 hOp (hdecBase 107 hOp rfl)) hp.bankSafe.hins
    let va := pg3 w o hf hz hi hhi h.2.2.1
    let vb := pg4 w o hf hz hi hhi h.2.2.2.1
    let cin : UInt64 := (decide (pg5 w o hf hz hi hhi h.2.2.2.2 != 0)).toUInt64
    let r1 : UInt64 := (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
    packSet2 pc hi mem bank hhi (ps1 w o hf hz) (ps2 w o hf hz) (va - vb - cin) r1 h.1 h.2.1
  | 108 =>
    have h := cast_hins (dec_op108 hOp (hdecBase 108 hOp rfl)) hp.bankSafe.hins
    let v := if pg2 w o hf hz hi hhi h.2 ≤ (pimm w o hf hz).toUInt64 then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 109 =>
    have h := cast_hins (dec_op109 hOp (hdecBase 109 hOp rfl)) hp.bankSafe.hins
    let v := if (pimm w o hf hz).toUInt64 < pg2 w o hf hz hi hhi h.2 then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 110 =>
    have h := cast_hins (dec_op110 hOp (hdecBase 110 hOp rfl)) hp.bankSafe.hins
    let v := if pg2 w o hf hz hi hhi h.2.1 < pg3 w o hf hz hi hhi h.2.2 then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 111 =>
    have h := cast_hins (dec_op111 hOp (hdecBase 111 hOp rfl)) hp.bankSafe.hins
    let v := if pg2 w o hf hz hi hhi h.2.1 != pg3 w o hf hz hi hhi h.2.2 then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 112 =>
    have h := cast_hins (dec_op112 hOp (hdecBase 112 hOp rfl)) hp.bankSafe.hins
    let v := ld1 mem (pg1 w o hf hz hi hhi h.1 + pg2 w o hf hz hi hhi h.2.1).toUSize
      (h.2.2 hhi h.1 h.2.1)
    packBr w o hf hz pc hi mem bank (v - 1 < 0x7f)
  | 113 =>
    have h := cast_hins (dec_op113 hOp (hdecBase 113 hOp rfl)) hp.bankSafe.hins
    packBr w o hf hz pc hi mem bank ((pg1 w o hf hz hi hhi h &&& 0xff) - 1 < 0x7f)
  | 114 =>
    have hcb := dec_op114_bound hOp (hdecBase 114 hOp rfl)
    have h := cast_hins (dec_op114 hOp (hdecBase 114 hOp rfl)) hp.bankSafe.hins
    let c := packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 + c) h.1
  | 115 =>
    have hcb := dec_op115_bound hOp (hdecBase 115 hOp rfl)
    have h := cast_hins (dec_op115 hOp (hdecBase 115 hOp rfl)) hp.bankSafe.hins
    let c := packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 * c) h.1
  | 116 =>
    have hcb := dec_op116_bound hOp (hdecBase 116 hOp rfl)
    have h := cast_hins (dec_op116 hOp (hdecBase 116 hOp rfl)) hp.bankSafe.hins
    let c := packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 - c) h.1
  | 117 =>
    have h := cast_hins (dec_op117 hOp (hdecBase 117 hOp rfl)) hp.bankSafe.hins
    let v := (packSext64 (pb3 w o hf hz) (pg2 w o hf hz hi hhi h.2)).toUInt64
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 118 =>
    have h := cast_hins (dec_op118 hOp (hdecBase 118 hOp rfl)) hp.bankSafe.hins
    let sh := (pb4 w o hf hz).toUInt64
    let amt := (pb3 w o hf hz).toUInt64
    let v := (((pg2 w o hf hz hi hhi h.2 <<< sh).toInt64) >>> (sh + amt).toInt64).toUInt64
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 119 =>
    have h := cast_hins (dec_op119 hOp (hdecBase 119 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) (0 - pg2 w o hf hz hi hhi h.2) h.1
  | 120 =>
    have h := cast_hins (dec_op120 hOp (hdecBase 120 hOp rfl)) hp.bankSafe.hins
    let v := (pg2 w o hf hz hi hhi h.2.1 <<< (pg3 w o hf hz hi hhi h.2.2 &&& 31)) &&& 0xffffffff
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 121 =>
    have h := cast_hins (dec_op121 hOp (hdecBase 121 hOp rfl)) hp.bankSafe.hins
    let v := pg2 w o hf hz hi hhi h.2.1 >>> (pg3 w o hf hz hi hhi h.2.2 &&& 31)
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 122 =>
    have h := cast_hins (dec_op122 hOp (hdecBase 122 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      ((~~~pg2 w o hf hz hi hhi h.2) &&& 0xffffffff) h.1
  | 123 =>
    have h := cast_hins (dec_op123 hOp (hdecBase 123 hOp rfl)) hp.bankSafe.hins
    let sh := pb3 w o hf hz
    let v :=
      if packSext64 sh (pg2 w o hf hz hi hhi h.2) < packSext64 sh (pimm w o hf hz).toUInt64
      then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 124 =>
    have h := cast_hins (dec_op124 hOp (hdecBase 124 hOp rfl)) hp.bankSafe.hins
    let sh := pb3 w o hf hz
    let v :=
      if packSext64 sh (pg2 w o hf hz hi hhi h.2) ≤ packSext64 sh (pimm w o hf hz).toUInt64
      then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 125 =>
    have h := cast_hins (dec_op125 hOp (hdecBase 125 hOp rfl)) hp.bankSafe.hins
    let sh := pb3 w o hf hz
    let v :=
      if packSext64 sh (pimm w o hf hz).toUInt64 < packSext64 sh (pg2 w o hf hz hi hhi h.2)
      then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | 126 =>
    have h := cast_hins (dec_op126 hOp (hdecBase 126 hOp rfl)) hp.bankSafe.hins
    let sh := pb3 w o hf hz
    let v :=
      if packSext64 sh (pimm w o hf hz).toUInt64 ≤ packSext64 sh (pg2 w o hf hz hi hhi h.2)
      then 1 else 0
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) v h.1
  | _ => .next pc hi mem bank

/-- Fast packed dispatch (`disp41` primary `0..40` + `255` cold + secondary `41..126`). -/
@[expose, always_inline] public def stepPacked (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : BankHalts P ⟨pc, hi, mem, bank⟩) : BankOut :=
  have hs := hp.bankSafe
  have hmem : mem.size < USize.size := hs.hmem
  have hhi : hi.size < USize.size := hs.hhi
  have hbank : CallBankOk bank := hs.hbank
  have hm : checkMeta P pp = true := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hpc : pc.toNat < P.code.size := hs.hpc
  let o : USize := pc * 8
  have hf : o.toNat + 8 ≤ w.size := by
    dsimp only [o]; rw [hw, pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]; omega
  let hdecBase (op : UInt8) (hOp : pb0 w hf = op) (hns : superDescOfOp? op = none) :
      decodeWord w env.consts env.cold o hf hz = some (P.code.uget pc hpc) := by
    subst henv; exact decodeBase_of_op hchk hw hpc hf hOp hns
  match hOp : pb0 w hf with
  | 0 =>
    have h := cast_hins (dec_op0 hOp (hdecBase 0 hOp rfl)) hp.bankSafe.hins
    packBr w o hf hz pc hi mem bank (pg1 w o hf hz hi hhi h.1 < pg2 w o hf hz hi hhi h.2)
  | 1 =>
    have h := cast_hins (dec_op1 hOp (hdecBase 1 hOp rfl)) hp.bankSafe.hins
    packBr w o hf hz pc hi mem bank (pg1 w o hf hz hi hhi h == (pb2 w o hf hz).toUInt64)
  | 2 =>
    stepSuperTriple P pp hchk w hw pc hi mem bank hp hf .shlI64 .addM64 .ld8 rfl rfl
      ⟨⟨2, .triple .shlI64 .addM64 .ld8⟩, by rw [hOp]; rfl, rfl⟩
  | 3 =>
    have h := cast_hins (dec_op3 hOp (hdecBase 3 hOp rfl)) hp.bankSafe.hins
    packBr w o hf hz pc hi mem bank (pg2 w o hf hz hi hhi h.2 ≤ pg1 w o hf hz hi hhi h.1)
  | 4 =>
    have h := cast_hins (dec_op4 hOp (hdecBase 4 hOp rfl)) hp.bankSafe.hins
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 2) +
      (pimm w o hf hz).toUInt64
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (ld4 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) h.1
  | 5 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .shlI64 .addM64 rfl
      ⟨⟨5, .pair .shlI64 .addM64⟩, by rw [hOp]; rfl, rfl⟩
  | 6 =>
    have h := cast_hins (dec_op6 hOp (hdecBase 6 hOp rfl)) hp.bankSafe.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1
    .next (pc + 1) hi (st4 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) bank
  | 7 =>
    stepSuperTriple P pp hchk w hw pc hi mem bank hp hf .shlI64 .addM64 .ld4 rfl rfl
      ⟨⟨7, .triple .shlI64 .addM64 .ld4⟩, by rw [hOp]; rfl, rfl⟩
  | 8 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .addI32 .jmp rfl
      ⟨⟨8, .pair .addI32 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 9 =>
    have h := cast_hins (dec_op9 hOp (hdecBase 9 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2) h.1
  | 10 =>
    have h := cast_hins (dec_op10 hOp (hdecBase 10 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) (pimm w o hf hz).toUInt64 h
  | 11 =>
    have h := cast_hins (dec_op11 hOp (hdecBase 11 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 + (pimm w o hf hz).toUInt64) h.1
  | 12 =>
    have h := cast_hins (dec_op12 hOp (hdecBase 12 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 >>> (pb3 w o hf hz).toUInt64) h.1
  | 13 =>
    have h := cast_hins (dec_op13 hOp (hdecBase 13 hOp rfl)) hp.bankSafe.hins
    packBr w o hf hz pc hi mem bank (pg1 w o hf hz hi hhi h != 0)
  | 14 =>
    stepSuperTriple P pp hchk w hw pc hi mem bank hp hf .shlI64 .or .st8 rfl rfl
      ⟨⟨14, .triple .shlI64 .or .st8⟩, by rw [hOp]; rfl, rfl⟩
  | 15 =>
    stepSuperTriple P pp hchk w hw pc hi mem bank hp hf .lshrI .addI64 .jmp rfl rfl
      ⟨⟨15, .triple .lshrI .addI64 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 16 =>
    have h := cast_hins (dec_op16 hOp (hdecBase 16 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2) h.1
  | 17 =>
    have h := cast_hins (dec_op17 hOp (hdecBase 17 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      ((pg2 w o hf hz hi hhi h.2 + (pimm w o hf hz).toUInt64) &&& 0xffffffff) h.1
  | 18 =>
    have h := cast_hins (dec_op18 hOp (hdecBase 18 hOp rfl)) hp.bankSafe.hins
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) h.1
  | 19 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .addI64 .jmp rfl
      ⟨⟨19, .pair .addI64 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 20 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .addI64 .ld4 rfl
      ⟨⟨20, .pair .addI64 .ld4⟩, by rw [hOp]; rfl, rfl⟩
  | 21 =>
    have h := cast_hins (dec_op21 hOp (hdecBase 21 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      ((pg2 w o hf hz hi hhi h.2 <<< (pb3 w o hf hz).toUInt64) &&& 0xffffffff) h.1
  | 22 =>
    have h := cast_hins (dec_op22 hOp (hdecBase 22 hOp rfl)) hp.bankSafe.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 2) +
      (pimm w o hf hz).toUInt64
    .next (pc + 1) hi (st4 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) bank
  | 23 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .cmpIult32 .jnz rfl
      ⟨⟨23, .pair .cmpIult32 .jnz⟩, by rw [hOp]; rfl, rfl⟩
  | 24 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .movI32 .st4 rfl
      ⟨⟨24, .pair .movI32 .st4⟩, by rw [hOp]; rfl, rfl⟩
  | 25 =>
    have h := cast_hins (dec_op25 hOp (hdecBase 25 hOp rfl)) hp.bankSafe.hins
    let addr := pg2 w o hf hz hi hhi h.2.1
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) h.1
  | 26 =>
    have h := cast_hins (dec_op26 hOp (hdecBase 26 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 &&& (pimm w o hf hz).toUInt64) h.1
  | 27 =>
    have h := cast_hins (dec_op27 hOp (hdecBase 27 hOp rfl)) hp.bankSafe.hins
    packBr w o hf hz pc hi mem bank (pg1 w o hf hz hi hhi h != (pb2 w o hf hz).toUInt64)
  | 28 =>
    have h := cast_hins (dec_op28 hOp (hdecBase 28 hOp rfl)) hp.bankSafe.hins
    let addr := pg2 w o hf hz hi hhi h.2.1
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) h.1
  | 29 =>
    have h := cast_hins (dec_op29 hOp (hdecBase 29 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 <<< (pb3 w o hf hz).toUInt64) h.1
  | 30 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .addM64 .ld4 rfl
      ⟨⟨30, .pair .addM64 .ld4⟩, by rw [hOp]; rfl, rfl⟩
  | 31 =>
    have h := cast_hins (dec_op31 hOp (hdecBase 31 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 ^^^ (pimm w o hf hz).toUInt64) h.1
  | 32 =>
    have h := cast_hins (dec_op32 hOp (hdecBase 32 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 ||| pg3 w o hf hz hi hhi h.2.2) h.1
  | 33 =>
    stepSuperTriple P pp hchk w hw pc hi mem bank hp hf .addI32 .shlI64 .addM64 rfl rfl
      ⟨⟨33, .triple .addI32 .shlI64 .addM64⟩, by rw [hOp]; rfl, rfl⟩
  | 34 =>
    have hcb := dec_op34_bound hOp (hdecBase 34 hOp rfl)
    have h := cast_hins (dec_op34 hOp (hdecBase 34 hOp rfl)) hp.bankSafe.hins
    packBr w o hf hz pc hi mem bank
      (pg1 w o hf hz hi hhi h != packLdPool env.consts (pb2 w o hf hz) hcb)
  | 35 =>
    have h := cast_hins (dec_op35 hOp (hdecBase 35 hOp rfl)) hp.bankSafe.hins
    packBr w o hf hz pc hi mem bank (pg1 w o hf hz hi hhi h.1 == pg2 w o hf hz hi hhi h.2)
  | 36 =>
    stepSuperPair P pp hchk w hw pc hi mem bank hp hf .mov .jmp rfl
      ⟨⟨36, .pair .mov .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 37 =>
    have h := cast_hins (dec_op37 hOp (hdecBase 37 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& 0xffffffff) h.1
  | 38 =>
    stepSuperTriple P pp hchk w hw pc hi mem bank hp hf .addM64 .ld8 .st8 rfl rfl
      ⟨⟨38, .triple .addM64 .ld8 .st8⟩, by rw [hOp]; rfl, rfl⟩
  | 39 =>
    have h := cast_hins (dec_op39 hOp (hdecBase 39 hOp rfl)) hp.bankSafe.hins
    packSet1 pc hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 - (pimm w o hf hz).toUInt64) h.1
  | 40 =>
    stepSuperTriple P pp hchk w hw pc hi mem bank hp hf .addM64 .movI32 .st1 rfl rfl
      ⟨⟨40, .triple .addM64 .movI32 .st1⟩, by rw [hOp]; rfl, rfl⟩
  | 255 =>
    have hdec := hdecBase 255 hOp rfl
    have hidx := decodeWord_cold_bound hOp hdec
    have hsafe := cast_hins (decodeWord_cold_ins hOp hdec).symm hs.hins
    stepPackCold P env hfns pc hi mem bank hmem hhi hbank (pimm w o hf hz) hidx hsafe
  | _ =>
    stepPackSecondary P pp hchk env henv w hw pc hi mem bank hp hf

end LeanQbe.T.FastInterp
