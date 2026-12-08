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
# Fuel-Free Packed 8-Byte Bytecode VM Stepper (`Pack64VMStep`)

Pure-Lean packed VM single/super/macro-step dispatcher (`stepPacked`, `stepPackSecondary`,
`stepSuperPair`, `stepSuperTriple`, `stepPackLimb`, `stepPackNatDiv`, `stepPackCold`) executing
`PackedProg` (`Pack64`) over pre-scaled `pcByte = pc * 8` (`0` per-op `pc * 8` multiplies,
STLF-free register-forwarded `K=32` superinstructions, `128 = LimbKernel`, `129 = NatDivKernel`,
`130` reserved for `FI-3` `MemKernel`, `255 = cold` escape) with single-bundle `CallBank`
(`<= 6` runtime C args), plus unified `PackHaltsByte` / `PackLtByte` / `PackStepSpec`
termination and refinement scaffolding.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-- Immutable packed VM runtime environment (`fns`, 64-bit `consts` pool, `cold` escape table,
validated `limbs` side-table, and unified `stdKernels` side-table for opcode `130`). -/
public structure PackEnv where
  fns : Array FnInfo
  consts : ByteArray
  cold : Array Instr
  limbs : Array LimbKernelDesc
  stdKernels : Array StdKernelEntry := #[]
  deriving Inhabited

@[expose, always_inline] public def packSext8 (x : UInt64) : Int64 :=
  ((x <<< (56 : UInt8).toUInt64).toInt64) >>> (56 : UInt8).toUInt64.toInt64

@[expose, always_inline] public def packSext8Cmp (a b : UInt64) : Bool :=
  packSext8 b ≤ packSext8 a

@[expose, always_inline] public def packSext64 (sh : UInt8) (x : UInt64) : Int64 :=
  let s := sh.toUInt64
  ((x <<< s).toInt64) >>> s.toInt64

/-- Scale an unscaled `BankOut` next PC (`pc`) into a pre-scaled byte offset (`pc <<< 3`). -/
@[expose, always_inline] public def bankOutToByte : BankOut → BankOut
  | .done rs mem => .done rs mem
  | .next pc hi mem bank => .next (pc <<< 3) hi mem bank

/-- Dispatch outcome for `stepPacked` / `stepPackSecondary`.
`doCall` (`op = 70`) and `doRet` (`op = 68`) are zero-payload tags eliminated at compile time
when `stepPacked` inlines into `runPackedLoop`, turning `call`/`ret` into zero-allocation,
zero-spill 6-argument sibling tail calls (`CallBank.execCallK` / `CallBank.execRetK`). -/
public inductive PackOut where
  | done (res : List UInt64) (mem : ByteArray)
  | next (pc : USize) (hi mem : ByteArray) (bank : CallBank)
  | doCall
  | doRet
  | doKernel

@[expose, always_inline] public def PackOut.ofBankOut : BankOut → PackOut
  | .done rs mem => .done rs mem
  | .next pc hi mem bank => .next pc hi mem bank

@[expose, always_inline] public def packSet1 (pcByte : USize) (hi mem : ByteArray)
    (bank : CallBank) (hhi : hi.size < USize.size)
    (d : Slot) (v : UInt64) (hd : Frame.SlotOk hi d) : PackOut :=
  .next (pcByte + 8) (Frame.set hi d v hd hhi) mem bank

@[expose, always_inline] public def packSet2 (pcByte : USize) (hi mem : ByteArray)
    (bank : CallBank) (hhi : hi.size < USize.size)
    (d0 d1 : Slot) (v0 v1 : UInt64)
    (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1) : PackOut :=
  let hi1 := Frame.set hi d0 v0 hd0 hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
  have hd1' : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [hsz1]; exact hd1
  .next (pcByte + 8) (Frame.set hi1 d1 v1 hd1' (hsz1 ▸ hhi)) mem bank

@[expose, always_inline] public def packBr (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank) (cond : Bool) : PackOut :=
  if cond then .next (pimm w o hf hz).toUSize hi mem bank
  else .next (pcByte + 8) hi mem bank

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
  bankOutToByte (stepBankAux P env.fns hfns pc hi mem bank hmem hhi hbank
    (env.cold.uget idx.toUSize hidx') hsafe')

public theorem pack_pc_shl3_u (pc : USize) : pc <<< 3 = pc * 8 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h3 : (3 : USize).toNat = 3 := by
    change 3 % USize.size = 3
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 3 < 2 ^ System.Platform.numBits))
  have h8 : (8 : USize).toNat = 8 := by
    change 8 % USize.size = 8
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 8 < 2 ^ System.Platform.numBits))
  have h3mod : 3 % System.Platform.numBits = 3 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  apply USize.toNat.inj
  rw [USize.toNat_shiftLeft, USize.toNat_mul, h3, h8, h3mod, Nat.shiftLeft_eq]

public theorem pack_pcByte_add8_u (pc : USize) : (pc + 1) * 8 = pc * 8 + 8 := by
  apply USize.toBitVec_inj.mp
  have h1 : ((1 : USize) : USize).toBitVec = 1#System.Platform.numBits := rfl
  have h8 : ((8 : USize) : USize).toBitVec = 8#System.Platform.numBits := rfl
  rw [USize.toBitVec_mul, USize.toBitVec_add, USize.toBitVec_add, USize.toBitVec_mul, h1, h8,
    BitVec.add_mul]
  simp

public theorem pack_pcByte_add16_u (pc : USize) : (pc + 2) * 8 = pc * 8 + 16 := by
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

public theorem pack_pcByte_add24_u (pc : USize) : (pc + 3) * 8 = pc * 8 + 24 := by
  apply USize.toBitVec_inj.mp
  have h3 : ((3 : USize) : USize).toBitVec = 3#System.Platform.numBits := rfl
  have h8 : ((8 : USize) : USize).toBitVec = 8#System.Platform.numBits := rfl
  have h24 : ((24 : USize) : USize).toBitVec = 24#System.Platform.numBits := rfl
  rw [USize.toBitVec_mul, USize.toBitVec_add, USize.toBitVec_add, USize.toBitVec_mul, h3, h8, h24,
    BitVec.add_mul]
  have hmul : (3#System.Platform.numBits) * (8#System.Platform.numBits) =
      24#System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [hmul]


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

public theorem isCallOrRet_decodeBaseWord (k : BaseKind) (w : ByteArray) (off : USize)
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

/-! ## Unified `PackHaltsByte` / `PackLtByte` / `PackStepSpec` Scaffolding -/

/-- Exact `n`-step halting invariant connecting a concrete `VM.State` to a `BankCfg` via
`PackStateRel` (supports base ops, superops, `LimbKernel`, and `NatDivKernel`). -/
@[expose] public def PackHaltsAt (P : Prog) (n : Nat) (c : BankCfg) : Prop :=
  ∃ s : VM.State, VM.SafeHaltsIn P n s ∧ PackStateRel P s c

/-- Pre-scaled byte-PC halting invariant (`pcByte = pc * 8`) for `runPackedLoop` and `stepPacked`,
erasing unscaled `pc` from the 6-argument C ABI. -/
@[expose] public def PackHaltsByte (P : Prog) (pcByte : USize) (hi mem : ByteArray)
    (bank : CallBank) : Prop :=
  ∃ (pc : USize) (n : Nat), pcByte = pc * 8 ∧ PackHaltsAt P n ⟨pc, hi, mem, bank⟩

public theorem packHaltsAt_bankHaltsIn {P : Prog} :
    ∀ {n : Nat} {c : BankCfg}, PackHaltsAt P n c → BankHaltsIn P n c
  | 0, c, ⟨s, .zero hs hdone, hsr⟩ => by
    obtain ⟨rs, mem, hd⟩ := hdone
    obtain ⟨hc, hmatch⟩ := stepBank_preserves_packStateRel hs hsr
    rw [hd] at hmatch
    cases hB : stepBank P c hc with
    | next _ _ _ _ => rw [hB] at hmatch; exact False.elim hmatch
    | done rsB memB => exact .zero hc ⟨rsB, memB, hB⟩
  | n + 1, c, ⟨s, .succ hs hnext, hsr⟩ => by
    obtain ⟨hc, hmatch⟩ := stepBank_preserves_packStateRel hs hsr
    refine .succ hc fun pc' hi' mem' bank' hB => ?_
    rw [hB] at hmatch
    cases hA : VM.stepSafe P s hs with
    | done _ _ => rw [hA] at hmatch; exact False.elim hmatch
    | next s' =>
      rw [hA] at hmatch
      exact packHaltsAt_bankHaltsIn ⟨s', hnext s' hA, hmatch⟩

public theorem packHaltsAt_bankHalts {P : Prog} {n : Nat} {c : BankCfg}
    (h : PackHaltsAt P n c) : BankHalts P c :=
  ⟨n, packHaltsAt_bankHaltsIn h⟩

public theorem packHaltsByte_pc_eq {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pcByte pc : USize} {hi mem : ByteArray} {bank : CallBank} {n : Nat}
    (hpcByte : pcByte = pc * 8) (h : PackHaltsAt P n ⟨pc, hi, mem, bank⟩) :
    pcByte >>> 3 = pc := by
  have hc := (packHaltsAt_bankHalts h).bankSafe
  rw [hpcByte]
  exact pack_pcByte_shr3 hm hc.hpc

public theorem packHaltsByte_pcByte {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hp : PackHaltsByte P pcByte hi mem bank) :
    pcByte = (pcByte >>> 3) * 8 := by
  obtain ⟨pc, n, hpcB, hat⟩ := hp
  rw [packHaltsByte_pc_eq hm hpcB hat]
  exact hpcB

public theorem packHaltsByte_bankHalts {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hp : PackHaltsByte P pcByte hi mem bank) :
    BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩ := by
  obtain ⟨pc, n, hpcB, hat⟩ := hp
  rw [packHaltsByte_pc_eq hm hpcB hat]
  exact packHaltsAt_bankHalts hat

public theorem packHaltsByte_bankSafe {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hp : PackHaltsByte P pcByte hi mem bank) :
    BankSafe P ⟨pcByte >>> 3, hi, mem, bank⟩ :=
  (packHaltsByte_bankHalts hm hp).bankSafe

public theorem pb0_off_eq {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) :
    @pb0 w o1 h1 = @pb0 w o2 h2 := by cases heq; rfl

public theorem pb1_off_eq {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit) :
    pb1 w o1 h1 hz = pb1 w o2 h2 hz := by cases heq; rfl

public theorem pfn23_off_eq {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit) :
    pfn23 w o1 h1 hz = pfn23 w o2 h2 hz := by cases heq; rfl

public theorem decodeWord_off_eq {w consts : ByteArray} {cold : Array Instr}
    {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit) :
    decodeWord w consts cold o1 h1 hz = decodeWord w consts cold o2 h2 hz := by cases heq; rfl

public theorem decodeBaseWord_off_eq {k : BaseKind} {w : ByteArray} {o1 o2 : USize}
    (heq : o1 = o2) (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size)
    (hz : w.size < superWordsLimit) :
    decodeBaseWord k w o1 h1 hz = decodeBaseWord k w o2 h2 hz := by cases heq; rfl

public theorem simm_off_eq {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) :
    simm w o1 h1 hz = simm w o2 h2 hz := by cases heq; rfl

public theorem decodeBase_of_op_byte {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} (hpc : (pcByte >>> 3).toNat < P.code.size)
    (hpcB : pcByte = (pcByte >>> 3) * 8)
    (hf : pcByte.toNat + 8 ≤ w.size) {op : UInt8}
    (hOp : @pb0 w pcByte hf = op) (hns : superDescOfOp? op = none) :
    decodeWord w pp.consts pp.cold pcByte hf
      (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1) =
      some (P.code.uget (pcByte >>> 3) hpc) := by
  have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf
  have hOp' : @pb0 w ((pcByte >>> 3) * 8) hf' = op := (pb0_off_eq hpcB.symm hf' hf).trans hOp
  have hd := decodeBase_of_op hchk hw hpc hf' hOp' hns
  exact (decodeWord_off_eq hpcB hf hf' _).trans hd

/-- Termination measure carrier for `runPackedLoop` over pre-scaled `pcByte`. -/
public structure PackByteCfg (P : Prog) where
  pcByte : USize
  hi : ByteArray
  mem : ByteArray
  bank : CallBank
  h : PackHaltsByte P pcByte hi mem bank

/-- Well-founded descent relation on `PackByteCfg`: every `n`-step `VM.SafeHaltsIn` witness of `b`
admits some strictly smaller `m < n`-step witness of `a`. -/
@[expose] public def PackLtByte (P : Prog) (a b : PackByteCfg P) : Prop :=
  ∀ (pcB : USize) (n : Nat) (sB : VM.State),
    b.pcByte = pcB * 8 →
    VM.SafeHaltsIn P n sB →
    PackStateRel P sB ⟨pcB, b.hi, b.mem, b.bank⟩ →
    ∃ (pcA : USize) (m : Nat) (sA : VM.State),
      a.pcByte = pcA * 8 ∧ m < n ∧
      VM.SafeHaltsIn P m sA ∧
      PackStateRel P sA ⟨pcA, a.hi, a.mem, a.bank⟩

private theorem packLtByte_acc_of_nat (P : Prog) :
    ∀ (n : Nat) (x : PackByteCfg P) (pc : USize) (s : VM.State),
      x.pcByte = pc * 8 → VM.SafeHaltsIn P n s →
      PackStateRel P s ⟨pc, x.hi, x.mem, x.bank⟩ → Acc (PackLtByte P) x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x pc s hpc hn hsr
    refine Acc.intro x fun y hy => ?_
    obtain ⟨pcY, m, sY, hpcY, hlt, hm, hsrY⟩ := hy pc n s hpc hn hsr
    exact ih m hlt y pcY sY hpcY hm hsrY

public theorem packLtByte_wf (P : Prog) : WellFounded (PackLtByte P) :=
  ⟨fun x => by
    obtain ⟨pc, n, hpc, s, hn, hsr⟩ := x.h
    exact packLtByte_acc_of_nat P n x pc s hpc hn hsr⟩

public instance instPackByteCfgWF {P : Prog} : WellFoundedRelation (PackByteCfg P) :=
  ⟨PackLtByte P, packLtByte_wf P⟩

/-- Unified semantic step specification for `stepPacked` on pre-scaled byte PC `pcByte`
(handles 1-op base, 2/3-op superops, `call`/`ret`, `cold`, `LimbKernel`, and `NatDivKernel`). -/
@[expose] public def PackStepSpec (P : Prog) (pcByte : USize) (hi mem : ByteArray)
    (bank : CallBank) (out : BankOut) : Prop :=
  ∀ (pc : USize) (n : Nat) (s : VM.State),
    pcByte = pc * 8 →
    (hn : VM.SafeHaltsIn P n s) →
    PackStateRel P s ⟨pc, hi, mem, bank⟩ →
    match out with
    | .done rs mem' =>
      (rs, mem') = VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩ ∧
      mem'.size = mem.size
    | .next pcByte' hi' mem' bank' =>
      ∃ (pc' : USize) (m : Nat) (s' : VM.State) (hm : VM.SafeHaltsIn P m s'),
        pcByte' = pc' * 8 ∧
        m < n ∧
        PackStateRel P s' ⟨pc', hi', mem', bank'⟩ ∧
        mem'.size = mem.size ∧
        VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount ⟨m, hm⟩ =
          VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩

public theorem PackStepSpec.of_next {P : Prog} {pcByte : USize} {hi mem : ByteArray}
    {bank : CallBank} {pcByte' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hspec : PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem' bank')) :
    ∃ h' : PackHaltsByte P pcByte' hi' mem' bank',
      PackLtByte P ⟨pcByte', hi', mem', bank', h'⟩ ⟨pcByte, hi, mem, bank, hp⟩ := by
  have h' : PackHaltsByte P pcByte' hi' mem' bank' := by
    obtain ⟨pc, n, hpc, s, hn, hsr⟩ := hp
    obtain ⟨pc', m, s', hm, hpc', _, hsr', _, _⟩ := hspec pc n s hpc hn hsr
    exact ⟨pc', m, hpc', s', hm, hsr'⟩
  refine ⟨h', fun pcB n sB hpcB hn hsr => ?_⟩
  obtain ⟨pc', m, s', hm, hpc', hlt, hsr', _, _⟩ := hspec pcB n sB hpcB hn hsr
  exact ⟨pc', m, s', hpc', hlt, hm, hsr'⟩

private theorem runSafeSlow_done_eq {P : Prog} {s : VM.State} (hs : VM.SafeHalts P s)
    {rs : List UInt64} {mem : ByteArray}
    (hstep : VM.stepSafe P s hs.safeStep = .done rs mem) :
    VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hs = (rs, mem) := by
  cases s with
  | mk pc hi mem0 stk rc =>
    conv => lhs; rw [VM.runSafeSlow]
    dsimp only
    split
    · next rs1 mem1 heq =>
      have h : VM.StepOut.done rs1 mem1 = .done rs mem := heq.symm.trans hstep
      cases h; rfl
    · next pc1 hi1 mem1 stk1 rc1 heq =>
      have h : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .done rs mem := heq.symm.trans hstep
      cases h

public theorem packedStepRel_to_packStepSpec {P : Prog} {c : BankCfg} {out : BankOut}
    (hrel : PackedStepRel P c out) :
    ∀ (n : Nat) (s : VM.State) (hn : VM.SafeHaltsIn P n s),
      PackStateRel P s c →
      match bankOutToByte out with
      | .done rs mem' =>
        (rs, mem') = VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩ ∧
        mem'.size = c.mem.size
      | .next pcByte' hi' mem' bank' =>
        ∃ (pc' : USize) (m : Nat) (s' : VM.State) (hm : VM.SafeHaltsIn P m s'),
          pcByte' = pc' * 8 ∧ m < n ∧
          PackStateRel P s' ⟨pc', hi', mem', bank'⟩ ∧
          mem'.size = c.mem.size ∧
          VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount ⟨m, hm⟩ =
            VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩ := by
  induction hrel with
  | @one c0 hc0 out0 hstep =>
    intro n s hn hsr
    have hs := VM.SafeHalts.safeStep ⟨n, hn⟩
    obtain ⟨hc1, hmatch⟩ := stepBank_preserves_packStateRel hs hsr
    have hstep' : stepBank P c0 hc1 = out0 := hstep
    have hmsz := stepBank_mem_size P c0 hc0
    rw [hstep] at hmsz
    rw [hstep'] at hmatch
    cases out0 with
    | done rsB memB =>
      cases hA : VM.stepSafe P s hs with
      | next _ => rw [hA] at hmatch; exact False.elim hmatch
      | done rsA memA =>
        rw [hA] at hmatch
        dsimp only [bankOutToByte]
        rw [runSafeSlow_done_eq ⟨n, hn⟩ hA, hmatch.1, hmatch.2]
        rw [hmatch.2] at hmsz
        exact ⟨rfl, hmsz⟩
    | next pc' hi' mem' bank' =>
      cases hA : VM.stepSafe P s hs with
      | done _ _ => rw [hA] at hmatch; exact False.elim hmatch
      | next s' =>
        rw [hA] at hmatch
        obtain ⟨m, rfl, hm⟩ := safeHaltsIn_step_pred hn hs hA
        dsimp only [bankOutToByte]
        exact ⟨pc', m, s', hm, pack_pc_shl3_u pc', Nat.lt_succ_self m, hmatch, hmsz,
          runSafeSlow_next_eq ⟨m + 1, hn⟩ ⟨m, hm⟩ hA⟩
  | @trans c0 c1 hc0 h1 out0 _ ih =>
    intro n s hn hsr
    have hs := VM.SafeHalts.safeStep ⟨n, hn⟩
    obtain ⟨hc1, hmatch⟩ := stepBank_preserves_packStateRel hs hsr
    have h1' : stepBank P c0 hc1 = .next c1.pc c1.hi c1.mem c1.bank := h1
    have hmsz1 : c1.mem.size = c0.mem.size := by
      have hm := stepBank_mem_size P c0 hc0
      rw [h1] at hm; exact hm
    rw [h1'] at hmatch
    cases hA : VM.stepSafe P s hs with
    | done _ _ => rw [hA] at hmatch; exact False.elim hmatch
    | next s1 =>
      rw [hA] at hmatch
      obtain ⟨m1, rfl, hm1⟩ := safeHaltsIn_step_pred hn hs hA
      have hrun1 := runSafeSlow_next_eq ⟨m1 + 1, hn⟩ ⟨m1, hm1⟩ hA
      have hrest := ih m1 s1 hm1 hmatch
      cases out0 with
      | done rsB memB =>
        dsimp only [bankOutToByte] at hrest ⊢
        exact ⟨hrest.1.trans hrun1, hrest.2.trans hmsz1⟩
      | next pc' hi' mem' bank' =>
        dsimp only [bankOutToByte] at hrest ⊢
        obtain ⟨pc2, m2, s2, hm2, hpc2, hlt2, hsr2, hmsz2, hrun2⟩ := hrest
        exact ⟨pc2, m2, s2, hm2, hpc2, Nat.lt_trans hlt2 (Nat.lt_succ_self m1),
          hsr2, hmsz2.trans hmsz1, hrun2.trans hrun1⟩

/-- Bridge any byte-scaled `PackedStepRel` (1-step, 2-step, 3-step, or `n`-step) to
`PackStepSpec`. -/
public theorem PackStepSpec.of_packedStepRel {P : Prog} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} {outByte : BankOut}
    (hrel : ∀ (pc : USize), pcByte = pc * 8 → BankSafe P ⟨pc, hi, mem, bank⟩ →
      ∃ outUnscaled, outByte = bankOutToByte outUnscaled ∧
        PackedStepRel P ⟨pc, hi, mem, bank⟩ outUnscaled) :
    PackStepSpec P pcByte hi mem bank outByte := by
  intro pc n s hpc hn hsr
  have hc := (packHaltsAt_bankHalts ⟨s, hn, hsr⟩).bankSafe
  obtain ⟨outU, hsc, hp⟩ := hrel pc hpc hc
  rw [hsc]
  exact packedStepRel_to_packStepSpec hp n s hn hsr

/-- Proof-only invariant hiding `P` and `pp` behind `∃` so `stepPacked`, `stepPackSecondary`,
`CallBank.execCallK`, `CallBank.execRetK`, and `runPackedLoop` take strictly `6` runtime C
arguments `(env, w, pcByte, hi, mem, bank)` with zero captured closure variables. -/
@[expose] public def PackLoopInv (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank) : Prop :=
  ∃ (P : Prog) (pp : PackedProg), checkPacked P pp = true ∧
    env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ ∧
    w = pp.words ∧ PackHaltsByte P pcByte hi mem bank

/-- Well-founded termination carrier for `runPackedLoop` hiding `P` and `pp` in `Prop`. -/
public structure PackLoopCfg where
  env : PackEnv
  w : ByteArray
  pcByte : USize
  hi : ByteArray
  mem : ByteArray
  bank : CallBank
  inv : PackLoopInv env w pcByte hi mem bank

/-- Well-founded descent relation on `PackLoopCfg`: for any `(P, pp)` witnessing `b.inv`, every
`n`-step `VM.SafeHaltsIn P n` witness of `b` admits some strictly smaller `m < n`-step witness
of `a` under the same `(P, pp)`. -/
@[expose] public def PackLoopLt (a b : PackLoopCfg) : Prop :=
  ∀ (P : Prog) (pp : PackedProg), checkPacked P pp = true →
    b.env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ →
    b.w = pp.words →
    ∀ (pcB : USize) (n : Nat) (sB : VM.State),
      b.pcByte = pcB * 8 → VM.SafeHaltsIn P n sB →
      PackStateRel P sB ⟨pcB, b.hi, b.mem, b.bank⟩ →
      a.env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ ∧
      a.w = pp.words ∧
      ∃ (pcA : USize) (m : Nat) (sA : VM.State),
        a.pcByte = pcA * 8 ∧ m < n ∧
        VM.SafeHaltsIn P m sA ∧
        PackStateRel P sA ⟨pcA, a.hi, a.mem, a.bank⟩

private theorem packLoopLt_acc (P : Prog) (pp : PackedProg) (hchk : checkPacked P pp = true) :
    ∀ (n : Nat) (x : PackLoopCfg) (pc : USize) (s : VM.State),
      x.env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ →
      x.w = pp.words → x.pcByte = pc * 8 →
      VM.SafeHaltsIn P n s → PackStateRel P s ⟨pc, x.hi, x.mem, x.bank⟩ →
      Acc PackLoopLt x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x pc s henv hw hpc hn hsr
    refine Acc.intro x fun y hy => ?_
    obtain ⟨henvY, hwY, pcY, m, sY, hpcY, hlt, hm, hsrY⟩ :=
      hy P pp hchk henv hw pc n s hpc hn hsr
    exact ih m hlt y pcY sY henvY hwY hpcY hm hsrY

public theorem packLoopLt_wf : WellFounded PackLoopLt :=
  ⟨fun x => by
    obtain ⟨P, pp, hchk, henv, hw, pc, n, hpc, s, hn, hsr⟩ := x.inv
    exact packLoopLt_acc P pp hchk n x pc s henv hw hpc hn hsr⟩

public instance instPackLoopCfgWF : WellFoundedRelation PackLoopCfg :=
  ⟨PackLoopLt, packLoopLt_wf⟩

public theorem instrSafe_congr_fns {P1 P2 : Prog} (hfns : P1.fns = P2.fns)
    {s : VM.State} {ins : Instr} (h : VM.InstrSafe P1 s ins) : VM.InstrSafe P2 s ins := by
  cases ins <;> first | exact h | (dsimp only [VM.InstrSafe] at h ⊢; rw [← hfns]; exact h)

public theorem stepSafeAux_congr_prog {P1 P2 : Prog} {pc : USize} {hi mem : ByteArray}
    {ins : Instr} (hcr : isCallOrRet ins = false)
    (h1 : VM.InstrSafe P1 ⟨pc, hi, mem, [], 0⟩ ins)
    (h2 : VM.InstrSafe P2 ⟨pc, hi, mem, [], 0⟩ ins)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) :
    VM.stepSafeAux P1 P1.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun h => Bool.noConfusion h) ins h1 =
    VM.stepSafeAux P2 P2.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun h => Bool.noConfusion h) ins h2 := by
  cases ins <;> first | rfl | (simp [isCallOrRet] at hcr) | (exact False.elim h1)

public theorem stepBankAux_congr_prog {P1 P2 : Prog} {fns : Array FnInfo}
    (h1 : fns = P1.fns) (h2 : fns = P2.fns)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (ins : Instr)
    (hs1 : VM.InstrSafe P1 ⟨pc, hi, mem, bank.toStack, bank.retCount⟩ ins)
    (hs2 : VM.InstrSafe P2 ⟨pc, hi, mem, bank.toStack, bank.retCount⟩ ins) :
    stepBankAux P1 fns h1 pc hi mem bank hmem hhi hbank ins hs1 =
    stepBankAux P2 fns h2 pc hi mem bank hmem hhi hbank ins hs2 := by
  unfold stepBankAux
  split
  · next hcr =>
    dsimp only
    apply congrArg (BankOut.ofLoopOut bank)
    cases ins <;> first | rfl | (simp [isCallOrRet] at hcr) | (exact False.elim hs1)
  · cases ins <;> first | rfl | (simp [isCallOrRet] at *)

public theorem packLoopInv_props {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank) :
    mem.size < USize.size ∧ hi.size < USize.size ∧ CallBankOk bank ∧
    w.size < packWordsLimit ∧ pcByte.toNat + 8 ≤ w.size := by
  obtain ⟨P, pp, hchk, _, hw, hp⟩ := inv
  have hm := (checkPacked_sound hchk).1
  have hs := packHaltsByte_bankSafe hm hp
  have hpcB := packHaltsByte_pcByte hm hp
  have hpc : (pcByte >>> 3).toNat < P.code.size := hs.hpc
  exact ⟨hs.hmem, hs.hhi, hs.hbank, hw ▸ checkMeta_words_lt hm, by
    rw [hpcB, hw, pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]; omega⟩

public theorem packLoopInv_decBase {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank)
    {hf : pcByte.toNat + 8 ≤ w.size} {hz : w.size < packWordsLimit}
    {op : UInt8} (hOp : pb0 w hf = op) (hns : superDescOfOp? op = none) :
    ∃ ins, decodeWord w env.consts env.cold pcByte hf hz = some ins ∧
      VM.InstrSafe ⟨#[], env.fns, #[]⟩
        ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩ ins := by
  obtain ⟨P, pp, hchk, henv, hw, hp⟩ := inv
  have hm := (checkPacked_sound hchk).1
  have hs := packHaltsByte_bankSafe hm hp
  have hpcB := packHaltsByte_pcByte hm hp
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hdec : decodeWord w env.consts env.cold pcByte hf hz =
      some (P.code.uget (pcByte >>> 3) hs.hpc) := by
    subst henv; exact decodeBase_of_op_byte hchk hw hs.hpc hpcB hf hOp hns
  exact ⟨P.code.uget (pcByte >>> 3) hs.hpc, hdec, instrSafe_congr_fns hfns.symm hs.hins⟩

public theorem packLoopInv_step_next {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} {pcByte' : USize} {hi' mem' : ByteArray}
    {bank' : CallBank} (inv : PackLoopInv env w pcByte hi mem bank)
    (hspec : ∀ (P : Prog) (pp : PackedProg), checkPacked P pp = true →
      env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ → w = pp.words →
      PackHaltsByte P pcByte hi mem bank →
      PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem' bank')) :
    ∃ inv' : PackLoopInv env w pcByte' hi' mem' bank',
      PackLoopLt ⟨env, w, pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ := by
  have inv' : PackLoopInv env w pcByte' hi' mem' bank' := by
    obtain ⟨P, pp, hchk, henv, hw, hp⟩ := inv
    exact ⟨P, pp, hchk, henv, hw, (PackStepSpec.of_next hp (hspec P pp hchk henv hw hp)).1⟩
  refine ⟨inv', fun P pp hchk henv hw pcB n sB hpcB hn hsr => ?_⟩
  have hp : PackHaltsByte P pcByte hi mem bank := ⟨pcB, n, hpcB, sB, hn, hsr⟩
  obtain ⟨pc', m, s', hm, hpc', hlt, hsr', _, _⟩ := hspec P pp hchk henv hw hp pcB n sB hpcB hn hsr
  exact ⟨henv, hw, pc', m, s', hpc', hlt, hm, hsr'⟩

/-- Unified step specification over `PackOut`: identical to `PackStepSpec` on `.done`/`.next`,
and records the opcode witness (`70` / `68`) on `.doCall`/`.doRet`. -/
@[expose] public def PackStepOutSpec (P : Prog) (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (bank : CallBank) : PackOut → Prop
  | .done rs mem' => PackStepSpec P pcByte hi mem bank (.done rs mem')
  | .next pcByte' hi' mem' bank' => PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem' bank')
  | .doCall => ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 70
  | .doRet => ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 68
  | .doKernel => ∃ hf : pcByte.toNat + 8 ≤ w.size,
      pb0 w hf = limbOpcode ∨ pb0 w hf = natDivOpcode ∨ pb0 w hf = stdKernelOpcode ∨
        pb0 w hf = 255

public theorem PackStepOutSpec.of_bankOut {P : Prog} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} {out : BankOut}
    (h : PackStepSpec P pcByte hi mem bank out) :
    PackStepOutSpec P w pcByte hi mem bank (PackOut.ofBankOut out) := by
  cases out <;> exact h

public theorem execCall_congr_fns {P : Prog} {fns : Array FnInfo} (hfns : fns = P.fns)
    (pc : USize) (hi : ByteArray) (bank : CallBank) (fnIdx : UInt32) (ab rb : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (h1 : fnIdx.toNat < fns.size) (h2 : Frame.SliceOk hi ab (fns[fnIdx.toNat]'h1).arity)
    (h3 : (fns[fnIdx.toNat]'h1).arity.toNat ≤ (fns[fnIdx.toNat]'h1).numSlots.toNat)
    (h1' : fnIdx.toNat < P.fns.size) (h2' : Frame.SliceOk hi ab (P.fns[fnIdx.toNat]'h1').arity)
    (h3' : (P.fns[fnIdx.toNat]'h1').arity.toNat ≤ (P.fns[fnIdx.toNat]'h1').numSlots.toNat) :
    CallBank.execCall fns pc hi bank fnIdx ab rb hhi hbank h1 h2 h3 =
      CallBank.execCall P.fns pc hi bank fnIdx ab rb hhi hbank h1' h2' h3' := by
  revert h1 h2 h3; rw [hfns]; intros; rfl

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
  have hcall : VM.InstrSafe ⟨#[], env.fns, #[]⟩ ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (.call (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)) :=
    let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    cast_hins (dec_op70 hOp hdec) hins
  CallBank.execCallCPS env.fns (pcByte >>> 3) hi bank (pimm w pcByte hf hz)
    (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
    hhi hbank hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2
    fun pc' hi' bank' hEq =>
      have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
        have hm := (checkPacked_sound hchk).1
        have hpcB := packHaltsByte_pcByte hm hpB
        have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
        refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
        have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
        subst hpcSame
        refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
        have hdec : decodeWord w env.consts env.cold pcByte hf hz =
            some (P.code.uget (pcByte >>> 3) hc.hpc) := by
          subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcB hf hOp rfl
        have h := dec_op70 hOp hdec
        have hcall' := cast_hins h hc.hins
        rw [stepBank_of_instr_eq hc h hcall']
        dsimp only [bankOutToByte, stepBankAux, isCallOrRet]
        simp only [Bool.true_eq_false, ↓reduceDIte]
        have hce := execCall_congr_fns hfns
          (pcByte >>> 3) hi bank (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
          hc.hhi hc.hbank hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2
          hcall'.1 (hcall'.2 hcall'.1).1 (hcall'.2 hcall'.1).2
        rw [hce.symm.trans hEq]
      k env w (pc' <<< 3) hi' mem bank' hn'.1 hn'.2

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
  have hret : VM.InstrSafe ⟨#[], env.fns, #[]⟩ ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (.ret (ps1 w pcByte hf hz)) :=
    let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    cast_hins (dec_op68 hOp hdec) hins
  CallBank.execRetCPS hi mem bank (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2
    (fun rs mem' _ => (rs, mem'))
    (fun pc' hi' mem' bank' hEq =>
      have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
        have hm := (checkPacked_sound hchk).1
        have hpcB := packHaltsByte_pcByte hm hpB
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
        rw [hEq]; rfl
      k env w (pc' <<< 3) hi' mem' bank' hn'.1 hn'.2)

/-- `PackLoopInv`-based cold fallback (`0` `P`/`pp` params, eq to `stepPackCold`). -/
@[expose, noinline] public def stepPackColdInv (env : PackEnv) (pc : USize)
    (hi mem : ByteArray) (bank : CallBank)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (idx : UInt32) (hidx : idx.toNat < env.cold.size)
    (hsafe : VM.InstrSafe ⟨#[], env.fns, #[]⟩ ⟨pc, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[idx.toNat]'hidx)) : BankOut :=
  have hidx' : idx.toUSize.toNat < env.cold.size := pack_u32_toUSize_lt hidx
  have hsafe' : VM.InstrSafe ⟨#[], env.fns, #[]⟩ ⟨pc, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold.uget idx.toUSize hidx') := by
    simpa [Array.uget, UInt32.toNat_toUSize] using hsafe
  bankOutToByte (stepBankAux ⟨#[], env.fns, #[]⟩ env.fns rfl pc hi mem bank hmem hhi hbank
    (env.cold.uget idx.toUSize hidx') hsafe')

public theorem stepPackCold_eq_bankOutToByte {P : Prog} {env : PackEnv} (hfns : env.fns = P.fns)
    {c : BankCfg} (hc : BankSafe P c)
    {idx : UInt32} (hidx : idx.toNat < env.cold.size)
    (heq : env.cold[idx.toNat]'hidx = P.code.uget c.pc hc.hpc)
    (hsafe : VM.InstrSafe P c.toState (env.cold[idx.toNat]'hidx)) :
    stepPackCold P env hfns c.pc c.hi c.mem c.bank hc.hmem hc.hhi hc.hbank idx hidx hsafe =
      bankOutToByte (stepBank P c hc) := by
  unfold stepPackCold
  have h1 : P.code.uget c.pc hc.hpc = env.cold.uget idx.toUSize (pack_u32_toUSize_lt hidx) := by
    simpa [Array.uget, UInt32.toNat_toUSize] using heq.symm
  rw [stepBank_of_instr_eq hc h1 (by simpa [Array.uget, UInt32.toNat_toUSize] using hsafe)]
  rcases env with ⟨fns, consts, cold, limbs⟩
  dsimp only at hfns hsafe ⊢
  subst hfns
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
      exact hbank.2.2.2.2.2 sf (hov ▸ List.Mem.head ovRest)
    | nil =>
      rw [hov, List.nil_append] at hts
      cases hd : bank.depth.toNat with
      | zero => rw [hd] at hts; cases hts
      | succ d =>
        rw [hd] at hts
        simp only [flatStack, List.cons.injEq] at hts
        rcases hts with ⟨rfl, _⟩
        dsimp only
        have hdlt : d < bank.frames.size := by have := hbank.2.1; omega
        simp only [Array.getD, hdlt, ↓reduceDIte]
        exact hbank.2.2.2.2.1 d hdlt

/-! ## Out-of-Line Macro-Kernel Dispatchers (`128 = LimbKernel`, `129 = NatDivKernel`) -/

/-- Out-of-line `LimbKernel` macro-op dispatcher (`opcode 128`, `6` runtime C args:
`env, w, pcByte, hi, mem, bank`). Runs `execLimbKernelHi` directly when `bank.dirtyOk = true`
and jumps straight to `fn.entry + desc.exitOff`; falls back to `stepPackCold` on guard failure
or `!bank.dirtyOk`. -/
@[expose, noinline] public def stepPackLimb (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : @& ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size)
    (hOp : pb0 w hf = limbOpcode) : BankOut :=
  have hm := (checkPacked_sound hchk).1
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hpcB := packHaltsByte_pcByte hm hp
  have hs := packHaltsByte_bankSafe hm hp
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  if hdir : bank.dirtyOk = true && System.Platform.numBits == 64 then
    have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
    have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = limbOpcode := by
      subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
    have hlim := checkPacked_limb_sound hchk hs.hpc hOp'
    let lIdxU := (pb1 w pcByte hf hz).toUSize
    let fIdxU := (pfn23 w pcByte hf hz).toUSize
    have hl : lIdxU.toNat < env.limbs.size := by
      have h1 : (pb1 w pcByte hf hz).toNat < env.limbs.size := by
        subst henv; subst hw
        rw [pb1_off_eq hpcB hf hf' hz]
        exact hlim.2.2.2.1
      simpa [lIdxU, UInt8.toNat_toUSize] using h1
    have hfn : fIdxU.toNat < env.fns.size := by
      have h2 : (pfn23 w pcByte hf hz).toNat < P.fns.size := by
        subst hw
        rw [pfn23_off_eq hpcB hf hf' hz]
        exact hlim.2.2.2.2.1
      rw [hfns]; simpa [fIdxU, UInt16.toNat_toUSize] using h2
    let desc := env.limbs.uget lIdxU hl
    let fn := env.fns.uget fIdxU hfn
    match hrun : execLimbKernelHiLin desc hi mem hs.hhi with
    | .ok _ hi' mem' =>
      .next ((UInt32.ofNat (fn.entry.toNat + desc.exitOff)).toUSize <<< 3) hi' mem' bank
    | .fallback hi' mem' =>
      have hEq := execLimbKernelHiLin_fallback_eq hrun
      have hdec : decodeWord w env.consts env.cold pcByte hf hz =
          some (P.code.uget (pcByte >>> 3) hs.hpc) := by
        subst henv; exact decodeBase_of_op_byte hchk hw hs.hpc hpcB hf hOp rfl
      have hidx := decodeWord_limb_bound hOp hdec
      have hsafe : VM.InstrSafe P ⟨pcByte >>> 3, hi', mem', bank.toStack, bank.retCount⟩
          (env.cold[(pimm w pcByte hf hz).toNat]'hidx) := by
        rw [hEq.1, hEq.2]
        exact cast_hins (decodeWord_limb_ins hOp hdec).symm hs.hins
      stepPackCold P env hfns (pcByte >>> 3) hi' mem' bank
        (hEq.2 ▸ hs.hmem) (hEq.1 ▸ hs.hhi) hs.hbank (pimm w pcByte hf hz) hidx hsafe
  else
    have hdec : decodeWord w env.consts env.cold pcByte hf hz =
        some (P.code.uget (pcByte >>> 3) hs.hpc) := by
      subst henv; exact decodeBase_of_op_byte hchk hw hs.hpc hpcB hf hOp rfl
    have hidx := decodeWord_limb_bound hOp hdec
    have hsafe := cast_hins (decodeWord_limb_ins hOp hdec).symm hs.hins
    stepPackCold P env hfns (pcByte >>> 3) hi mem bank hs.hmem hs.hhi hs.hbank
      (pimm w pcByte hf hz) hidx hsafe

/-- Out-of-line `NatDivKernel` macro-op dispatcher (`opcode 129`, `6` runtime C args:
`env, w, pcByte, hi, mem, bank`). Runs `natDivModBankStep` on validated canonical `bn_divmod`
entries and returns directly to the caller; falls back to `stepPackCold` on guard failure. -/
@[expose, noinline] public def stepPackNatDiv (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : @& ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size)
    (hOp : pb0 w hf = natDivOpcode) : BankOut :=
  have hm := (checkPacked_sound hchk).1
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hpcB := packHaltsByte_pcByte hm hp
  have hs := packHaltsByte_bankSafe hm hp
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  if hrc : bank.retCount = 0 then
    match natDivModBankStep hi mem bank hs.hhi hs.hmem hs.hbank
        (callBankOk_head_ret0 hs.hbank hrc) with
    | some out => bankOutToByte out
    | none =>
      have hdec : decodeWord w env.consts env.cold pcByte hf hz =
          some (P.code.uget (pcByte >>> 3) hs.hpc) := by
        subst henv; exact decodeBase_of_op_byte hchk hw hs.hpc hpcB hf hOp rfl
      have hidx := decodeWord_natDiv_bound hOp hdec
      have hsafe := cast_hins (decodeWord_natDiv_ins hOp hdec).symm hs.hins
      stepPackCold P env hfns (pcByte >>> 3) hi mem bank hs.hmem hs.hhi hs.hbank
        (pimm w pcByte hf hz) hidx hsafe
  else
    have hdec : decodeWord w env.consts env.cold pcByte hf hz =
        some (P.code.uget (pcByte >>> 3) hs.hpc) := by
      subst henv; exact decodeBase_of_op_byte hchk hw hs.hpc hpcB hf hOp rfl
    have hidx := decodeWord_natDiv_bound hOp hdec
    have hsafe := cast_hins (decodeWord_natDiv_ins hOp hdec).symm hs.hins
    stepPackCold P env hfns (pcByte >>> 3) hi mem bank hs.hmem hs.hhi hs.hbank
      (pimm w pcByte hf hz) hidx hsafe

/-- Out-of-line unified stdlib kernel macro-op dispatcher (`opcode 130`, `6` runtime C args:
`env, w, pcByte, hi, mem, bank`). Dispatches `MemKernel`, `LimbAddKernel`, `ScanKernel`,
`Leb128Kernel`, and `MemBitKernel` directly via `env.stdKernels[kIdx]`, preserving bit-exact
`VM.runSafeSlow` equality (falling back to `stepPackCold` on guard failure, `!bank.dirtyOk`, or
separation-logical `.natGcd`). -/
@[expose, noinline] public def stepPackLimbStd (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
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
  let coldFallback (hi' mem' : ByteArray) (hhiEq : hi' = hi) (hmemEq : mem' = mem) : BankOut :=
    have hdec : decodeWord w env.consts env.cold pcByte hf hz =
        some (P.code.uget (pcByte >>> 3) hs.hpc) := by
      subst henv; exact decodeBase_of_op_byte hchk hw hs.hpc hpcB hf hOp rfl
    have hidx := decodeWord_stdKernel_bound hOp hdec
    have hsafe : VM.InstrSafe P ⟨pcByte >>> 3, hi', mem', bank.toStack, bank.retCount⟩
        (env.cold[(pimm w pcByte hf hz).toNat]'hidx) := by
      subst hhiEq; subst hmemEq
      exact cast_hins (decodeWord_stdKernel_ins hOp hdec).symm hs.hins
    stepPackCold P env hfns (pcByte >>> 3) hi' mem' bank (hmemEq ▸ hs.hmem) (hhiEq ▸ hs.hhi)
      hs.hbank (pimm w pcByte hf hz) hidx hsafe
  if hdir : bank.dirtyOk = true then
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
      simp only [ent, Array.uget, hki]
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
  else
    coldFallback hi mem rfl rfl

/-- Whole-function guarded `NatGcdKernel` macro-op step (`opcode 130`, `subop = 5`).
Executes `natGcdBankStep` on validated canonical `bn_nat_gcd` entries (proved separation-logically
sound in `Pack64NatGcdLemmas.stepPackNatGcd_refines`); falls back to `stepPackCold` on guard
failure. -/
@[expose, noinline] public def stepPackNatGcd (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : @& ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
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
  match natGcdBankStep hi mem bank hs.hhi hs.hmem hs.hbank hstk with
  | some out => bankOutToByte out
  | none =>
    have hdec : decodeWord w env.consts env.cold pcByte hf hz =
        some (P.code.uget (pcByte >>> 3) hs.hpc) := by
      subst henv; exact decodeBase_of_op_byte hchk hw hs.hpc hpcB hf hOp rfl
    have hidx := decodeWord_stdKernel_bound hOp hdec
    have hsafe := cast_hins (decodeWord_stdKernel_ins hOp hdec).symm hs.hins
    stepPackCold P env hfns (pcByte >>> 3) hi mem bank hs.hmem hs.hhi hs.hbank
      (pimm w pcByte hf hz) hidx hsafe

/-- Whole-function guarded `Pack64Float64` macro-op step (`opcode 130`, `subop = 8`).
Executes pure-integer bit-exact `float64BankStep` (`f64u_add` / `f64u_mul`) on validated canonical
entries (proved bit-exact in `Pack64Float64Lemmas.stepPackFloat64_refines`); falls back to
`stepPackCold` on guard failure. -/
@[expose, noinline] public def stepPackFloat64 (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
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
  match float64BankStep op hi mem bank hs.hhi hs.hbank hstk with
  | some out => bankOutToByte out
  | none =>
    have hdec : decodeWord w env.consts env.cold pcByte hf hz =
        some (P.code.uget (pcByte >>> 3) hs.hpc) := by
      subst henv; exact decodeBase_of_op_byte hchk hw hs.hpc hpcB hf hOp rfl
    have hidx := decodeWord_stdKernel_bound hOp hdec
    have hsafe := cast_hins (decodeWord_stdKernel_ins hOp hdec).symm hs.hins
    stepPackCold P env hfns (pcByte >>> 3) hi mem bank hs.hmem hs.hhi hs.hbank
      (pimm w pcByte hf hz) hidx hsafe

/-- `PackLoopInv`-based `LimbKernel` dispatcher (`0` `P`/`pp` params, strictly 6 runtime C args). -/
@[expose, noinline] public def stepPackLimbInv (env : PackEnv) (w : @& ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size) (hOp : pb0 w hf = limbOpcode) : BankOut :=
  have hp := packLoopInv_props inv
  have hmem : mem.size < USize.size := hp.1
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  if hdir : bank.dirtyOk = true && System.Platform.numBits == 64 then
    let lIdxU := (pb1 w pcByte hf hz).toUSize
    let fIdxU := (pfn23 w pcByte hf hz).toUSize
    have hl : lIdxU.toNat < env.limbs.size := by
      obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
      have hm := (checkPacked_sound hchk).1
      have hpcB := packHaltsByte_pcByte hm hpB
      have hs := packHaltsByte_bankSafe hm hpB
      have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
      have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = limbOpcode := by
        subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
      have hlim := checkPacked_limb_sound hchk hs.hpc hOp'
      have h1 : (pb1 w pcByte hf hz).toNat < env.limbs.size := by
        subst henv; subst hw
        rw [pb1_off_eq hpcB hf hf' hz]
        exact hlim.2.2.2.1
      simpa [lIdxU, UInt8.toNat_toUSize] using h1
    have hfn : fIdxU.toNat < env.fns.size := by
      obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
      have hm := (checkPacked_sound hchk).1
      have hpcB := packHaltsByte_pcByte hm hpB
      have hs := packHaltsByte_bankSafe hm hpB
      have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
      have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
      have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = limbOpcode := by
        subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
      have hlim := checkPacked_limb_sound hchk hs.hpc hOp'
      have h2 : (pfn23 w pcByte hf hz).toNat < P.fns.size := by
        subst hw
        rw [pfn23_off_eq hpcB hf hf' hz]
        exact hlim.2.2.2.2.1
      rw [hfns]; simpa [fIdxU, UInt16.toNat_toUSize] using h2
    let desc := env.limbs.uget lIdxU hl
    let fn := env.fns.uget fIdxU hfn
    match hrun : execLimbKernelHiLin desc hi mem hhi with
    | .ok _ hi' mem' =>
      .next ((UInt32.ofNat (fn.entry.toNat + desc.exitOff)).toUSize <<< 3) hi' mem' bank
    | .fallback hi' mem' =>
      have hEq := execLimbKernelHiLin_fallback_eq hrun
      have hidx : (pimm w pcByte hf hz).toNat < env.cold.size :=
        let ⟨_, hdec, _⟩ := packLoopInv_decBase inv hOp rfl
        decodeWord_limb_bound hOp hdec
      have hsafe : VM.InstrSafe ⟨#[], env.fns, #[]⟩
          ⟨pcByte >>> 3, hi', mem', bank.toStack, bank.retCount⟩
          (env.cold[(pimm w pcByte hf hz).toNat]'hidx) := by
        rw [hEq.1, hEq.2]
        obtain ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
        exact cast_hins (decodeWord_limb_ins hOp hdec).symm hins
      stepPackColdInv env (pcByte >>> 3) hi' mem' bank
        (hEq.2 ▸ hmem) (hEq.1 ▸ hhi) hbank (pimm w pcByte hf hz) hidx hsafe
  else
    have hidx : (pimm w pcByte hf hz).toNat < env.cold.size :=
      let ⟨_, hdec, _⟩ := packLoopInv_decBase inv hOp rfl
      decodeWord_limb_bound hOp hdec
    have hsafe : VM.InstrSafe ⟨#[], env.fns, #[]⟩
        ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
        (env.cold[(pimm w pcByte hf hz).toNat]'hidx) :=
      let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
      cast_hins (decodeWord_limb_ins hOp hdec).symm hins
    stepPackColdInv env (pcByte >>> 3) hi mem bank hmem hhi hbank (pimm w pcByte hf hz) hidx hsafe

/-- `PackLoopInv`-based `NatDivKernel` dispatcher (`0` `P`/`pp` params, 6 C args). -/
@[expose, noinline] public def stepPackNatDivInv (env : PackEnv) (w : @& ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size) (hOp : pb0 w hf = natDivOpcode) : BankOut :=
  have hp := packLoopInv_props inv
  have hmem : mem.size < USize.size := hp.1
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  if hrc : bank.retCount = 0 then
    match natDivModBankStep hi mem bank hhi hmem hbank (callBankOk_head_ret0 hbank hrc) with
    | some out => bankOutToByte out
    | none =>
      have hidx : (pimm w pcByte hf hz).toNat < env.cold.size :=
        let ⟨_, hdec, _⟩ := packLoopInv_decBase inv hOp rfl
        decodeWord_natDiv_bound hOp hdec
      have hsafe :=
        let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
        cast_hins (decodeWord_natDiv_ins hOp hdec).symm hins
      stepPackColdInv env (pcByte >>> 3) hi mem bank hmem hhi hbank (pimm w pcByte hf hz) hidx hsafe
  else
    have hidx : (pimm w pcByte hf hz).toNat < env.cold.size :=
      let ⟨_, hdec, _⟩ := packLoopInv_decBase inv hOp rfl
      decodeWord_natDiv_bound hOp hdec
    have hsafe :=
      let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
      cast_hins (decodeWord_natDiv_ins hOp hdec).symm hins
    stepPackColdInv env (pcByte >>> 3) hi mem bank hmem hhi hbank (pimm w pcByte hf hz) hidx hsafe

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
    have hsafe : VM.InstrSafe ⟨#[], env.fns, #[]⟩
        ⟨pcByte >>> 3, hi', mem', bank.toStack, bank.retCount⟩
        (env.cold[(pimm w pcByte hf hz).toNat]'hidx) := by
      subst hhiEq; subst hmemEq
      obtain ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
      exact cast_hins (decodeWord_stdKernel_ins hOp hdec).symm hins
    stepPackColdInv env (pcByte >>> 3) hi' mem' bank (hmemEq ▸ hmem) (hhiEq ▸ hhi) hbank
      (pimm w pcByte hf hz) hidx hsafe
  if hdir : bank.dirtyOk = true then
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
        simp only [ent, Array.uget, hki]
      rw [hfns, UInt32.toNat_toUSize, hentEq]
      exact hstd.2.2.1
    let fn := env.fns.uget ent.fnIdx.toUSize hfn
    match hrun : execStdKernelHi ent.desc hi mem hhi with
    | .ok exitOff hi' mem' =>
      .next ((UInt32.ofNat (fn.entry.toNat + exitOff)).toUSize <<< 3) hi' mem' bank
    | .fallback hi' mem' =>
      have hEq := execStdKernelHi_fallback_eq hrun
      coldFallback hi' mem' hEq.1 hEq.2
  else
    coldFallback hi mem rfl rfl

/-! ## STLF-Free Register-Forwarded Superinstruction Executors (`pcByte`) -/

public theorem instrSafe_decodeBaseWord_prog {P1 P2 : Prog} (k : BaseKind) (w : ByteArray)
    (off : USize) (hf : off.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) {s : VM.State}
    (h : VM.InstrSafe P1 s (decodeBaseWord k w off hf hz)) :
    VM.InstrSafe P2 s (decodeBaseWord k w off hf hz) := by
  cases k <;> exact h

/-- `PackLoopInv`-based pair superinstruction executor (`0` `P`/`pp` params). -/
@[expose, always_inline] public def stepSuperPairInv (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hf1 : pcByte.toNat + 8 ≤ w.size)
    (k1 k2 : BaseKind) (hft1 : k1.isFallthrough = true)
    (hd : ∃ desc, superDescOfOp? (@pb0 w pcByte hf1) = some desc ∧
      desc.shape = .pair k1 k2) : PackOut :=
  have hp := packLoopInv_props inv
  have hmem : mem.size < USize.size := hp.1
  have hhi : hi.size < USize.size := hp.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf2 : (pcByte + 8).toNat + 8 ≤ w.size := by
    obtain ⟨P, pp, hchk, _, hw, hpB⟩ := inv
    have hm := (checkPacked_sound hchk).1
    have hpcB := packHaltsByte_pcByte hm hpB
    have hs := packHaltsByte_bankSafe hm hpB
    have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
    have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
        desc.shape = .pair k1 k2 := by
      rw [pb0_off_eq hpcB.symm hf1' hf1]; exact hd
    have hinfo := superPair_info hchk hw hs.hpc hf1' hd'
    have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
      rw [pack_pcByte_add8_u, ← hpcB]
    exact ho2 ▸ hinfo.2.1
  have hins1 : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pcByte >>> 3, hi, mem, [], 0⟩
      (decodeBaseWord k1 w pcByte hf1 hz) := by
    obtain ⟨P, pp, hchk, _, hw, hpB⟩ := inv
    have hm := (checkPacked_sound hchk).1
    have hpcB := packHaltsByte_pcByte hm hpB
    have hs := packHaltsByte_bankSafe hm hpB
    have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
    have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
        desc.shape = .pair k1 k2 := by
      rw [pb0_off_eq hpcB.symm hf1' hf1]; exact hd
    have hinfo := superPair_info hchk hw hs.hpc hf1' hd'
    have hcode1 : P.code.uget (pcByte >>> 3) hs.hpc = decodeBaseWord k1 w pcByte hf1 hz :=
      hinfo.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)
    exact instrSafe_decodeBaseWord_prog k1 w pcByte hf1 hz
      (instrSafe_decodeBaseWord_irrel k1 w pcByte hf1 hz (pcByte >>> 3) (pcByte >>> 3)
        hi mem bank.toStack [] bank.retCount 0 (cast_hins hcode1 hs.hins))
  have hstep2 : ∀ (hi1 mem1 : ByteArray),
      VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pcByte >>> 3) hi mem ⟨[], [], 0, 0⟩ hmem hhi
        superNilPoolOk false (fun h => Bool.noConfusion h)
        (decodeBaseWord k1 w pcByte hf1 hz) hins1 =
        .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨(pcByte >>> 3) + 1, hi1, mem1, [], 0⟩
        (decodeBaseWord k2 w (pcByte + 8) hf2 hz) := fun hi1 mem1 haux1 => by
    obtain ⟨P, pp, hchk, _, hw, hpB⟩ := inv
    have hm := (checkPacked_sound hchk).1
    have hpcB := packHaltsByte_pcByte hm hpB
    have hbh := packHaltsByte_bankHalts hm hpB
    have hs := hbh.bankSafe
    have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
    have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
        desc.shape = .pair k1 k2 := by
      rw [pb0_off_eq hpcB.symm hf1' hf1]; exact hd
    have hinfo := superPair_info hchk hw hs.hpc hf1' hd'
    have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
      rw [pack_pcByte_add8_u, ← hpcB]
    have hcode1 : P.code.uget (pcByte >>> 3) hs.hpc = decodeBaseWord k1 w pcByte hf1 hz :=
      hinfo.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)
    have hins1P : VM.InstrSafe P ⟨pcByte >>> 3, hi, mem, [], 0⟩
        (decodeBaseWord k1 w pcByte hf1 hz) :=
      instrSafe_decodeBaseWord_prog k1 w pcByte hf1 hz hins1
    have haux1P : VM.stepSafeAux P P.fns rfl (pcByte >>> 3) hi mem ⟨[], [], 0, 0⟩ hs.hmem hs.hhi
        superNilPoolOk false (fun h => Bool.noConfusion h)
        (decodeBaseWord k1 w pcByte hf1 hz) hins1P =
        .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩ :=
      (stepSafeAux_congr_prog (isCallOrRet_decodeBaseWord k1 w pcByte hf1 hz)
        hins1P hins1 hs.hmem hs.hhi).trans haux1
    have hloop1 := stepBank_of_baseAux hs hcode1 haux1P
    have hp1 := hbh.next hloop1
    have hcode2 : P.code.uget ((pcByte >>> 3) + 1) hp1.bankSafe.hpc =
        decodeBaseWord k2 w (pcByte + 8) hf2 hz :=
      (baseWord_code_at_off hchk hw hp1.bankSafe.hpc hinfo.2.1 hinfo.2.2.1).trans
        (decodeBaseWord_off_eq ho2.symm hinfo.2.1 hf2 hz)
    exact instrSafe_decodeBaseWord_prog k2 w (pcByte + 8) hf2 hz
      (instrSafe_decodeBaseWord_irrel k2 w (pcByte + 8) hf2 hz
        ((pcByte >>> 3) + 1) ((pcByte >>> 3) + 1) hi1 mem1
        bank.toStack [] bank.retCount 0 (cast_hins hcode2 hp1.bankSafe.hins))
  execSuperPairCore ⟨#[], #[], #[]⟩ k1 k2 hft1 w pcByte (pcByte + 8) hf1 hf2 hz (pcByte >>> 3)
    hi mem hhi hmem hins1 hstep2
    fun taken tgtImm _ _ _ _ _ _ hi2 mem2 _ _ _ _ =>
      .next (if taken then tgtImm.toUSize else pcByte + 16) hi2 mem2 bank

/-- `PackLoopInv`-based triple superinstruction executor (`0` `P`/`pp` params). -/
@[expose, always_inline] public def stepSuperTripleInv (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hf1 : pcByte.toNat + 8 ≤ w.size)
    (k1 k2 k3 : BaseKind) (hft1 : k1.isFallthrough = true) (hft2 : k2.isFallthrough = true)
    (hd : ∃ desc, superDescOfOp? (@pb0 w pcByte hf1) = some desc ∧
      desc.shape = .triple k1 k2 k3) : PackOut :=
  have hp := packLoopInv_props inv
  have hmem : mem.size < USize.size := hp.1
  have hhi : hi.size < USize.size := hp.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf2 : (pcByte + 8).toNat + 8 ≤ w.size := by
    obtain ⟨P, pp, hchk, _, hw, hpB⟩ := inv
    have hm := (checkPacked_sound hchk).1
    have hpcB := packHaltsByte_pcByte hm hpB
    have hs := packHaltsByte_bankSafe hm hpB
    have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
    have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
        desc.shape = .triple k1 k2 k3 := by
      rw [pb0_off_eq hpcB.symm hf1' hf1]; exact hd
    have hinfo := superTriple_info hchk hw hs.hpc hf1' hd'
    have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
      rw [pack_pcByte_add8_u, ← hpcB]
    exact ho2 ▸ hinfo.2.1
  have hf3 : (pcByte + 16).toNat + 8 ≤ w.size := by
    obtain ⟨P, pp, hchk, _, hw, hpB⟩ := inv
    have hm := (checkPacked_sound hchk).1
    have hpcB := packHaltsByte_pcByte hm hpB
    have hs := packHaltsByte_bankSafe hm hpB
    have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
    have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
        desc.shape = .triple k1 k2 k3 := by
      rw [pb0_off_eq hpcB.symm hf1' hf1]; exact hd
    have hinfo := superTriple_info hchk hw hs.hpc hf1' hd'
    have ho3 : pcByte + (16 : USize) = ((pcByte >>> 3) + (2 : USize)) * 8 := by
      rw [pack_pcByte_add16_u, ← hpcB]
    exact ho3 ▸ hinfo.2.2.1
  have hins1 : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pcByte >>> 3, hi, mem, [], 0⟩
      (decodeBaseWord k1 w pcByte hf1 hz) := by
    obtain ⟨P, pp, hchk, _, hw, hpB⟩ := inv
    have hm := (checkPacked_sound hchk).1
    have hpcB := packHaltsByte_pcByte hm hpB
    have hs := packHaltsByte_bankSafe hm hpB
    have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
    have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
        desc.shape = .triple k1 k2 k3 := by
      rw [pb0_off_eq hpcB.symm hf1' hf1]; exact hd
    have hinfo := superTriple_info hchk hw hs.hpc hf1' hd'
    have hcode1 : P.code.uget (pcByte >>> 3) hs.hpc = decodeBaseWord k1 w pcByte hf1 hz :=
      hinfo.2.2.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)
    exact instrSafe_decodeBaseWord_prog k1 w pcByte hf1 hz
      (instrSafe_decodeBaseWord_irrel k1 w pcByte hf1 hz (pcByte >>> 3) (pcByte >>> 3)
        hi mem bank.toStack [] bank.retCount 0 (cast_hins hcode1 hs.hins))
  have hstep2 : ∀ (hi1 mem1 : ByteArray),
      VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pcByte >>> 3) hi mem ⟨[], [], 0, 0⟩ hmem hhi
        superNilPoolOk false (fun h => Bool.noConfusion h)
        (decodeBaseWord k1 w pcByte hf1 hz) hins1 =
        .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨(pcByte >>> 3) + 1, hi1, mem1, [], 0⟩
        (decodeBaseWord k2 w (pcByte + 8) hf2 hz) := fun hi1 mem1 haux1 => by
    obtain ⟨P, pp, hchk, _, hw, hpB⟩ := inv
    have hm := (checkPacked_sound hchk).1
    have hpcB := packHaltsByte_pcByte hm hpB
    have hbh := packHaltsByte_bankHalts hm hpB
    have hs := hbh.bankSafe
    have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
    have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
        desc.shape = .triple k1 k2 k3 := by
      rw [pb0_off_eq hpcB.symm hf1' hf1]; exact hd
    have hinfo := superTriple_info hchk hw hs.hpc hf1' hd'
    have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
      rw [pack_pcByte_add8_u, ← hpcB]
    have hcode1 : P.code.uget (pcByte >>> 3) hs.hpc = decodeBaseWord k1 w pcByte hf1 hz :=
      hinfo.2.2.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)
    have hins1P := instrSafe_decodeBaseWord_prog (P2 := P) k1 w pcByte hf1 hz hins1
    have haux1P := (stepSafeAux_congr_prog (isCallOrRet_decodeBaseWord k1 w pcByte hf1 hz)
      hins1P hins1 hs.hmem hs.hhi).trans haux1
    have hloop1 := stepBank_of_baseAux hs hcode1 haux1P
    have hp1 := hbh.next hloop1
    have hcode2 : P.code.uget ((pcByte >>> 3) + 1) hp1.bankSafe.hpc =
        decodeBaseWord k2 w (pcByte + 8) hf2 hz :=
      (baseWord_code_at_off hchk hw hp1.bankSafe.hpc hinfo.2.1 hinfo.2.2.2.1).trans
        (decodeBaseWord_off_eq ho2.symm hinfo.2.1 hf2 hz)
    exact instrSafe_decodeBaseWord_prog k2 w (pcByte + 8) hf2 hz
      (instrSafe_decodeBaseWord_irrel k2 w (pcByte + 8) hf2 hz
        ((pcByte >>> 3) + 1) ((pcByte >>> 3) + 1) hi1 mem1
        bank.toStack [] bank.retCount 0 (cast_hins hcode2 hp1.bankSafe.hins))
  have hstep3 : ∀ (hi1 mem1 : ByteArray) (hhi1 : hi1.size < USize.size)
      (hmem1 : mem1.size < USize.size)
      (haux1 : VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pcByte >>> 3) hi mem ⟨[], [], 0, 0⟩ hmem hhi
        superNilPoolOk false (fun h => Bool.noConfusion h)
        (decodeBaseWord k1 w pcByte hf1 hz) hins1 =
        .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
      (hi2 mem2 : ByteArray),
      VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩
        hmem1 hhi1 superNilPoolOk false (fun h => Bool.noConfusion h)
        (decodeBaseWord k2 w (pcByte + 8) hf2 hz)
        (hstep2 hi1 mem1 haux1) = .next ((pcByte >>> 3) + 2) hi2 mem2 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨(pcByte >>> 3) + 2, hi2, mem2, [], 0⟩
        (decodeBaseWord k3 w (pcByte + 16) hf3 hz) :=
    fun hi1 mem1 hhi1 hmem1 haux1 hi2 mem2 haux2 => by
      obtain ⟨P, pp, hchk, _, hw, hpB⟩ := inv
      have hm := (checkPacked_sound hchk).1
      have hpcB := packHaltsByte_pcByte hm hpB
      have hbh := packHaltsByte_bankHalts hm hpB
      have hs := hbh.bankSafe
      have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
      have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
          desc.shape = .triple k1 k2 k3 := by
        rw [pb0_off_eq hpcB.symm hf1' hf1]; exact hd
      have hinfo := superTriple_info hchk hw hs.hpc hf1' hd'
      have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
        rw [pack_pcByte_add8_u, ← hpcB]
      have ho3 : pcByte + (16 : USize) = ((pcByte >>> 3) + (2 : USize)) * 8 := by
        rw [pack_pcByte_add16_u, ← hpcB]
      have hcode1 : P.code.uget (pcByte >>> 3) hs.hpc = decodeBaseWord k1 w pcByte hf1 hz :=
        hinfo.2.2.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)
      have hins1P := instrSafe_decodeBaseWord_prog (P2 := P) k1 w pcByte hf1 hz hins1
      have haux1P := (stepSafeAux_congr_prog (isCallOrRet_decodeBaseWord k1 w pcByte hf1 hz)
        hins1P hins1 hs.hmem hs.hhi).trans haux1
      have hloop1 := stepBank_of_baseAux hs hcode1 haux1P
      have hp1 := hbh.next hloop1
      have hcode2 : P.code.uget ((pcByte >>> 3) + 1) hp1.bankSafe.hpc =
          decodeBaseWord k2 w (pcByte + 8) hf2 hz :=
        (baseWord_code_at_off hchk hw hp1.bankSafe.hpc hinfo.2.1 hinfo.2.2.2.1).trans
          (decodeBaseWord_off_eq ho2.symm hinfo.2.1 hf2 hz)
      have hins2P := instrSafe_decodeBaseWord_prog (P2 := P) k2 w (pcByte + 8) hf2 hz
        (hstep2 hi1 mem1 haux1)
      have haux2P := (stepSafeAux_congr_prog (isCallOrRet_decodeBaseWord k2 w (pcByte + 8) hf2 hz)
        hins2P (hstep2 hi1 mem1 haux1) hmem1 hhi1).trans haux2
      have hloop2 := stepBank_of_baseAux hp1.bankSafe hcode2 haux2P
      have hp2 := hp1.next hloop2
      have hcode3 : P.code.uget ((pcByte >>> 3) + 2) hp2.bankSafe.hpc =
          decodeBaseWord k3 w (pcByte + 16) hf3 hz :=
        (baseWord_code_at_off hchk hw hp2.bankSafe.hpc hinfo.2.2.1 hinfo.2.2.2.2.1).trans
          (decodeBaseWord_off_eq ho3.symm hinfo.2.2.1 hf3 hz)
      exact instrSafe_decodeBaseWord_prog k3 w (pcByte + 16) hf3 hz
        (instrSafe_decodeBaseWord_irrel k3 w (pcByte + 16) hf3 hz
          ((pcByte >>> 3) + 2) ((pcByte >>> 3) + 2) hi2 mem2
          bank.toStack [] bank.retCount 0 (cast_hins hcode3 hp2.bankSafe.hins))
  execSuperTripleCore ⟨#[], #[], #[]⟩ k1 k2 k3 hft1 hft2 w pcByte (pcByte + 8) (pcByte + 16)
    hf1 hf2 hf3 hz (pcByte >>> 3) hi mem hhi hmem hins1 hstep2 hstep3
    fun taken tgtImm _ _ _ _ _ _ _ _ _ _ hi3 mem3 _ _ _ _ _ =>
      .next (if taken then tgtImm.toUSize else pcByte + 24) hi3 mem3 bank

public theorem packLoopInv_op_safe {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank)
    {hf : pcByte.toNat + 8 ≤ w.size} {hz : w.size < packWordsLimit}
    {op : UInt8} (hOp : pb0 w hf = op) (hns : superDescOfOp? op = none)
    {ins : Instr}
    (hdec : ∀ ins0, decodeWord w env.consts env.cold pcByte hf hz = some ins0 → ins0 = ins) :
    VM.InstrSafe ⟨#[], env.fns, #[]⟩ ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩ ins := by
  obtain ⟨ins0, hd, hs⟩ := packLoopInv_decBase inv hOp hns
  exact hdec ins0 hd ▸ hs

public theorem packLoopInv_op_prop {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank)
    {hf : pcByte.toNat + 8 ≤ w.size} {hz : w.size < packWordsLimit}
    {op : UInt8} (hOp : pb0 w hf = op) (hns : superDescOfOp? op = none) {Q : Prop}
    (hf_q : ∀ ins0, decodeWord w env.consts env.cold pcByte hf hz = some ins0 → Q) : Q := by
  obtain ⟨ins0, hd, _⟩ := packLoopInv_decBase inv hOp hns
  exact hf_q ins0 hd

/-- Secondary hot-first dispatch (remaining 96 packed opcodes after the 42 primary arms). -/
@[expose, always_inline] public def stepPackSecondary (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size) : PackOut :=
  have hp := packLoopInv_props inv
  have hmem : mem.size < USize.size := hp.1
  have hhi : hi.size < USize.size := hp.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  let o : USize := pcByte
  match hOp : pb0 w hf with
  | 103 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op103 hOp)
    let i := ps1 w o hf hz
    let lim := ps2 w o hf hz
    let vi := Frame.get hi i h.1 hhi + 1
    let hi' := Frame.set hi i vi h.1 hhi
    have hsz' : hi'.size = hi.size := Frame.set_size hi i vi h.1 hhi
    have hlim : Frame.SlotOk hi' lim := by unfold Frame.SlotOk; rw [hsz']; exact h.2
    let vlim := Frame.get hi' lim hlim (hsz' ▸ hhi)
    if vi < vlim then .next (pimm w o hf hz).toUSize hi' mem bank
    else .next (pcByte + 8) hi' mem bank
  | 137 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op137 hOp)
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 3) +
      (pimm w o hf hz).toUInt64
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (ld8 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) h.1
  | 138 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op138 hOp)
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 3) +
      (pimm w o hf hz).toUInt64
    .next (pcByte + 8) hi (st8 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) bank
  | 139 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op139 hOp)
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) h.1
  | 140 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op140 hOp)
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
    .next (pcByte + 8) hi (st4 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) bank
  | 141 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op141 hOp)
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (ld1 mem addr.toUSize (h.2.2 hhi h.2.1)) h.1
  | 142 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op142 hOp)
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
    .next (pcByte + 8) hi (st1 mem addr.toUSize vv (h.2.2 hhi h.2.1)) bank
  | 18 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op18 hOp)
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) h.1
  | 86 =>
    have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op86_bound hOp)
    have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
      let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op86 hOp hd) hs
    let v := if packLdPool env.consts (pb3 w o hf hz) hcb ≤ pg2 w o hf hz hi hhi h.2 then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 32 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op32 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 ||| pg3 w o hf hz hi hhi h.2.2) h.1
  | 114 =>
    have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op114_bound hOp)
    have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
      let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op114 hOp hd) hs
    let c := packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 + c) h.1
  | 50 =>
    have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op50_bound hOp)
    have h : Frame.SlotOk hi (ps1 w o hf hz) :=
      let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op50 hOp hd) hs
    packBr w o hf hz pcByte hi mem bank
      ((pg1 w o hf hz hi hhi h &&& packLdPool env.consts (pb2 w o hf hz) hcb) != 0)
  | 20 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .addI64 .ld4 rfl
      ⟨⟨20, .pair .addI64 .ld4⟩, by rw [hOp]; rfl, rfl⟩
  | 23 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .cmpIult32 .jnz rfl
      ⟨⟨23, .pair .cmpIult32 .jnz⟩, by rw [hOp]; rfl, rfl⟩
  | 78 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op78 hOp)
    let v := if pg2 w o hf hz hi hhi h.2 < (pimm w o hf hz).toUInt64 then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 36 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .mov .jmp rfl
      ⟨⟨36, .pair .mov .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 34 =>
    have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op34_bound hOp)
    have h : Frame.SlotOk hi (ps1 w o hf hz) :=
      let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op34 hOp hd) hs
    packBr w o hf hz pcByte hi mem bank
      (pg1 w o hf hz hi hhi h != packLdPool env.consts (pb2 w o hf hz) hcb)
  | 30 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .addM64 .ld4 rfl
      ⟨⟨30, .pair .addM64 .ld4⟩, by rw [hOp]; rfl, rfl⟩
  | 21 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op21 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      ((pg2 w o hf hz hi hhi h.2 <<< (pb3 w o hf hz).toUInt64) &&& 0xffffffff) h.1
  | 77 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op77 hOp)
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1
    .next (pcByte + 8) hi (st1 mem addr.toUSize vv (h.2.2 hhi h.2.1)) bank
  | 63 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .ld4x .st4 rfl
      ⟨⟨63, .pair .ld4x .st4⟩, by rw [hOp]; rfl, rfl⟩
  | 62 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .ld4x .addI64 rfl
      ⟨⟨62, .pair .ld4x .addI64⟩, by rw [hOp]; rfl, rfl⟩
  | 60 =>
    stepSuperTripleInv env w pcByte hi mem bank inv hf .addM64 .ld8 .subb rfl rfl
      ⟨⟨60, .triple .addM64 .ld8 .subb⟩, by rw [hOp]; rfl, rfl⟩
  | 51 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op51 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      ((pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2) &&& 0xffffffff) h.1
  | 43 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .movI32 .movI32 rfl
      ⟨⟨43, .pair .movI32 .movI32⟩, by rw [hOp]; rfl, rfl⟩
  | 52 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .addI64 .ld8 rfl
      ⟨⟨52, .pair .addI64 .ld8⟩, by rw [hOp]; rfl, rfl⟩
  | 66 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op66 hOp)
    let addr := pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2.1 +
      (pimm w o hf hz).toUInt64
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (ld1 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1)) h.1
  | 94 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op94 hOp)
    let v := if pg2 w o hf hz hi hhi h.2 != (pimm w o hf hz).toUInt64 then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 75 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op75 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 ||| (pimm w o hf hz).toUInt64) h.1
  | 90 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op90 hOp)
    let v := if pg2 w o hf hz hi hhi h.2 == (pimm w o hf hz).toUInt64 then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 74 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op74 hOp)
    let v := if (pimm w o hf hz).toUInt64 ≤ pg2 w o hf hz hi hhi h.2 then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 31 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op31 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 ^^^ (pimm w o hf hz).toUInt64) h.1
  | 24 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .movI32 .st4 rfl
      ⟨⟨24, .pair .movI32 .st4⟩, by rw [hOp]; rfl, rfl⟩
  | 53 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .lshrI .juge rfl
      ⟨⟨53, .pair .lshrI .juge⟩, by rw [hOp]; rfl, rfl⟩
  | 56 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .cmpIuge32 .jnz rfl
      ⟨⟨56, .pair .cmpIuge32 .jnz⟩, by rw [hOp]; rfl, rfl⟩
  | 47 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op47 hOp)
    let v := (pg2 w o hf hz hi hhi h.2 * (pimm w o hf hz).toUInt64) &&& 0xffffffff
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 8 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .addI32 .jmp rfl
      ⟨⟨8, .pair .addI32 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 65 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op65 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 - pg3 w o hf hz hi hhi h.2.2) h.1
  | 40 =>
    stepSuperTripleInv env w pcByte hi mem bank inv hf .addM64 .movI32 .st1 rfl rfl
      ⟨⟨40, .triple .addM64 .movI32 .st1⟩, by rw [hOp]; rfl, rfl⟩
  | 67 =>
    have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op67_bound hOp)
    have h : Frame.SlotOk hi (ps1 w o hf hz) :=
      let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op67 hOp hd) hs
    packBr w o hf hz pcByte hi mem bank
      (pg1 w o hf hz hi hhi h == packLdPool env.consts (pb2 w o hf hz) hcb)
  | 112 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op112 hOp)
    let v := ld1 mem (pg1 w o hf hz hi hhi h.1 + pg2 w o hf hz hi hhi h.2.1).toUSize
      (h.2.2 hhi h.1 h.2.1)
    packBr w o hf hz pcByte hi mem bank (v - 1 < 0x7f)
  | 33 =>
    stepSuperTripleInv env w pcByte hi mem bank inv hf .addI32 .shlI64 .addM64 rfl rfl
      ⟨⟨33, .triple .addI32 .shlI64 .addM64⟩, by rw [hOp]; rfl, rfl⟩
  | 96 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op96 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& 0xff) h.1
  | 19 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .addI64 .jmp rfl
      ⟨⟨19, .pair .addI64 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 113 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op113 hOp)
    packBr w o hf hz pcByte hi mem bank ((pg1 w o hf hz hi hhi h &&& 0xff) - 1 < 0x7f)
  | 119 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op119 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) (0 - pg2 w o hf hz hi hhi h.2) h.1
  | 81 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op81 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 >>> (pg3 w o hf hz hi hhi h.2.2 &&& 63)) h.1
  | 64 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .addM64 .ld4x rfl
      ⟨⟨64, .pair .addM64 .ld4x⟩, by rw [hOp]; rfl, rfl⟩
  | 58 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op58 hOp)
    let v := (pg2 w o hf hz hi hhi h.2 - (pimm w o hf hz).toUInt64) &&& 0xffffffff
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 105 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op105 hOp)
    let v := if pg3 w o hf hz hi hhi h.2.2 < pg2 w o hf hz hi hhi h.2.1 then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 102 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op102 hOp)
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2.1 +
      (pimm w o hf hz).toUInt64
    .next (pcByte + 8) hi (st1 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1)) bank
  | 54 =>
    stepSuperTripleInv env w pcByte hi mem bank inv hf .addM64 .ld1 .jeqI8 rfl rfl
      ⟨⟨54, .triple .addM64 .ld1 .jeqI8⟩, by rw [hOp]; rfl, rfl⟩
  | 55 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .movI32 .jmp rfl
      ⟨⟨55, .pair .movI32 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 82 =>
    have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op82_bound hOp)
    have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
      let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op82 hOp hd) hs
    let c := packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& c) h.1
  | 59 =>
    stepSuperTripleInv env w pcByte hi mem bank inv hf .st8 .addI32 .jmp rfl rfl
      ⟨⟨59, .triple .st8 .addI32 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 72 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op72 hOp)
    packBr w o hf hz pcByte hi mem bank ((pg1 w o hf hz hi hhi h &&& (pb2 w o hf hz).toUInt64) == 0)
  | 80 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op80 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 * pg3 w o hf hz hi hhi h.2.2) h.1
  | 110 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op110 hOp)
    let v := if pg2 w o hf hz hi hhi h.2.1 < pg3 w o hf hz hi hhi h.2.2 then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 87 =>
    have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op87_bound hOp)
    have h : Frame.SlotOk hi (ps1 w o hf hz) :=
      let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op87 hOp hd) hs
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb) h
  | 71 =>
    stepSuperTripleInv env w pcByte hi mem bank inv hf .shlI32 .ld1x .jeqI8 rfl rfl
      ⟨⟨71, .triple .shlI32 .ld1x .jeqI8⟩, by rw [hOp]; rfl, rfl⟩
  | 98 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op98 hOp)
    packBr w o hf hz pcByte hi mem bank ((pg1 w o hf hz hi hhi h &&& 0x80) != 0)
  | 104 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op104 hOp)
    let v := if pg3 w o hf hz hi hhi h.2.2 ≤ pg2 w o hf hz hi hhi h.2.1 then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 83 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op83 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 <<< (pg3 w o hf hz hi hhi h.2.2 &&& 63)) h.1
  | 97 =>
    have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op97_bound hOp)
    have h : Frame.SlotOk hi (ps1 w o hf hz) :=
      let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op97 hOp hd) hs
    packBr w o hf hz pcByte hi mem bank
      ((pg1 w o hf hz hi hhi h &&& packLdPool env.consts (pb2 w o hf hz) hcb) == 0)
  | 69 =>
    stepSuperTripleInv env w pcByte hi mem bank inv hf .ld4 .addI64 .andI32 rfl rfl
      ⟨⟨69, .triple .ld4 .addI64 .andI32⟩, by rw [hOp]; rfl, rfl⟩
  | 92 =>
    have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op92_bound hOp)
    have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
      let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op92 hOp hd) hs
    let c := packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 ||| c) h.1
  | 100 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op100 hOp)
    let v := if pg2 w o hf hz hi hhi h.2.1 == pg3 w o hf hz hi hhi h.2.2 then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 126 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op126 hOp)
    let sh := pb3 w o hf hz
    let v :=
      if packSext64 sh (pimm w o hf hz).toUInt64 ≤ packSext64 sh (pg2 w o hf hz hi hhi h.2)
      then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 76 =>
    stepSuperTripleInv env w pcByte hi mem bank inv hf .ld4x .ld1x .jneI8 rfl rfl
      ⟨⟨76, .triple .ld4x .ld1x .jneI8⟩, by rw [hOp]; rfl, rfl⟩
  | 84 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op84 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      ((pg2 w o hf hz hi hhi h.2.1 - pg3 w o hf hz hi hhi h.2.2) &&& 0xffffffff) h.1
  | 14 =>
    stepSuperTripleInv env w pcByte hi mem bank inv hf .shlI64 .or .st8 rfl rfl
      ⟨⟨14, .triple .shlI64 .or .st8⟩, by rw [hOp]; rfl, rfl⟩
  | 118 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op118 hOp)
    let sh := (pb4 w o hf hz).toUInt64
    let amt := (pb3 w o hf hz).toUInt64
    let v := (((pg2 w o hf hz hi hhi h.2 <<< sh).toInt64) >>> (sh + amt).toInt64).toUInt64
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 123 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op123 hOp)
    let sh := pb3 w o hf hz
    let v :=
      if packSext64 sh (pg2 w o hf hz hi hhi h.2) < packSext64 sh (pimm w o hf hz).toUInt64
      then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 121 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op121 hOp)
    let v := pg2 w o hf hz hi hhi h.2.1 >>> (pg3 w o hf hz hi hhi h.2.2 &&& 31)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 93 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op93 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) (~~~pg2 w o hf hz hi hhi h.2) h.1
  | 117 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op117 hOp)
    let v := (packSext64 (pb3 w o hf hz) (pg2 w o hf hz hi hhi h.2)).toUInt64
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 95 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op95 hOp)
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
    .next (pcByte + 8) hi (st8 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) bank
  | 99 =>
    have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op99_bound hOp)
    have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
      let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op99 hOp hd) hs
    let v := if pg2 w o hf hz hi hhi h.2 < packLdPool env.consts (pb3 w o hf hz) hcb then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 88 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op88 hOp)
    let v := if packSext8Cmp (pg2 w o hf hz hi hhi h.2) (pimm w o hf hz).toUInt64 then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 106 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op106 hOp)
    let v := if pg2 w o hf hz hi hhi h.2.1 ≤ pg3 w o hf hz hi hhi h.2.2 then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 120 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op120 hOp)
    let v := (pg2 w o hf hz hi hhi h.2.1 <<< (pg3 w o hf hz hi hhi h.2.2 &&& 31)) &&& 0xffffffff
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 116 =>
    have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op116_bound hOp)
    have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
      let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op116 hOp hd) hs
    let c := packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 - c) h.1
  | 111 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op111 hOp)
    let v := if pg2 w o hf hz hi hhi h.2.1 != pg3 w o hf hz hi hhi h.2.2 then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 122 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op122 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      ((~~~pg2 w o hf hz hi hhi h.2) &&& 0xffffffff) h.1
  | 91 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op91 hOp)
    let v := ld1 mem (pg1 w o hf hz hi hhi h.1 + pg2 w o hf hz hi hhi h.2.1).toUSize
      (h.2.2 hhi h.1 h.2.1)
    packBr w o hf hz pcByte hi mem bank ((v &&& 0x80) == 0)
  | 49 =>
    stepSuperTripleInv env w pcByte hi mem bank inv hf .st8 .addI64 .jmp rfl rfl
      ⟨⟨49, .triple .st8 .addI64 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 107 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op107 hOp)
    let va := pg3 w o hf hz hi hhi h.2.2.1
    let vb := pg4 w o hf hz hi hhi h.2.2.2.1
    let cin : UInt64 := (decide (pg5 w o hf hz hi hhi h.2.2.2.2 != 0)).toUInt64
    let r1 : UInt64 := (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
    packSet2 pcByte hi mem bank hhi (ps1 w o hf hz) (ps2 w o hf hz) (va - vb - cin) r1 h.1 h.2.1
  | 15 =>
    stepSuperTripleInv env w pcByte hi mem bank inv hf .lshrI .addI64 .jmp rfl rfl
      ⟨⟨15, .triple .lshrI .addI64 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 79 =>
    stepSuperTripleInv env w pcByte hi mem bank inv hf .ld1x .cmpIsge8 .jnz rfl rfl
      ⟨⟨79, .triple .ld1x .cmpIsge8 .jnz⟩, by rw [hOp]; rfl, rfl⟩
  | 101 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op101 hOp)
    let v :=
      if (pg2 w o hf hz hi hhi h.2).toInt64 < (pimm w o hf hz).toUInt64.toInt64 then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 108 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op108 hOp)
    let v := if pg2 w o hf hz hi hhi h.2 ≤ (pimm w o hf hz).toUInt64 then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 109 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op109 hOp)
    let v := if (pimm w o hf hz).toUInt64 < pg2 w o hf hz hi hhi h.2 then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 124 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op124 hOp)
    let sh := pb3 w o hf hz
    let v :=
      if packSext64 sh (pg2 w o hf hz hi hhi h.2) ≤ packSext64 sh (pimm w o hf hz).toUInt64
      then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 125 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op125 hOp)
    let sh := pb3 w o hf hz
    let v :=
      if packSext64 sh (pimm w o hf hz).toUInt64 < packSext64 sh (pg2 w o hf hz hi hhi h.2)
      then 1 else 0
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) v h.1
  | 128 => .doKernel
  | 129 => .doKernel
  | _ => .next pcByte hi mem bank

/-- Fast packed primary dispatch (top-41 LOSO hot-first opcodes + `255` cold `.doKernel` ->
42 arms + secondary fallback) over pre-scaled `pcByte = pc * 8`. -/
@[expose, always_inline] public def stepPacked (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank) : PackOut :=
  have hp := packLoopInv_props inv
  have hmem : mem.size < USize.size := hp.1
  have hhi : hi.size < USize.size := hp.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  let o : USize := pcByte
  have hf : o.toNat + 8 ≤ w.size := hp.2.2.2.2
  match hOp : pb0 w hf with
  | 1 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op1 hOp)
    packBr w o hf hz pcByte hi mem bank (pg1 w o hf hz hi hhi h == (pb2 w o hf hz).toUInt64)
  | 11 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op11 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 + (pimm w o hf hz).toUInt64) h.1
  | 12 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op12 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 >>> (pb3 w o hf hz).toUInt64) h.1
  | 0 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op0 hOp)
    packBr w o hf hz pcByte hi mem bank (pg1 w o hf hz hi hhi h.1 < pg2 w o hf hz hi hhi h.2)
  | 2 =>
    stepSuperTripleInv env w pcByte hi mem bank inv hf .shlI64 .addM64 .ld8 rfl rfl
      ⟨⟨2, .triple .shlI64 .addM64 .ld8⟩, by rw [hOp]; rfl, rfl⟩
  | 39 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op39 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 - (pimm w o hf hz).toUInt64) h.1
  | 9 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op9 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2) h.1
  | 85 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op85 hOp)
    let va := pg3 w o hf hz hi hhi h.2.2.1
    let s1 := va + pg4 w o hf hz hi hhi h.2.2.2.1
    let s2 := s1 + (decide (pg5 w o hf hz hi hhi h.2.2.2.2 != 0)).toUInt64
    let r1 : UInt64 := (decide (s1 < va)).toUInt64 ||| (decide (s2 < s1)).toUInt64
    packSet2 pcByte hi mem bank hhi (ps1 w o hf hz) (ps2 w o hf hz) s2 r1 h.1 h.2.1
  | 42 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op42 hOp)
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1
    .next (pcByte + 8) hi (st8 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) bank
  | 27 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op27 hOp)
    packBr w o hf hz pcByte hi mem bank (pg1 w o hf hz hi hhi h != (pb2 w o hf hz).toUInt64)
  | 44 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op44 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 ^^^ pg3 w o hf hz hi hhi h.2.2) h.1
  | 6 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op6 hOp)
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1
    .next (pcByte + 8) hi (st4 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) bank
  | 10 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op10 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) (pimm w o hf hz).toUInt64 h
  | 17 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op17 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      ((pg2 w o hf hz hi hhi h.2 + (pimm w o hf hz).toUInt64) &&& 0xffffffff) h.1
  | 61 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op61 hOp)
    packBr w o hf hz pcByte hi mem bank ((pg1 w o hf hz hi hhi h &&& (pb2 w o hf hz).toUInt64) != 0)
  | 4 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op4 hOp)
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 2) +
      (pimm w o hf hz).toUInt64
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (ld4 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) h.1
  | 13 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op13 hOp)
    packBr w o hf hz pcByte hi mem bank (pg1 w o hf hz hi hhi h != 0)
  | 7 =>
    stepSuperTripleInv env w pcByte hi mem bank inv hf .shlI64 .addM64 .ld4 rfl rfl
      ⟨⟨7, .triple .shlI64 .addM64 .ld4⟩, by rw [hOp]; rfl, rfl⟩
  | 5 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .shlI64 .addM64 rfl
      ⟨⟨5, .pair .shlI64 .addM64⟩, by rw [hOp]; rfl, rfl⟩
  | 35 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op35 hOp)
    packBr w o hf hz pcByte hi mem bank (pg1 w o hf hz hi hhi h.1 == pg2 w o hf hz hi hhi h.2)
  | 38 =>
    stepSuperTripleInv env w pcByte hi mem bank inv hf .addM64 .ld8 .st8 rfl rfl
      ⟨⟨38, .triple .addM64 .ld8 .st8⟩, by rw [hOp]; rfl, rfl⟩
  | 28 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op28 hOp)
    let addr := pg2 w o hf hz hi hhi h.2.1
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) h.1
  | 130 => .doKernel
  | 3 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op3 hOp)
    packBr w o hf hz pcByte hi mem bank (pg2 w o hf hz hi hhi h.2 ≤ pg1 w o hf hz hi hhi h.1)
  | 73 =>
    stepSuperPairInv env w pcByte hi mem bank inv hf .addM64 .ld8 rfl
      ⟨⟨73, .pair .addM64 .ld8⟩, by rw [hOp]; rfl, rfl⟩
  | 22 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op22 hOp)
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 2) +
      (pimm w o hf hz).toUInt64
    .next (pcByte + 8) hi (st4 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) bank
  | 115 =>
    have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op115_bound hOp)
    have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
      let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op115 hOp hd) hs
    let c := packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 * c) h.1
  | 89 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op89 hOp)
    let va := pg3 w o hf hz hi hhi h.2.2.1
    let vb := pg4 w o hf hz hi hhi h.2.2.2
    packSet2 pcByte hi mem bank hhi (ps1 w o hf hz) (ps2 w o hf hz) (va * vb)
      (VM.vmMulHi64 va vb) h.1 h.2.1
  | 136 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op136 hOp)
    let vc := pg2 w o hf hz hi hhi h.2.1
    let va := pg3 w o hf hz hi hhi h.2.2.1
    let vb := pg4 w o hf hz hi hhi h.2.2.2
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) (if vc != 0 then va else vb) h.1
  | 16 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op16 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2) h.1
  | 29 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op29 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 <<< (pb3 w o hf hz).toUInt64) h.1
  | 46 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op46 hOp)
    packBr w o hf hz pcByte hi mem bank (pg1 w o hf hz hi hhi h.1 != pg2 w o hf hz hi hhi h.2)
  | 57 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op57 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 * (pimm w o hf hz).toUInt64) h.1
  | 26 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op26 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2 &&& (pimm w o hf hz).toUInt64) h.1
  | 37 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op37 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& 0xffffffff) h.1
  | 68 => .doRet
  | 70 => .doCall
  | 25 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op25 hOp)
    let addr := pg2 w o hf hz hi hhi h.2.1
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) h.1
  | 45 => .next (pimm w o hf hz).toUSize hi mem bank
  | 48 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op48 hOp)
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz)
      (pg2 w o hf hz hi hhi h.2.1 &&& pg3 w o hf hz hi hhi h.2.2) h.1
  | 41 =>
    have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op41 hOp)
    let addr := pg2 w o hf hz hi hhi h.2.1
    packSet1 pcByte hi mem bank hhi (ps1 w o hf hz) (ld1 mem addr.toUSize (h.2.2 hhi h.2.1)) h.1
  | 255 => .doKernel
  | _ =>
    stepPackSecondary env w pcByte hi mem bank inv hf

end LeanQbe.T.FastInterp
