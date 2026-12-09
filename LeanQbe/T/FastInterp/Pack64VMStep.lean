/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64
public import LeanQbe.T.FastInterp.Pack64Op
public import LeanQbe.T.FastInterp.Pack64Dec
public import LeanQbe.T.FastInterp.VMStep
public import LeanQbe.T.FastInterp.CallBank
public import LeanQbe.T.FastInterp.CallBankLiveLemmas
public import LeanQbe.T.FastInterp.SuperOpLemmas
public import LeanQbe.T.FastInterp.Pack64SuperChain

/-!
# Fuel-Free Packed 8-Byte Bytecode VM Stepper (`Pack64VMStep`)

Pure-Lean packed VM single/super/macro-step flat dispatcher (`stepPacked`,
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

/-- Dispatch outcome for `stepPacked`.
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

/-- Proof-only invariant hiding `P` and `pp` behind `∃` so `stepPacked`,
`CallBank.execCallK`, `CallBank.execRetK`, and `runPackedLoop` take strictly `6` runtime C
arguments `(env, w, pcByte, hi, mem, bank)` with zero captured closure variables. -/
@[expose] public def PackLoopInv (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank) : Prop :=
  ∃ (P : Prog) (pp : PackedProg), checkPacked P pp = true ∧
    env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ ∧
    w = pp.words ∧ PackHaltsByte P pcByte hi mem bank ∧
    (pp.dirtyOk = true → bank.dirtyOk = true)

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
    (pp.dirtyOk = true → b.bank.dirtyOk = true) →
    ∀ (pcB : USize) (n : Nat) (sB : VM.State),
      b.pcByte = pcB * 8 → VM.SafeHaltsIn P n sB →
      PackStateRel P sB ⟨pcB, b.hi, b.mem, b.bank⟩ →
      a.env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ ∧
      a.w = pp.words ∧
      (pp.dirtyOk = true → a.bank.dirtyOk = true) ∧
      ∃ (pcA : USize) (m : Nat) (sA : VM.State),
        a.pcByte = pcA * 8 ∧ m < n ∧
        VM.SafeHaltsIn P m sA ∧
        PackStateRel P sA ⟨pcA, a.hi, a.mem, a.bank⟩

private theorem packLoopLt_acc (P : Prog) (pp : PackedProg) (hchk : checkPacked P pp = true) :
    ∀ (n : Nat) (x : PackLoopCfg) (pc : USize) (s : VM.State),
      x.env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ →
      x.w = pp.words → (pp.dirtyOk = true → x.bank.dirtyOk = true) →
      x.pcByte = pc * 8 →
      VM.SafeHaltsIn P n s → PackStateRel P s ⟨pc, x.hi, x.mem, x.bank⟩ →
      Acc PackLoopLt x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x pc s henv hw hdir hpc hn hsr
    refine Acc.intro x fun y hy => ?_
    obtain ⟨henvY, hwY, hdirY, pcY, m, sY, hpcY, hlt, hm, hsrY⟩ :=
      hy P pp hchk henv hw hdir pc n s hpc hn hsr
    exact ih m hlt y pcY sY henvY hwY hdirY hpcY hm hsrY

public theorem packLoopLt_wf : WellFounded PackLoopLt :=
  ⟨fun x => by
    obtain ⟨P, pp, hchk, henv, hw, ⟨pc, n, hpc, s, hn, hsr⟩, hdir⟩ := x.inv
    exact packLoopLt_acc P pp hchk n x pc s henv hw hdir hpc hn hsr⟩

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
  obtain ⟨P, pp, hchk, _, hw, hp, _⟩ := inv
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
  obtain ⟨P, pp, hchk, henv, hw, hp, _⟩ := inv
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
    (hdk : bank'.dirtyOk = bank.dirtyOk)
    (hspec : ∀ (P : Prog) (pp : PackedProg), checkPacked P pp = true →
      env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ → w = pp.words →
      PackHaltsByte P pcByte hi mem bank → (pp.dirtyOk = true → bank.dirtyOk = true) →
      PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem' bank')) :
    ∃ inv' : PackLoopInv env w pcByte' hi' mem' bank',
      PackLoopLt ⟨env, w, pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ := by
  have inv' : PackLoopInv env w pcByte' hi' mem' bank' := by
    obtain ⟨P, pp, hchk, henv, hw, hp, hdir⟩ := inv
    exact ⟨P, pp, hchk, henv, hw, (PackStepSpec.of_next hp (hspec P pp hchk henv hw hp hdir)).1,
      fun h => hdk.trans (hdir h)⟩
  refine ⟨inv', fun P pp hchk henv hw hdir pcB n sB hpcB hn hsr => ?_⟩
  have hp : PackHaltsByte P pcByte hi mem bank := ⟨pcB, n, hpcB, sB, hn, hsr⟩
  obtain ⟨pc', m, s', hm, hpc', hlt, hsr', _, _⟩ :=
    hspec P pp hchk henv hw hp hdir pcB n sB hpcB hn hsr
  exact ⟨henv, hw, fun h => hdk.trans (hdir h), pc', m, s', hpc', hlt, hm, hsr'⟩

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
      have hdk : bank'.dirtyOk = bank.dirtyOk := by
        have hsp := CallBank.execCall_spec env.fns (pcByte >>> 3) hi bank (pimm w pcByte hf hz)
          (ps1 w pcByte hf hz) (ps2 w pcByte hf hz) hhi hbank hcall.1 (hcall.2 hcall.1).1
          (hcall.2 hcall.1).2
        rw [hEq] at hsp; exact hsp.2.2.1
      have hn' := packLoopInv_step_next inv hdk fun P pp hchk henv hw hpB _ => by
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

public theorem execRet_dirtyOk {hi mem : ByteArray} {bank : CallBank} {resBase : Slot}
    {hhi : hi.size < USize.size} {hbank : CallBankOk bank}
    {h1 : Frame.SliceOk hi resBase bank.retCount}
    {h2 : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount}
    {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hEq : CallBank.execRet hi mem bank resBase hhi hbank h1 h2 = .next pc' hi' mem' bank') :
    bank'.dirtyOk = bank.dirtyOk := by
  cases hts : bank.toStack with
  | nil =>
    rw [CallBank.execRet_nil hi mem bank resBase hhi hbank h1 h2 hts] at hEq
    cases hEq
  | cons sv rest =>
    obtain ⟨bk', hret, _, hdk, _, _⟩ :=
      CallBank.execRet_cons hi mem bank resBase hhi hbank h1 h2 hts
    rw [hret] at hEq; cases hEq; exact hdk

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
      have hn' := packLoopInv_step_next inv (execRet_dirtyOk hEq) fun P pp hchk henv hw hpB _ => by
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

public theorem stepBankAux_dirtyOk {P : Prog} {fns : Array FnInfo} (hfns : fns = P.fns)
    {pc : USize} {hi mem : ByteArray} {bank : CallBank}
    {hmem : mem.size < USize.size} {hhi : hi.size < USize.size} {hbank : CallBankOk bank}
    (ins : Instr) (hsafe : VM.InstrSafe P ⟨pc, hi, mem, bank.toStack, bank.retCount⟩ ins)
    {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hstep : stepBankAux P fns hfns pc hi mem bank hmem hhi hbank ins hsafe =
      .next pc' hi' mem' bank') : bank'.dirtyOk = bank.dirtyOk := by
  subst hfns
  unfold stepBankAux at hstep
  split at hstep
  · dsimp only [BankOut.ofLoopOut] at hstep
    split at hstep <;> (cases hstep; try rfl)
  · cases ins with
    | call fnIdx argBase retBase =>
      have hsp := CallBank.execCall_spec P.fns pc hi bank fnIdx argBase retBase
        hhi hbank hsafe.1 (hsafe.2 hsafe.1).1 (hsafe.2 hsafe.1).2
      dsimp only at hstep; cases hstep; exact hsp.2.2.1
    | ret resBase => exact execRet_dirtyOk hstep
    | _ => next hcr => simp [isCallOrRet] at hcr

public theorem stepPackColdInv_dirtyOk {env : PackEnv} {pc : USize}
    {hi mem : ByteArray} {bank : CallBank}
    {hmem : mem.size < USize.size} {hhi : hi.size < USize.size} {hbank : CallBankOk bank}
    {idx : UInt32} {hidx : idx.toNat < env.cold.size}
    {hsafe : VM.InstrSafe ⟨#[], env.fns, #[]⟩ ⟨pc, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[idx.toNat]'hidx)}
    {pcByte' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hres : stepPackColdInv env pc hi mem bank hmem hhi hbank idx hidx hsafe =
      .next pcByte' hi' mem' bank') :
    bank'.dirtyOk = bank.dirtyOk := by
  unfold stepPackColdInv at hres
  dsimp only at hres
  cases hstep : stepBankAux ⟨#[], env.fns, #[]⟩ env.fns rfl pc hi mem bank hmem hhi hbank
      (env.cold.uget idx.toUSize (pack_u32_toUSize_lt hidx))
      (by simpa [Array.uget, UInt32.toNat_toUSize] using hsafe) with
  | done _ _ => rw [hstep] at hres; cases hres
  | next pc1 hi1 mem1 bank1 =>
    rw [hstep] at hres; dsimp only [bankOutToByte] at hres; cases hres
    exact stepBankAux_dirtyOk rfl _ _ hstep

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
      obtain ⟨P, pp, hchk, henv, hw, hpB, _⟩ := inv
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
      obtain ⟨P, pp, hchk, henv, hw, hpB, _⟩ := inv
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
      obtain ⟨P, pp, hchk, henv, hw, hpB, _⟩ := inv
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
      obtain ⟨P, pp, hchk, henv, hw, hpB, _⟩ := inv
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

public theorem packLoopInv_chain2 {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank)
    {hf1 : pcByte.toNat + 8 ≤ w.size} {op : UInt8} (hOp : pb0 w hf1 = op)
    {k1 k2 : BaseKind} {ch : SuperChain} {sd : UInt8}
    (hdesc : superDescOfOp? op = some ⟨op, .pair k1 k2, ch, sd⟩) :
    Chain2Inv w pcByte hi mem k1 k2 ch := by
  obtain ⟨P, pp, hchk, _, hw, hpB, _⟩ := inv
  have hm := (checkPacked_sound hchk).1
  exact ⟨P, pp, bank, hchk, hw, packHaltsByte_pcByte hm hpB, packHaltsByte_bankHalts hm hpB,
    hf1, ⟨op, .pair k1 k2, ch, sd⟩, hOp ▸ hdesc, rfl, rfl⟩

public theorem packLoopInv_chain3 {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank)
    {hf1 : pcByte.toNat + 8 ≤ w.size} {op : UInt8} (hOp : pb0 w hf1 = op)
    {k1 k2 k3 : BaseKind} {ch : SuperChain} {sd : UInt8}
    (hdesc : superDescOfOp? op = some ⟨op, .triple k1 k2 k3, ch, sd⟩) :
    Chain3Inv w pcByte hi mem k1 k2 k3 ch := by
  obtain ⟨P, pp, hchk, _, hw, hpB, _⟩ := inv
  have hm := (checkPacked_sound hchk).1
  exact ⟨P, pp, bank, hchk, hw, packHaltsByte_pcByte hm hpB, packHaltsByte_bankHalts hm hpB,
    hf1, ⟨op, .triple k1 k2 k3, ch, sd⟩, hOp ▸ hdesc, rfl, rfl⟩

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


/-! ## Flat 256-Way `PackOp` Single-Switch Dispatch (`stepPacked`) -/

/-- Module-local `@[noinline]` `UInt8 → PackOp` decoder sharing `PackOp.ofByteBody` so both
single-TU `Pack64VMStep.c` and ThinLTO `Pack64VMStep + Pack64VM` builds fold it to `zext i8`
with zero external calls and zero `Pack64Op` link dependency. -/
@[expose, noinline] public def packOpOfByte (b : UInt8) : PackOp :=
  PackOp.ofByteBody b

section PackArms
variable (w : ByteArray) (o : USize) (hi mem : ByteArray) (bank : CallBank)
  (hf : o.toNat + 8 ≤ w.size) (hhi : hi.size < USize.size) (hz : w.size < packWordsLimit)

@[expose, always_inline] public def packArm0 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 0) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op0 hOp)
  packBr w o hf hz o hi mem bank (pg1 w o hf hz hi hhi h.1 < pg2 w o hf hz hi hhi h.2)
@[expose, always_inline] public def packArm1 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 1) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op1 hOp)
  packBr w o hf hz o hi mem bank (pg1 w o hf hz hi hhi h == (pb2 w o hf hz).toUInt64)
@[expose, always_inline] public def packArm3 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 3) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op3 hOp)
  packBr w o hf hz o hi mem bank (pg2 w o hf hz hi hhi h.2 ≤ pg1 w o hf hz hi hhi h.1)
@[expose, always_inline] public def packArm4 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 4) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op4 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 2) +
    (pimm w o hf hz).toUInt64
  let v := ld4 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm6 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 6) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op6 hOp)
  let vv := pg1 w o hf hz hi hhi h.1
  let addr := pg2 w o hf hz hi hhi h.2.1
  .next (o + 8) hi (st4 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) bank
@[expose, always_inline] public def packArm9 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 9) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op9 hOp)
  let v := pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm10 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 10) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op10 hOp)
  let v := (pimm w o hf hz).toUInt64
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h
@[expose, always_inline] public def packArm11 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 11) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op11 hOp)
  let v := pg2 w o hf hz hi hhi h.2 + (pimm w o hf hz).toUInt64
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm12 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 12) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op12 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    (pg2 w o hf hz hi hhi h.2 >>> (pb3 w o hf hz).toUInt64) h.1
@[expose, always_inline] public def packArm13 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 13) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op13 hOp)
  packBr w o hf hz o hi mem bank (pg1 w o hf hz hi hhi h != 0)
@[expose, always_inline] public def packArm16 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 16) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op16 hOp)
  let v := pg2 w o hf hz hi hhi h.2
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm17 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 17) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op17 hOp)
  let v := (pg2 w o hf hz hi hhi h.2 + (pimm w o hf hz).toUInt64) &&& 0xffffffff
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm18 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 18) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op18 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
  let v := ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm21 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 21) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op21 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    ((pg2 w o hf hz hi hhi h.2 <<< (pb3 w o hf hz).toUInt64) &&& 0xffffffff) h.1
@[expose, always_inline] public def packArm22 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 22) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op22 hOp)
  let vv := pg1 w o hf hz hi hhi h.1
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 2) +
    (pimm w o hf hz).toUInt64
  .next (o + 8) hi (st4 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) bank
@[expose, always_inline] public def packArm25 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 25) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op25 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1
  let v := ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm26 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 26) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op26 hOp)
  let v := pg2 w o hf hz hi hhi h.2 &&& (pimm w o hf hz).toUInt64
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm27 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 27) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op27 hOp)
  packBr w o hf hz o hi mem bank (pg1 w o hf hz hi hhi h != (pb2 w o hf hz).toUInt64)
@[expose, always_inline] public def packArm28 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 28) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op28 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1
  let v := ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm29 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 29) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op29 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    (pg2 w o hf hz hi hhi h.2 <<< (pb3 w o hf hz).toUInt64) h.1
@[expose, always_inline] public def packArm31 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 31) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op31 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    (pg2 w o hf hz hi hhi h.2 ^^^ (pimm w o hf hz).toUInt64) h.1
@[expose, always_inline] public def packArm32 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 32) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op32 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    (pg2 w o hf hz hi hhi h.2.1 ||| pg3 w o hf hz hi hhi h.2.2) h.1
@[expose, always_inline] public def packArm34 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 34) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op34_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op34 hOp hd) hs
  packBr w o hf hz o hi mem bank
    (pg1 w o hf hz hi hhi h != packLdPool env.consts (pb2 w o hf hz) hcb)
@[expose, always_inline] public def packArm35 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 35) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op35 hOp)
  packBr w o hf hz o hi mem bank (pg1 w o hf hz hi hhi h.1 == pg2 w o hf hz hi hhi h.2)
@[expose, always_inline] public def packArm37 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 37) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op37 hOp)
  let v := pg2 w o hf hz hi hhi h.2 &&& 0xffffffff
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm39 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 39) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op39 hOp)
  let v := pg2 w o hf hz hi hhi h.2 - (pimm w o hf hz).toUInt64
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm41 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 41) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op41 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1
  let v := ld1 mem addr.toUSize (h.2.2 hhi h.2.1)
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm42 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 42) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op42 hOp)
  let vv := pg1 w o hf hz hi hhi h.1
  let addr := pg2 w o hf hz hi hhi h.2.1
  .next (o + 8) hi (st8 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) bank
@[expose, always_inline] public def packArm44 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 44) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op44 hOp)
  let v := pg2 w o hf hz hi hhi h.2.1 ^^^ pg3 w o hf hz hi hhi h.2.2
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm46 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 46) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op46 hOp)
  packBr w o hf hz o hi mem bank (pg1 w o hf hz hi hhi h.1 != pg2 w o hf hz hi hhi h.2)
@[expose, always_inline] public def packArm47 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 47) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op47 hOp)
  let v := (pg2 w o hf hz hi hhi h.2 * (pimm w o hf hz).toUInt64) &&& 0xffffffff
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm48 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 48) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op48 hOp)
  let v := pg2 w o hf hz hi hhi h.2.1 &&& pg3 w o hf hz hi hhi h.2.2
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm50 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 50) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op50_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op50 hOp hd) hs
  packBr w o hf hz o hi mem bank
    ((pg1 w o hf hz hi hhi h &&& packLdPool env.consts (pb2 w o hf hz) hcb) != 0)
@[expose, always_inline] public def packArm51 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 51) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op51 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    ((pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2) &&& 0xffffffff) h.1
@[expose, always_inline] public def packArm57 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 57) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op57 hOp)
  let v := pg2 w o hf hz hi hhi h.2 * (pimm w o hf hz).toUInt64
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm58 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 58) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op58 hOp)
  let v := (pg2 w o hf hz hi hhi h.2 - (pimm w o hf hz).toUInt64) &&& 0xffffffff
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm61 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 61) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op61 hOp)
  packBr w o hf hz o hi mem bank ((pg1 w o hf hz hi hhi h &&& (pb2 w o hf hz).toUInt64) != 0)
@[expose, always_inline] public def packArm65 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 65) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op65 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    (pg2 w o hf hz hi hhi h.2.1 - pg3 w o hf hz hi hhi h.2.2) h.1
@[expose, always_inline] public def packArm66 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 66) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op66 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2.1 +
    (pimm w o hf hz).toUInt64
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    (ld1 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1)) h.1
@[expose, always_inline] public def packArm67 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 67) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op67_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op67 hOp hd) hs
  packBr w o hf hz o hi mem bank
    (pg1 w o hf hz hi hhi h == packLdPool env.consts (pb2 w o hf hz) hcb)
@[expose, always_inline] public def packArm72 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 72) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op72 hOp)
  packBr w o hf hz o hi mem bank ((pg1 w o hf hz hi hhi h &&& (pb2 w o hf hz).toUInt64) == 0)
@[expose, always_inline] public def packArm74 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 74) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op74 hOp)
  let v := if (pimm w o hf hz).toUInt64 ≤ pg2 w o hf hz hi hhi h.2 then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm75 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 75) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op75 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    (pg2 w o hf hz hi hhi h.2 ||| (pimm w o hf hz).toUInt64) h.1
@[expose, always_inline] public def packArm77 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 77) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op77 hOp)
  let vv := pg1 w o hf hz hi hhi h.1
  let addr := pg2 w o hf hz hi hhi h.2.1
  .next (o + 8) hi (st1 mem addr.toUSize vv (h.2.2 hhi h.2.1)) bank
@[expose, always_inline] public def packArm78 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 78) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op78 hOp)
  let v := if pg2 w o hf hz hi hhi h.2 < (pimm w o hf hz).toUInt64 then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm80 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 80) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op80 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    (pg2 w o hf hz hi hhi h.2.1 * pg3 w o hf hz hi hhi h.2.2) h.1
@[expose, always_inline] public def packArm81 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 81) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op81 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    (pg2 w o hf hz hi hhi h.2.1 >>> (pg3 w o hf hz hi hhi h.2.2 &&& 63)) h.1
@[expose, always_inline] public def packArm82 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 82) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op82_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op82 hOp hd) hs
  let c := packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb
  packSet1 o hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& c) h.1
@[expose, always_inline] public def packArm83 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 83) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op83 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    (pg2 w o hf hz hi hhi h.2.1 <<< (pg3 w o hf hz hi hhi h.2.2 &&& 63)) h.1
@[expose, always_inline] public def packArm84 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 84) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op84 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    ((pg2 w o hf hz hi hhi h.2.1 - pg3 w o hf hz hi hhi h.2.2) &&& 0xffffffff) h.1
@[expose, always_inline] public def packArm85 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 85) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op85 hOp)
  let va := pg3 w o hf hz hi hhi h.2.2.1
  let s1 := va + pg4 w o hf hz hi hhi h.2.2.2.1
  let s2 := s1 + (decide (pg5 w o hf hz hi hhi h.2.2.2.2 != 0)).toUInt64
  let r1 : UInt64 := (decide (s1 < va)).toUInt64 ||| (decide (s2 < s1)).toUInt64
  packSet2 o hi mem bank hhi (ps1 w o hf hz) (ps2 w o hf hz) s2 r1 h.1 h.2.1
@[expose, always_inline] public def packArm86 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 86) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op86_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op86 hOp hd) hs
  let v := if packLdPool env.consts (pb3 w o hf hz) hcb ≤ pg2 w o hf hz hi hhi h.2 then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm87 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 87) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op87_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op87 hOp hd) hs
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    (packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb) h
@[expose, always_inline] public def packArm88 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 88) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op88 hOp)
  let v := if packSext8Cmp (pg2 w o hf hz hi hhi h.2) (pimm w o hf hz).toUInt64 then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm89 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 89) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op89 hOp)
  let va := pg3 w o hf hz hi hhi h.2.2.1
  let vb := pg4 w o hf hz hi hhi h.2.2.2
  packSet2 o hi mem bank hhi (ps1 w o hf hz) (ps2 w o hf hz) (va * vb)
    (VM.vmMulHi64 va vb) h.1 h.2.1
@[expose, always_inline] public def packArm90 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 90) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op90 hOp)
  let v := if pg2 w o hf hz hi hhi h.2 == (pimm w o hf hz).toUInt64 then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm91 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 91) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op91 hOp)
  let v := ld1 mem (pg1 w o hf hz hi hhi h.1 + pg2 w o hf hz hi hhi h.2.1).toUSize
    (h.2.2 hhi h.1 h.2.1)
  packBr w o hf hz o hi mem bank ((v &&& 0x80) == 0)
@[expose, always_inline] public def packArm92 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 92) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op92_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op92 hOp hd) hs
  let c := packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb
  packSet1 o hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 ||| c) h.1
@[expose, always_inline] public def packArm93 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 93) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op93 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz) (~~~pg2 w o hf hz hi hhi h.2) h.1
@[expose, always_inline] public def packArm94 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 94) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op94 hOp)
  let v := if pg2 w o hf hz hi hhi h.2 != (pimm w o hf hz).toUInt64 then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm95 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 95) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op95 hOp)
  let vv := pg1 w o hf hz hi hhi h.1
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
  .next (o + 8) hi (st8 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) bank
@[expose, always_inline] public def packArm96 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 96) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op96 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& 0xff) h.1
@[expose, always_inline] public def packArm97 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 97) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op97_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op97 hOp hd) hs
  packBr w o hf hz o hi mem bank
    ((pg1 w o hf hz hi hhi h &&& packLdPool env.consts (pb2 w o hf hz) hcb) == 0)
@[expose, always_inline] public def packArm98 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 98) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op98 hOp)
  packBr w o hf hz o hi mem bank ((pg1 w o hf hz hi hhi h &&& 0x80) != 0)
@[expose, always_inline] public def packArm99 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 99) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op99_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op99 hOp hd) hs
  let v := if pg2 w o hf hz hi hhi h.2 < packLdPool env.consts (pb3 w o hf hz) hcb then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm100 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 100) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op100 hOp)
  let v := if pg2 w o hf hz hi hhi h.2.1 == pg3 w o hf hz hi hhi h.2.2 then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm101 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 101) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op101 hOp)
  let v :=
    if (pg2 w o hf hz hi hhi h.2).toInt64 < (pimm w o hf hz).toUInt64.toInt64 then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm102 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 102) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op102 hOp)
  let vv := pg1 w o hf hz hi hhi h.1
  let addr := pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2.1 +
    (pimm w o hf hz).toUInt64
  .next (o + 8) hi (st1 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1)) bank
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
  else .next (o + 8) hi' mem bank
@[expose, always_inline] public def packArm104 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 104) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op104 hOp)
  let v := if pg3 w o hf hz hi hhi h.2.2 ≤ pg2 w o hf hz hi hhi h.2.1 then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm105 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 105) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op105 hOp)
  let v := if pg3 w o hf hz hi hhi h.2.2 < pg2 w o hf hz hi hhi h.2.1 then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm106 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 106) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op106 hOp)
  let v := if pg2 w o hf hz hi hhi h.2.1 ≤ pg3 w o hf hz hi hhi h.2.2 then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm107 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 107) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op107 hOp)
  let va := pg3 w o hf hz hi hhi h.2.2.1
  let vb := pg4 w o hf hz hi hhi h.2.2.2.1
  let cin : UInt64 := (decide (pg5 w o hf hz hi hhi h.2.2.2.2 != 0)).toUInt64
  let r1 : UInt64 := (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
  packSet2 o hi mem bank hhi (ps1 w o hf hz) (ps2 w o hf hz) (va - vb - cin) r1 h.1 h.2.1
@[expose, always_inline] public def packArm108 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 108) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op108 hOp)
  let v := if pg2 w o hf hz hi hhi h.2 ≤ (pimm w o hf hz).toUInt64 then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm109 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 109) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op109 hOp)
  let v := if (pimm w o hf hz).toUInt64 < pg2 w o hf hz hi hhi h.2 then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm110 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 110) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op110 hOp)
  let v := if pg2 w o hf hz hi hhi h.2.1 < pg3 w o hf hz hi hhi h.2.2 then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm111 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 111) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op111 hOp)
  let v := if pg2 w o hf hz hi hhi h.2.1 != pg3 w o hf hz hi hhi h.2.2 then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm112 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 112) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op112 hOp)
  let v := ld1 mem (pg1 w o hf hz hi hhi h.1 + pg2 w o hf hz hi hhi h.2.1).toUSize
    (h.2.2 hhi h.1 h.2.1)
  packBr w o hf hz o hi mem bank (v - 1 < 0x7f)
@[expose, always_inline] public def packArm113 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 113) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op113 hOp)
  packBr w o hf hz o hi mem bank ((pg1 w o hf hz hi hhi h &&& 0xff) - 1 < 0x7f)
@[expose, always_inline] public def packArm114 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 114) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op114_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op114 hOp hd) hs
  let c := packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb
  packSet1 o hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 + c) h.1
@[expose, always_inline] public def packArm115 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 115) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op115_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op115 hOp hd) hs
  let c := packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb
  let v := pg2 w o hf hz hi hhi h.2 * c
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm116 (env : PackEnv)
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 116) : PackOut :=
  have hcb := packLoopInv_op_prop inv hOp rfl (fun _ => dec_op116_bound hOp)
  have h : Frame.SlotOk hi (ps1 w o hf hz) ∧ Frame.SlotOk hi (ps2 w o hf hz) :=
    let ⟨_, hd, hs⟩ := packLoopInv_decBase inv hOp rfl; cast_hins (dec_op116 hOp hd) hs
  let c := packLdPool16 env.consts (pimm w o hf hz).toUInt16 hcb
  packSet1 o hi mem bank hhi (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 - c) h.1
@[expose, always_inline] public def packArm117 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 117) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op117 hOp)
  let v := (packSext64 (pb3 w o hf hz) (pg2 w o hf hz hi hhi h.2)).toUInt64
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm118 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 118) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op118 hOp)
  let sh := (pb4 w o hf hz).toUInt64
  let amt := (pb3 w o hf hz).toUInt64
  let v := (((pg2 w o hf hz hi hhi h.2 <<< sh).toInt64) >>> (sh + amt).toInt64).toUInt64
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm119 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 119) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op119 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz) (0 - pg2 w o hf hz hi hhi h.2) h.1
@[expose, always_inline] public def packArm120 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 120) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op120 hOp)
  let v := (pg2 w o hf hz hi hhi h.2.1 <<< (pg3 w o hf hz hi hhi h.2.2 &&& 31)) &&& 0xffffffff
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm121 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 121) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op121 hOp)
  let v := pg2 w o hf hz hi hhi h.2.1 >>> (pg3 w o hf hz hi hhi h.2.2 &&& 31)
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm122 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 122) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op122 hOp)
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    ((~~~pg2 w o hf hz hi hhi h.2) &&& 0xffffffff) h.1
@[expose, always_inline] public def packArm123 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 123) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op123 hOp)
  let sh := pb3 w o hf hz
  let v :=
    if packSext64 sh (pg2 w o hf hz hi hhi h.2) < packSext64 sh (pimm w o hf hz).toUInt64
    then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm124 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 124) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op124 hOp)
  let sh := pb3 w o hf hz
  let v :=
    if packSext64 sh (pg2 w o hf hz hi hhi h.2) ≤ packSext64 sh (pimm w o hf hz).toUInt64
    then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm125 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 125) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op125 hOp)
  let sh := pb3 w o hf hz
  let v :=
    if packSext64 sh (pimm w o hf hz).toUInt64 < packSext64 sh (pg2 w o hf hz hi hhi h.2)
    then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm126 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 126) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op126 hOp)
  let sh := pb3 w o hf hz
  let v :=
    if packSext64 sh (pimm w o hf hz).toUInt64 ≤ packSext64 sh (pg2 w o hf hz hi hhi h.2)
    then 1 else 0
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm136 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 136) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op136 hOp)
  let vc := pg2 w o hf hz hi hhi h.2.1
  let va := pg3 w o hf hz hi hhi h.2.2.1
  let vb := pg4 w o hf hz hi hhi h.2.2.2
  let v := if vc != 0 then va else vb
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm137 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 137) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op137 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 3) +
    (pimm w o hf hz).toUInt64
  packSet1 o hi mem bank hhi (ps1 w o hf hz)
    (ld8 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) h.1
@[expose, always_inline] public def packArm138 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 138) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op138 hOp)
  let vv := pg1 w o hf hz hi hhi h.1
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 3) +
    (pimm w o hf hz).toUInt64
  .next (o + 8) hi (st8 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) bank
@[expose, always_inline] public def packArm139 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 139) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op139 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
  let v := ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm140 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank)
    (hmem : mem.size < USize.size) (hOp : pb0 w hf = 140) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op140 hOp)
  let vv := pg1 w o hf hz hi hhi h.1
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
  .next (o + 8) hi (st4 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) bank
@[expose, always_inline] public def packArm141 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 141) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op141 hOp)
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
  let v := ld1 mem addr.toUSize (h.2.2 hhi h.2.1)
  packSet1 o hi mem bank hhi (ps1 w o hf hz) v h.1
@[expose, always_inline] public def packArm142 {env : PackEnv}
    (inv : PackLoopInv env w o hi mem bank) (hOp : pb0 w hf = 142) : PackOut :=
  have h := packLoopInv_op_safe inv hOp rfl (fun _ => dec_op142 hOp)
  let vv := pg1 w o hf hz hi hhi h.1
  let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
  .next (o + 8) hi (st1 mem addr.toUSize vv (h.2.2 hhi h.2.1)) bank
end PackArms

/-- Single-switch 256-constructor `PackOp` dispatcher parameterized by `(op, hOp)` so
`stepPacked_bank_eq` and `stepPacked_sound` perform direct `cases op` ι-reduction with zero
`splitter` / `congr_eq_*` synthesis. -/
@[expose, always_inline] public def stepPackedOp (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank) (hf : pcByte.toNat + 8 ≤ w.size)
    (op : PackOp) (hOp : packOpOfByte (pb0 w hf) = op) : PackOut :=
  have hp := packLoopInv_props inv
  have hmem : mem.size < USize.size := hp.1
  have hhi : hi.size < USize.size := hp.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  let mkNext := fun pc' hi' mem' => PackOut.next pc' hi' mem' bank
  match op, hOp with
  | .op0, hOp => packArm0 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op1, hOp => packArm1 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op2, hOp => execSup2 w pcByte hi mem (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op3, hOp => packArm3 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op4, hOp => packArm4 w pcByte hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op5, hOp => execSup5 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op6, hOp => packArm6 w pcByte hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op7, hOp => execSup7 w pcByte hi mem (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op8, hOp => execSup8 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op9, hOp => packArm9 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op10, hOp => packArm10 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op11, hOp => packArm11 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op12, hOp => packArm12 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op13, hOp => packArm13 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op14, hOp => execSup14 w pcByte hi mem (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op15, hOp => execSup15 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op16, hOp => packArm16 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op17, hOp => packArm17 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op18, hOp => packArm18 w pcByte hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op19, hOp => execSup19 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op20, hOp => execSup20 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op21, hOp => packArm21 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op22, hOp => packArm22 w pcByte hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op23, hOp => execSup23 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op24, hOp => execSup24 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op25, hOp => packArm25 w pcByte hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op26, hOp => packArm26 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op27, hOp => packArm27 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op28, hOp => packArm28 w pcByte hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op29, hOp => packArm29 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op30, hOp => execSup30 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op31, hOp => packArm31 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op32, hOp => packArm32 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op33, hOp => execSup33 w pcByte hi mem (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op34, hOp => packArm34 w pcByte hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op35, hOp => packArm35 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op36, hOp => execSup36 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op37, hOp => packArm37 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op38, hOp => execSup38 w pcByte hi mem (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op39, hOp => packArm39 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op40, hOp => execSup40 w pcByte hi mem (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op41, hOp => packArm41 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op42, hOp => packArm42 w pcByte hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op43, hOp => execSup43 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op44, hOp => packArm44 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op45, _ => .next (pimm w pcByte hf hz).toUSize hi mem bank
  | .op46, hOp => packArm46 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op47, hOp => packArm47 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op48, hOp => packArm48 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op49, hOp => execSup49 w pcByte hi mem (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op50, hOp => packArm50 w pcByte hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op51, hOp => packArm51 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op52, hOp => execSup52 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op53, hOp => execSup53 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op54, hOp => execSup54 w pcByte hi mem (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op55, hOp => execSup55 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op56, hOp => execSup56 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op57, hOp => packArm57 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op58, hOp => packArm58 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op59, hOp => execSup59 w pcByte hi mem (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op60, hOp => execSup60 w pcByte hi mem (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op61, hOp => packArm61 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op62, hOp => execSup62 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op63, hOp => execSup63 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op64, hOp => execSup64 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op65, hOp => packArm65 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op66, hOp => packArm66 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op67, hOp => packArm67 w pcByte hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op68, _ => .doRet
  | .op69, hOp => execSup69 w pcByte hi mem (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op70, _ => .doCall
  | .op71, hOp => execSup71 w pcByte hi mem (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op72, hOp => packArm72 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op73, hOp => execSup73 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op74, hOp => packArm74 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op75, hOp => packArm75 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op76, hOp => execSup76 w pcByte hi mem (packLoopInv_chain3 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op77, hOp => packArm77 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op78, hOp => packArm78 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op79, hOp => execSup79 w pcByte hi mem (packLoopInv_chain2 inv (PackOp.byte_eq hOp) rfl) mkNext
  | .op80, hOp => packArm80 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op81, hOp => packArm81 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op82, hOp => packArm82 w pcByte hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op83, hOp => packArm83 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op84, hOp => packArm84 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op85, hOp => packArm85 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op86, hOp => packArm86 w pcByte hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op87, hOp => packArm87 w pcByte hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op88, hOp => packArm88 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op89, hOp => packArm89 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op90, hOp => packArm90 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op91, hOp => packArm91 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op92, hOp => packArm92 w pcByte hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op93, hOp => packArm93 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op94, hOp => packArm94 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op95, hOp => packArm95 w pcByte hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op96, hOp => packArm96 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op97, hOp => packArm97 w pcByte hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op98, hOp => packArm98 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op99, hOp => packArm99 w pcByte hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op100, hOp => packArm100 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op101, hOp => packArm101 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op102, hOp => packArm102 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op103, hOp => packArm103 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op104, hOp => packArm104 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op105, hOp => packArm105 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op106, hOp => packArm106 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op107, hOp => packArm107 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op108, hOp => packArm108 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op109, hOp => packArm109 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op110, hOp => packArm110 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op111, hOp => packArm111 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op112, hOp => packArm112 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op113, hOp => packArm113 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op114, hOp => packArm114 w pcByte hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op115, hOp => packArm115 w pcByte hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op116, hOp => packArm116 w pcByte hi mem bank hf hhi hz env inv (PackOp.byte_eq hOp)
  | .op117, hOp => packArm117 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op118, hOp => packArm118 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op119, hOp => packArm119 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op120, hOp => packArm120 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op121, hOp => packArm121 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op122, hOp => packArm122 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op123, hOp => packArm123 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op124, hOp => packArm124 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op125, hOp => packArm125 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op126, hOp => packArm126 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op128, _ => .doKernel
  | .op129, _ => .doKernel
  | .op130, _ => .doKernel
  | .op136, hOp => packArm136 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op137, hOp => packArm137 w pcByte hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op138, hOp => packArm138 w pcByte hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op139, hOp => packArm139 w pcByte hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op140, hOp => packArm140 w pcByte hi mem bank hf hhi hz inv hmem (PackOp.byte_eq hOp)
  | .op141, hOp => packArm141 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op142, hOp => packArm142 w pcByte hi mem bank hf hhi hz inv (PackOp.byte_eq hOp)
  | .op255, _ => .doKernel
  | _, _ => .next pcByte hi mem bank

/-- Flat single-switch 256-constructor `PackOp` dispatch over pre-scaled `pcByte = pc * 8`
(6 runtime C arguments: `env`, `w`, `pcByte`, `hi`, `mem`, `bank`; `1` opcode `jmp *` table). -/
@[expose, always_inline] public def stepPacked (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank) : PackOut :=
  have hf : pcByte.toNat + 8 ≤ w.size := (packLoopInv_props inv).2.2.2.2
  stepPackedOp env w pcByte hi mem bank inv hf (packOpOfByte (pb0 w hf)) rfl

private theorem stepPackedOp_bank_eq {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank}
    {inv : PackLoopInv env w pcByte hi mem bank} {hf : pcByte.toNat + 8 ≤ w.size}
    (op : PackOp) (hOp : packOpOfByte (pb0 w hf) = op)
    {pcByte' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hres : stepPackedOp env w pcByte hi mem bank inv hf op hOp =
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
        packArm98, packArm99, packArm100, packArm101, packArm102, packArm103, packArm104,
        packArm105, packArm106, packArm107, packArm108, packArm109, packArm110, packArm111,
        packArm112, packArm113, packArm114, packArm115, packArm116, packArm117, packArm118,
        packArm119, packArm120, packArm121, packArm122, packArm123, packArm124, packArm125,
        packArm126, packArm136, packArm137, packArm138, packArm139, packArm140, packArm141,
        packArm142, packSet1, packSet2, packBr] at hres;
       first | (cases hres; rfl) | (split at hres <;> (cases hres; rfl)))
    | (dsimp only [execSup2, execSup5, execSup7, execSup8, execSup14, execSup15, execSup19,
        execSup20, execSup23, execSup24, execSup30, execSup33, execSup36, execSup38, execSup40,
        execSup43, execSup49, execSup52, execSup53, execSup54, execSup55, execSup56, execSup59,
        execSup60, execSup62, execSup63, execSup64, execSup69, execSup71, execSup73, execSup76,
        execSup79] at hres;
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
