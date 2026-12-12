/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.MemBitKernel
public import LeanQbe.T.FastInterp.MemKernelLemmas
public import LeanQbe.T.FastInterp.Pack64VMStep
public import LeanQbe.T.FastInterp.CallBankLiveLemmas
public import LeanQbe.T.FastInterp.FuseLiveLemmas

/-!
# Base Concrete Step Helpers & Symbolic Invariants for `MemBitKernel`

Shard 1 of the `MemBitKernel` soundness proof: concrete single/multi-step VM helpers, total flat
frame slot accessors, `MemWidth.bytes`/`USize` fit lemmas, `InvExpr` slot/load-8 lemmas, symbolic
state semantics (`BitSymValSem`, `BitSymInv`, `BitBodyOutcome`, `BitTracePost`), and trace /
register-step preservation lemmas.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false

/-! ## 1. Public Definitions, Relations & Symbolic State Semantics -/

public noncomputable abbrev bVmStep0 (P : Prog) (pc : USize) (hi mem : ByteArray)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ins : Instr) (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins) : VM.LoopOut :=
  VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi
    (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hins

public inductive BitSteps (P : Prog) :
    USize → ByteArray → ByteArray → USize → ByteArray → ByteArray → Prop where
  | one {pc pc' : USize} {hi mem hi' mem' : ByteArray} {ins : Instr}
      (hpc : pc.toNat < P.code.size) (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
      (hcode : P.code[pc.toNat]'hpc = ins) (hcr : isCallOrRet ins = false)
      (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins)
      (hstep : bVmStep0 P pc hi mem hmem hhi ins hins = .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
      BitSteps P pc hi mem pc' hi' mem'
  | trans {pc pc1 pc2 : USize} {hi mem hi1 mem1 hi2 mem2 : ByteArray} :
      BitSteps P pc hi mem pc1 hi1 mem1 → BitSteps P pc1 hi1 mem1 pc2 hi2 mem2 →
      BitSteps P pc hi mem pc2 hi2 mem2

@[expose] public noncomputable def bGetSlotD (hi : ByteArray) (s : Slot) : UInt64 :=
  if h : s.toNat * 8 + 7 < hi.size ∧ hi.size < USize.size then Frame.get hi s h.1 h.2 else 0

@[expose] public noncomputable def evalBitLimD (lim : MemLim) (hi : ByteArray) : UInt64 :=
  match lim with
  | .imm v => v
  | .slot s => bGetSlotD hi s

@[expose] public def InvSlotsP (P : Slot → Prop) : InvExpr → Prop
  | .slot s => P s
  | .const _ => True
  | .mulI e _ _ | .subI e _ _ | .addI e _ _ => InvSlotsP P e
  | .load8 sPtr _ => P sPtr

@[expose] public def AddrSlotsP (P : Slot → Prop) (a : BitAddrSpec) : Prop :=
  InvSlotsP P a.base ∧ ∀ e, a.off? = some e → InvSlotsP P e

@[expose] public noncomputable def getSlotOptD (hi : ByteArray) (s : Slot) : Option UInt64 :=
  some (bGetSlotD hi s)

@[expose] public noncomputable def evalInvD (hi0 mem0 : ByteArray) (hmem0 : mem0.size < USize.size)
    (e : InvExpr) : Option UInt64 :=
  evalInvExpr (getSlotOptD hi0) mem0 hmem0 e

@[expose] public noncomputable def evalBitAddrD (w : MemWidth) (addr : BitAddrSpec)
    (hi0 mem0 : ByteArray) (hmem0 : mem0.size < USize.size) (idxVal : UInt64) : Option UInt64 :=
  match evalInvD hi0 mem0 hmem0 addr.base with
  | none => none
  | some b =>
    match addr.off? with
    | none => some (evalBitAddr w addr b 0 idxVal)
    | some eO =>
      match evalInvD hi0 mem0 hmem0 eO with
      | none => none
      | some o => some (evalBitAddr w addr b o idxVal)

@[expose] public noncomputable def evalBitOpResD (w : MemWidth) (op : MemBitOp) (sIdx : Slot)
    (hi0 mem0 : ByteArray) (hmem0 : mem0.size < USize.size) : Option UInt64 :=
  match op with
  | .memcpy src =>
    match evalBitAddrD w src hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) with
    | none => none
    | some a =>
      if h : a.toUSize.toNat + w.bytes ≤ mem0.size then
        some (loadWidthBA w mem0 a.toUSize h hmem0)
      else none
  | .bitUnary bop src mask =>
    match evalBitAddrD w src hi0 mem0 hmem0 (bGetSlotD hi0 sIdx),
          evalInvD hi0 mem0 hmem0 mask with
    | some a, some m =>
      if h : a.toUSize.toNat + w.bytes ≤ mem0.size then
        some (evalBitOp bop (loadWidthBA w mem0 a.toUSize h hmem0) m)
      else none
    | _, _ => none
  | .bitBinary bop srcA srcB =>
    match evalBitAddrD w srcA hi0 mem0 hmem0 (bGetSlotD hi0 sIdx),
          evalBitAddrD w srcB hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) with
    | some aA, some aB =>
      if hA : aA.toUSize.toNat + w.bytes ≤ mem0.size then
        if hB : aB.toUSize.toNat + w.bytes ≤ mem0.size then
          some (evalBitOp bop (loadWidthBA w mem0 aA.toUSize hA hmem0)
            (loadWidthBA w mem0 aB.toUSize hB hmem0))
        else none
      else none
    | _, _ => none
  | .bitScan .. => none

@[expose] public def BitSymValSem (ns : Nat) (sIdx : Slot) (hi0 mem0 : ByteArray)
    (hmem0 : mem0.size < USize.size) : BitSymVal → UInt64 → Prop
  | .unk, _ => True
  | .inv e, v => InvSlotsP (fun s => s.toNat < ns) e ∧ evalInvD hi0 mem0 hmem0 e = some v
  | .offIdx idx off? off32, v =>
    idx.toNat < ns ∧ match off? with
      | none => v = bGetSlotD hi0 idx
      | some eO =>
        InvSlotsP (fun s => s.toNat < ns) eO ∧
        ∃ o, evalInvD hi0 mem0 hmem0 eO = some o ∧
          v = if off32 then (o + bGetSlotD hi0 idx) &&& 0xffffffff else o + bGetSlotD hi0 idx
  | .byteOff w idx off? off32, v =>
    idx.toNat < ns ∧ match off? with
      | none => v = bGetSlotD hi0 idx <<< w.shift.toUInt64
      | some eO =>
        InvSlotsP (fun s => s.toNat < ns) eO ∧
        ∃ o, evalInvD hi0 mem0 hmem0 eO = some o ∧
          v = (if off32 then (o + bGetSlotD hi0 idx) &&& 0xffffffff else o + bGetSlotD hi0 idx) <<<
            w.shift.toUInt64
  | .ptrAddr w idx addr, v =>
    idx.toNat < ns ∧ AddrSlotsP (fun s => s.toNat < ns) addr ∧
      evalBitAddrD w addr hi0 mem0 hmem0 (bGetSlotD hi0 idx) = some v
  | .loaded w src, v =>
    ∃ a, evalBitAddrD w src hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some a ∧
      ∃ h : a.toUSize.toNat + w.bytes ≤ mem0.size, v = loadWidthBA w mem0 a.toUSize h hmem0
  | .bitUnaryVal w bop src mask, v =>
    ∃ a m, evalBitAddrD w src hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some a ∧
      evalInvD hi0 mem0 hmem0 mask = some m ∧
      ∃ h : a.toUSize.toNat + w.bytes ≤ mem0.size,
        v = evalBitOp bop (loadWidthBA w mem0 a.toUSize h hmem0) m
  | .bitBinaryVal w bop srcA srcB, v =>
    ∃ aA aB, evalBitAddrD w srcA hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some aA ∧
      evalBitAddrD w srcB hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some aB ∧
      ∃ (hA : aA.toUSize.toNat + w.bytes ≤ mem0.size)
        (hB : aB.toUSize.toNat + w.bytes ≤ mem0.size),
        v = evalBitOp bop (loadWidthBA w mem0 aA.toUSize hA hmem0)
          (loadWidthBA w mem0 aB.toUSize hB hmem0)
  | .nextIdx idx idx32, v => idx.toNat < ns ∧ v = stepMemIdx idx32 (bGetSlotD hi0 idx)

public structure BitSymInv (ns : Nat) (sIdx : Slot) (hi0 mem0 : ByteArray)
    (hmem0 : mem0.size < USize.size) (st : BitSymState) (hi mem : ByteArray) : Prop where
  slotsSz : st.slots.size = ns
  wrSz : st.written.size = ns
  wrPreSz : st.writtenPreScan.size = ns
  hiSz : hi.size = hi0.size
  memSz : mem.size = mem0.size
  unwr : ∀ s : Slot, s.toNat < ns → st.written.getD s.toNat false = false →
    bGetSlotD hi s = bGetSlotD hi0 s
  unwrPre : st.scanned = false → ∀ s : Slot, s.toNat < ns →
    st.writtenPreScan.getD s.toNat false = false → bGetSlotD hi s = bGetSlotD hi0 s
  sem : ∀ s : Slot, s.toNat < ns →
    BitSymValSem ns sIdx hi0 mem0 hmem0 (st.slots.getD s.toNat .unk) (bGetSlotD hi s)
  memInv :
    (st.stored = false → mem = mem0) ∧
    (st.stored = true → st.scanned = false ∧
      ∃ w dst op a res,
        st.width? = some w ∧ st.dstAddr? = some dst ∧ st.op? = some op ∧
        evalBitAddrD w dst hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some a ∧
        evalBitOpResD w op sIdx hi0 mem0 hmem0 = some res ∧
        ∃ hfit : a.toUSize.toNat + w.bytes ≤ mem0.size,
          mem = storeWidthBA w mem0 a.toUSize res hfit hmem0)
  scanInv :
    st.scanned = true → st.stored = false ∧ mem = mem0 ∧
      ∃ w pred arr arg fOff a v argVal,
        st.width? = some w ∧ st.dstAddr? = none ∧
        st.op? = some (.bitScan pred arr arg fOff) ∧
        evalBitAddrD w arr hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some a ∧
        evalInvD hi0 mem0 hmem0 arg = some argVal ∧
        (∃ hfit : a.toUSize.toNat + w.bytes ≤ mem0.size,
          v = loadWidthBA w mem0 a.toUSize hfit hmem0) ∧
        evalBitScanPred pred v argVal = false

@[expose] public def BitBodyOutcome (P : Prog) (ns : Nat) (fnEntry : Nat) (sIdx : Slot)
    (stopOff : Nat) (hi0 mem0 : ByteArray) (hmem0 : mem0.size < USize.size)
    (stEnd : BitSymState) (pc : USize) (hi mem : ByteArray) : Prop :=
  (∃ pc' hi' mem', pc'.toNat = fnEntry + stopOff ∧ BitSteps P pc hi mem pc' hi' mem' ∧
    BitSymInv ns sIdx hi0 mem0 hmem0 stEnd hi' mem') ∨
  (stEnd.scanned = true ∧ stEnd.stored = false ∧
    ∃ w pred arr arg fOff a v argVal pcF hiF,
      stEnd.width? = some w ∧ stEnd.op? = some (.bitScan pred arr arg fOff) ∧
      evalBitAddrD w arr hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some a ∧
      evalInvD hi0 mem0 hmem0 arg = some argVal ∧
      (∃ hfit : a.toUSize.toNat + w.bytes ≤ mem0.size,
        v = loadWidthBA w mem0 a.toUSize hfit hmem0) ∧
      evalBitScanPred pred v argVal = true ∧
      pcF.toNat = fnEntry + fOff ∧
      BitSteps P pc hi mem pcF hiF mem0 ∧
      hiF.size = hi0.size ∧
      ∀ s : Slot, s.toNat < ns → stEnd.writtenPreScan.getD s.toNat false = false →
        bGetSlotD hiF s = bGetSlotD hi0 s)

@[expose] public def BitTracePost (ns : Nat) (st st' : BitSymState) : Prop :=
  st'.slots.size = ns ∧ st'.written.size = ns ∧ st'.writtenPreScan.size = ns ∧
  (st'.stored = true → st'.scanned = false) ∧
  (st'.scanned = true → st'.stored = false ∧ st'.dstAddr? = none) ∧
  (∀ v, st.written.getD v false = true → st'.written.getD v false = true) ∧
  (∀ v, st.writtenPreScan.getD v false = true → st'.writtenPreScan.getD v false = true) ∧
  (∀ x, x ∈ st.elemLoads → x ∈ st'.elemLoads) ∧
  (∀ x, x ∈ st.invLoads → x ∈ st'.invLoads) ∧
  (st.stored = true → st'.stored = true ∧ st'.scanned = false ∧
    st'.width? = st.width? ∧ st'.dstAddr? = st.dstAddr? ∧ st'.op? = st.op?) ∧
  (st.scanned = true → st'.scanned = true ∧ st'.stored = false ∧
    st'.width? = st.width? ∧ st'.dstAddr? = none ∧ st'.op? = st.op? ∧
    st'.writtenPreScan = st.writtenPreScan)

public structure BitValProps (fn : FnInfo) (liveIn : Array (Array Bool))
    (hdr bodyOff exitOff : Nat) (sIdx : Slot) (lim : MemLim) (inclusive isRotated : Bool)
    (hCmp? : Option Slot) (st : BitSymState) (d : MemBitKernelDesc) : Prop where
  nsPos : 0 < fn.numSlots.toNat
  nsLe : fn.numSlots.toNat ≤ 65536
  widthSome : st.width? = some d.width
  widthNe1 : d.width ≠ .w1
  opSome : st.op? = some d.op
  dstEq : st.dstAddr? = d.dst?
  sIdxEq : d.sIdx = sIdx
  limEq : d.lim = lim
  inclEq : d.inclusive = inclusive
  hdrEq : d.headerOff = hdr
  bodyEq : d.bodyOff = bodyOff
  exitEq : d.exitOff = exitOff
  rotEq : d.isRotated = isRotated
  nextIdx : st.slots.getD sIdx.toNat .unk = .nextIdx sIdx d.idx32
  sIdxLt : sIdx.toNat < fn.numSlots.toNat
  hCmpOk : ∀ hc, hCmp? = some hc → hc ≠ sIdx ∧ hc.toNat < fn.numSlots.toNat ∧
    ∀ sL, lim = .slot sL → hc ≠ sL
  hdrLiveSz : (liveIn.getD hdr #[]).size = fn.numSlots.toNat
  exitLiveSz : (liveIn.getD exitOff #[]).size = fn.numSlots.toNat
  wrSz : st.written.size = fn.numSlots.toNat
  slotsSz : st.slots.size = fn.numSlots.toNat
  limInv : ∀ sL, lim = .slot sL →
    sL.toNat < fn.numSlots.toNat ∧ st.written.getD sL.toNat false = false
  dstInv : (∀ pred arr arg fOff, d.op = .bitScan pred arr arg fOff → d.dst? = none) ∧
    (∀ dst, d.dst? = some dst → bitAddrInvariant st.written fn.numSlots.toNat dst = true) ∧
    ((∀ pred arr arg fOff, d.op ≠ .bitScan pred arr arg fOff) → d.dst?.isSome = true)
  opInv : memBitOpInvariant st.written fn.numSlots.toNat d.op = true
  loadsCov : memBitLoadsCovered d.width d.dst? d.op st.elemLoads st.invLoads = true
  scanLive : ∀ pred arr arg fOff, d.op = .bitScan pred arr arg fOff →
    (liveIn.getD fOff #[]).size = fn.numSlots.toNat ∧
    st.writtenPreScan.getD sIdx.toNat false = false ∧
    ∀ v, v < fn.numSlots.toNat → (liveIn.getD fOff #[]).getD v false = true →
      st.writtenPreScan.getD v false = false ∧
      (v ≠ sIdx.toNat → st.written.getD v false = false)
  writtenDead : ∀ v, v < fn.numSlots.toNat → st.written.getD v false = true → v ≠ sIdx.toNat →
    (liveIn.getD hdr #[]).getD v false = false ∧ (liveIn.getD exitOff #[]).getD v false = false
  stOrSc : st.stored = true ∨ st.scanned = true

/-! ## 2. Concrete Step, Frame Slot, Slice Code & `MemWidth.bytes`/`USize` Fit Lemmas -/

public theorem bPc_add1_toNat {P : Prog} (hwf : Prog.wf P = true) {pc : USize}
    (hlt : pc.toNat + 1 < P.code.size) : (pc + 1).toNat = pc.toNat + 1 := by
  have hcode : P.code.size < 2 ^ 32 := by
    unfold Prog.wf at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf; exact hwf.1.1.1.2
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % 2 ^ System.Platform.numBits = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [USize.toNat_add, h1,
    Nat.mod_eq_of_lt (by change pc.toNat + 1 < 2 ^ System.Platform.numBits; omega)]

public theorem bSlotOk_of_lt {ns : Nat} {hi : ByteArray} (hns : ns * 8 ≤ hi.size)
    {s : Slot} (hs : s.toNat < ns) : Frame.SlotOk hi s := by unfold Frame.SlotOk; omega

public theorem bIte_eq {α : Type} {d : Slot} {a b : α} : (if d = d then a else b) = a := by simp

public theorem bIte_ne {α : Type} {s d : Slot} {a b : α} (h : s ≠ d) :
    (if s = d then a else b) = b := by simp [h]

public theorem bLd4_off_congr {mem : ByteArray} {x y : USize} {hsz : mem.size < USize.size}
    (hx : x.toNat + 3 < mem.size) (hy : y.toNat + 3 < mem.size) (heq : x = y) :
    ld4 mem x hx hsz = ld4 mem y hy hsz := by subst heq; rfl

public theorem bLd8_off_congr {mem : ByteArray} {x y : USize} {hsz : mem.size < USize.size}
    (hx : x.toNat + 7 < mem.size) (hy : y.toNat + 7 < mem.size) (heq : x = y) :
    ld8 mem x hx hsz = ld8 mem y hy hsz := by subst heq; rfl

public theorem bSt4_off_congr {mem : ByteArray} {x y : USize} {v : UInt64}
    {hsz : mem.size < USize.size} (hx : x.toNat + 3 < mem.size) (hy : y.toNat + 3 < mem.size)
    (heq : x = y) : st4 mem x v hx hsz = st4 mem y v hy hsz := by subst heq; rfl

public theorem bSt8_off_congr {mem : ByteArray} {x y : USize} {v : UInt64}
    {hsz : mem.size < USize.size} (hx : x.toNat + 7 < mem.size) (hy : y.toNat + 7 < mem.size)
    (heq : x = y) : st8 mem x v hx hsz = st8 mem y v hy hsz := by subst heq; rfl

private theorem stepBank_nonCallRet_bit {P : Prog} {c : BankCfg} {ins0 ins : Instr}
    (hmem : c.mem.size < USize.size) (hhi : c.hi.size < USize.size) (hbank : CallBankOk c.bank)
    (hins0 : VM.InstrSafe P c.toState ins0) (heq : ins0 = ins) (hcr : isCallOrRet ins = false) :
    stepBankAux P P.fns rfl P.callTables rfl P.fnStackBytes rfl P.roBase rfl
      c.pc c.hi c.mem c.bank hmem hhi hbank ins0 hins0 =
      BankOut.ofLoopOut c.bank (bVmStep0 P c.pc c.hi c.mem hmem hhi ins
        (instrSafe_nonCallRet_irrel hcr (heq ▸ hins0))) := by
  subst heq; unfold stepBankAux; simp only [hcr, ↓reduceDIte]
  rw [stepBankNonCall_eq_stepSafeAux P P.fns rfl c.pc c.hi c.mem hmem hhi _ hcr]

public theorem BitSteps.toPackedStepRel {P : Prog} {pc pc' : USize}
    {hi mem hi' mem' : ByteArray} (hl : BitSteps P pc hi mem pc' hi' mem')
    {bank : CallBank} (hbank : CallBankOk bank) :
    PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pc' hi' mem' bank) := by
  induction hl with
  | @one pc1 pc1' hi1 mem1 hi1' mem1' ins1 hpc hmem hhi hcode hcr hins hstep =>
    have hc : BankSafe P ⟨pc1, hi1, mem1, bank⟩ :=
      ⟨hpc, hmem, hhi, hbank, by rw [hcode]; exact instrSafe_nonCallRet_irrel hcr hins⟩
    refine .one hc _ ?_
    unfold stepBank
    rw [stepBank_nonCallRet_bit hc.hmem hc.hhi hc.hbank hc.hins hcode hcr, hstep]; rfl
  | trans _ _ ih1 ih2 => exact PackedStepRel.append ih1 ih2

private theorem stepSafe_bit_aux {P : Prog} {s : VM.State} {ins0 ins : Instr}
    (hmem : s.mem.size < USize.size) (hhi : s.hi.size < USize.size)
    (hins0 : VM.InstrSafe P s ins0) (heq : ins0 = ins) (hcr : isCallOrRet ins = false)
    {pc' : USize} {hi' mem' : ByteArray}
    (hstep : bVmStep0 P s.pc s.hi s.mem hmem hhi ins
      (instrSafe_nonCallRet_irrel hcr (heq ▸ hins0)) = .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
    (VM.stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩ hmem hhi
      (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins0 hins0).toStepOut =
      .next ⟨pc', hi', mem', s.stk, s.retCount⟩ := by
  subst heq
  obtain ⟨pc1, hi1, mem1, hA, hB⟩ := stepSafeAux_nonCallRet_next s.pc s.hi s.mem
    ⟨s.stk, [], s.retCount, 0⟩ ⟨[], [], 0, 0⟩ hmem hhi
    (fun _ hx => by cases hx) (fun _ hx => by cases hx) ins0 hcr hins0
    (instrSafe_nonCallRet_irrel hcr hins0)
  dsimp only [bVmStep0] at hstep; rw [hB] at hstep
  injection hstep with hp hh hm _; subst hp; subst hh; subst hm; rw [hA]

public theorem BitSteps.toVMSafeSteps {P : Prog} {pc pc' : USize}
    {hi mem hi' mem' : ByteArray} (hl : BitSteps P pc hi mem pc' hi' mem')
    (stk : List VM.SavedFrame) (rc : UInt16) :
    VMSafeSteps P ⟨pc, hi, mem, stk, rc⟩ ⟨pc', hi', mem', stk, rc⟩ := by
  induction hl with
  | @one pc1 pc1' hi1 mem1 hi1' mem1' ins1 hpc hmem hhi hcode hcr hins hstep =>
    have hs : VM.SafeStep P ⟨pc1, hi1, mem1, stk, rc⟩ :=
      ⟨hpc, hmem, hhi, by
        rw [show P.code.uget pc1 hpc = ins1 from hcode]; exact instrSafe_nonCallRet_irrel hcr hins⟩
    exact .one hs (stepSafe_bit_aux hs.hmem hs.hhi hs.hins hcode hcr hstep)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

public theorem bGetSlotD_eq {hi : ByteArray} {s : Slot}
    (hs : Frame.SlotOk hi s) (hhi : hi.size < USize.size) :
    bGetSlotD hi s = Frame.get hi s hs hhi := by
  have hs' : s.toNat * 8 + 7 < hi.size := hs
  unfold bGetSlotD; simp only [hs', hhi, and_self, ↓reduceDIte]

public theorem bGetSlotD_set {hi : ByteArray} {d s : Slot} {v : UInt64}
    (hd : Frame.SlotOk hi d) (hhi : hi.size < USize.size) :
    bGetSlotD (Frame.set hi d v hd hhi) s = if s = d then v else bGetSlotD hi s := by
  have hsz := Frame.set_size hi d v hd hhi
  have hhi' : (Frame.set hi d v hd hhi).size < USize.size := hsz ▸ hhi
  by_cases heq : s = d
  · subst heq
    have hs' : Frame.SlotOk (Frame.set hi s v hd hhi) s := by
      unfold Frame.SlotOk; rw [hsz]; exact hd
    rw [bGetSlotD_eq hs' hhi', Frame.get_set_same]; simp
  · simp only [heq, ↓reduceIte]; by_cases hs : s.toNat * 8 + 7 < hi.size
    · have hs' : Frame.SlotOk (Frame.set hi d v hd hhi) s := by
        unfold Frame.SlotOk; rw [hsz]; exact hs
      rw [bGetSlotD_eq hs' hhi', bGetSlotD_eq hs hhi,
        Frame.get_set_other hi d s v (Ne.symm heq) hd hs hhi]
    · have hs' : ¬ s.toNat * 8 + 7 < (Frame.set hi d v hd hhi).size := by rw [hsz]; exact hs
      unfold bGetSlotD; simp only [hs, hs', false_and, ↓reduceDIte]

private theorem bCode_at {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {ins : Instr}
    (hk : slice[k]? = some ins) :
    ∃ hlt : fn.entry.toNat + k < P.code.size, P.code[fn.entry.toNat + k]'hlt = ins := by
  subst hslice
  have hsz : (extractSlice P.code fn).size = fn.codeLen.toNat := extractSlice_size P.code fn
  have hkLt : k < (extractSlice P.code fn).size :=
    Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at hk
  have hlt : fn.entry.toNat + k < P.code.size := by omega
  refine ⟨hlt, ?_⟩
  rw [Array.getElem?_eq_getElem hkLt] at hk
  have hget := Option.some.inj hk
  rw [← hget, extractSlice_get (by omega)]
  simp [Array.getD, hlt]

public theorem bCode_at_pc {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {ins : Instr} {pc : USize}
    (hk : slice[k]? = some ins) (hpc : pc.toNat = fn.entry.toNat + k) :
    ∃ hlt : pc.toNat < P.code.size, P.code[pc.toNat]'hlt = ins := by
  obtain ⟨hlt, hc⟩ := bCode_at hbound hslice hk
  refine ⟨hpc ▸ hlt, ?_⟩
  have hcongr : ∀ {a b : Nat} (ha : a < P.code.size) (hb : b < P.code.size),
      a = b → P.code[a]'ha = P.code[b]'hb := fun _ _ e => by subst e; rfl
  exact (hcongr (hpc ▸ hlt) hlt hpc).trans hc

public theorem bVmEvalCmp_ult_ule {o : CmpCode} (ho : o = 2 ∨ o = 3) (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp o sh a b = (loopCond (o == 3) a b).toUInt64 := by
  rcases ho with rfl | rfl
  · unfold VM.vmEvalCmp loopCond
    simp only [show ¬ ((2 : UInt8) < 2) by decide, show (2 : UInt8) < 6 by decide,
      show ((2 : UInt8) == 3) = false by decide,
      show (((2 : UInt8) - 2 == 1) || ((2 : UInt8) - 2 == 2)) = false by decide,
      show ((2 : UInt8) &&& 1).toUInt64 = 0 by decide, Bool.false_eq_true, ↓reduceIte]
    by_cases h : a < b <;> simp [h] <;> decide
  · unfold VM.vmEvalCmp loopCond
    simp only [show ¬ ((3 : UInt8) < 2) by decide, show (3 : UInt8) < 6 by decide,
      show ((3 : UInt8) == 3) = true by decide,
      show (((3 : UInt8) - 2 == 1) || ((3 : UInt8) - 2 == 2)) = true by decide,
      show ((3 : UInt8) &&& 1).toUInt64 = 1 by decide, ↓reduceIte]
    by_cases h : b < a
    · have hn : ¬ (a ≤ b) := by
        rw [UInt64.lt_iff_toNat_lt] at h; rw [UInt64.le_iff_toNat_le]; omega
      simp [h, hn]; decide
    · have hl : a ≤ b := by
        rw [UInt64.lt_iff_toNat_lt] at h; rw [UInt64.le_iff_toNat_le]; omega
      simp [h, hl]; decide

/-! ## 3. `InvExpr` & `BitAddrSpec` Slot Agreement / Load-8 Lemmas -/

public theorem evalInvExpr_slots_agree {g1 g2 : Slot → Option UInt64} {mem : ByteArray}
    {hmem : mem.size < USize.size} {e : InvExpr} {P : Slot → Prop}
    (he : InvSlotsP P e) (hag : ∀ s, P s → g1 s = g2 s) :
    evalInvExpr g1 mem hmem e = evalInvExpr g2 mem hmem e := by
  induction e with
  | slot s => exact hag s he
  | const _ => rfl
  | mulI e imm mask ih => dsimp only [evalInvExpr]; rw [ih he]
  | subI e imm mask ih => dsimp only [evalInvExpr]; rw [ih he]
  | addI e imm mask ih => dsimp only [evalInvExpr]; rw [ih he]
  | load8 sPtr disp => dsimp only [evalInvExpr]; rw [hag sPtr he]

public theorem invExprDisjRange_slots_agree {g1 g2 : Slot → Option UInt64}
    {dstStart byteLen : UInt64} {e : InvExpr} {P : Slot → Prop}
    (he : InvSlotsP P e) (hag : ∀ s, P s → g1 s = g2 s) :
    invExprDisjRange g1 dstStart byteLen e = invExprDisjRange g2 dstStart byteLen e := by
  induction e with
  | slot _ | const _ => rfl
  | mulI e _ _ ih => dsimp only [invExprDisjRange]; exact ih he
  | subI e _ _ ih => dsimp only [invExprDisjRange]; exact ih he
  | addI e _ _ ih => dsimp only [invExprDisjRange]; exact ih he
  | load8 sPtr disp => dsimp only [invExprDisjRange]; rw [hag sPtr he]

public theorem invExprInvariant_to_slots {written : Array Bool} {ns : Nat} {e : InvExpr}
    (h : invExprInvariant written ns e = true) :
    InvSlotsP (fun s => s.toNat < ns ∧ written.getD s.toNat false = false) e := by
  induction e with
  | slot s =>
    dsimp only [invExprInvariant] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h; exact h
  | const _ => trivial
  | mulI _ _ _ ih | subI _ _ _ ih | addI _ _ _ ih => exact ih h
  | load8 sPtr _ =>
    dsimp only [invExprInvariant] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h; exact h

public theorem bitAddrInvariant_to_slots {written : Array Bool} {ns : Nat} {a : BitAddrSpec}
    (h : bitAddrInvariant written ns a = true) :
    AddrSlotsP (fun s => s.toNat < ns ∧ written.getD s.toNat false = false) a := by
  dsimp only [bitAddrInvariant] at h; simp only [Bool.and_eq_true] at h
  refine ⟨invExprInvariant_to_slots h.1, fun e he => ?_⟩
  rw [he] at h; exact invExprInvariant_to_slots h.2

private theorem invExprSlotsLive_to_slots {row : Array Bool} {e : InvExpr}
    (h : invExprSlotsLive row e = true) :
    InvSlotsP (fun s => row.getD s.toNat false = true) e := by
  induction e with
  | slot s => exact h
  | const _ => trivial
  | mulI _ _ _ ih | subI _ _ _ ih | addI _ _ _ ih => exact ih h
  | load8 sPtr _ => exact h

private theorem bitAddrSlotsLive_to_slots {row : Array Bool} {a : BitAddrSpec}
    (h : bitAddrSlotsLive row a = true) :
    AddrSlotsP (fun s => row.getD s.toNat false = true) a := by
  dsimp only [bitAddrSlotsLive] at h; simp only [Bool.and_eq_true] at h
  refine ⟨invExprSlotsLive_to_slots h.1, fun e he => ?_⟩
  rw [he] at h; exact invExprSlotsLive_to_slots h.2

public theorem invSlotsP_mono {P Q : Slot → Prop} {e : InvExpr}
    (h : ∀ s, P s → Q s) (hp : InvSlotsP P e) : InvSlotsP Q e := by
  induction e with
  | slot s => exact h s hp
  | const _ => trivial
  | mulI _ _ _ ih | subI _ _ _ ih | addI _ _ _ ih => exact ih hp
  | load8 sPtr _ => exact h sPtr hp

public theorem addrSlotsP_mono {P Q : Slot → Prop} {a : BitAddrSpec}
    (h : ∀ s, P s → Q s) (hp : AddrSlotsP P a) : AddrSlotsP Q a :=
  ⟨invSlotsP_mono h hp.1, fun e he => invSlotsP_mono h (hp.2 e he)⟩

public theorem invExprHasLoad8_eval_isSome {g : Slot → Option UInt64} {mem : ByteArray}
    {hmem : mem.size < USize.size} {sPtr : Slot} {disp : UInt64} {e : InvExpr}
    (hhas : invExprHasLoad8 sPtr disp e = true)
    (heval : (evalInvExpr g mem hmem e).isSome = true) :
    (evalInvExpr g mem hmem (.load8 sPtr disp)).isSome = true := by
  induction e with
  | slot _ | const _ => dsimp only [invExprHasLoad8] at hhas; cases hhas
  | mulI e _ _ ih | subI e _ _ ih | addI e _ _ ih =>
    dsimp only [invExprHasLoad8] at hhas
    dsimp only [evalInvExpr] at heval
    cases h1 : evalInvExpr g mem hmem e with
    | none => rw [h1] at heval; cases heval
    | some _ => exact ih hhas (by rw [h1]; rfl)
  | load8 p d =>
    dsimp only [invExprHasLoad8] at hhas
    simp only [Bool.and_eq_true, beq_iff_eq] at hhas
    obtain ⟨rfl, rfl⟩ := hhas; exact heval

public theorem bitAddrHasLoad8_eval_isSome {g : Slot → Option UInt64} {mem : ByteArray}
    {hmem : mem.size < USize.size} {sPtr : Slot} {disp : UInt64} {addr : BitAddrSpec}
    (hhas : bitAddrHasLoad8 sPtr disp addr = true)
    (heval : (evalBitAddrSpec? g mem hmem addr).isSome = true) :
    (evalInvExpr g mem hmem (.load8 sPtr disp)).isSome = true := by
  dsimp only [bitAddrHasLoad8] at hhas
  simp only [Bool.or_eq_true] at hhas
  dsimp only [evalBitAddrSpec?] at heval
  cases hb : evalInvExpr g mem hmem addr.base with
  | none => rw [hb] at heval; cases heval
  | some _ =>
    rcases hhas with h1 | h2
    · exact invExprHasLoad8_eval_isSome h1 (by rw [hb]; rfl)
    · cases ho : addr.off? with
      | none => rw [ho] at h2; cases h2
      | some eO =>
        rw [ho] at h2 heval; rw [hb] at heval; dsimp only at heval
        cases heo : evalInvExpr g mem hmem eO with
        | none => rw [heo] at heval; cases heval
        | some _ => exact invExprHasLoad8_eval_isSome h2 (by rw [heo]; rfl)

public theorem evalInvExpr_load8_fit {g : Slot → Option UInt64} {mem : ByteArray}
    {hmem : mem.size < USize.size} {sPtr : Slot} {disp v : UInt64}
    (h : evalInvExpr g mem hmem (.load8 sPtr disp) = some v) :
    ∃ b, g sPtr = some b ∧
      ∃ hfit : (b + disp).toUSize.toNat + 7 < mem.size,
        v = ld8 mem (b + disp).toUSize hfit hmem := by
  dsimp only [evalInvExpr] at h
  cases hg : g sPtr with
  | none => rw [hg] at h; cases h
  | some b =>
    rw [hg] at h; dsimp only at h
    by_cases h1 : (b ≤ mem.size.toUInt64 && disp ≤ mem.size.toUInt64 - b) = true
    · simp only [h1, ↓reduceDIte] at h
      by_cases h2 : 8 ≤ mem.size.toUInt64 - (b + disp)
      · simp only [h2, ↓reduceDIte] at h
        injection h with hv
        exact ⟨b, rfl, _, hv.symm⟩
      · simp only [h2, ↓reduceDIte] at h; cases h
    · simp only [h1, Bool.false_eq_true, ↓reduceDIte] at h; cases h

/-! ## 4. Initial Symbolic Invariant, Trace & Register-Step Preservation -/

public theorem bitSymVal_lt_ns {a : Array BitSymVal} {s : Slot}
    (hne : a.getD s.toNat .unk ≠ .unk) : s.toNat < a.size :=
  Nat.lt_of_not_ge fun h => hne (by simp [Array.getD, show ¬ s.toNat < a.size by omega])

private theorem bitOfFn_init_getD (ns v : Nat) :
    (Array.ofFn (n := ns) fun s => BitSymVal.inv (.slot (UInt16.ofNat s.val))).getD v .unk =
      if v < ns then .inv (.slot (UInt16.ofNat v)) else .unk := by
  by_cases hv : v < ns <;> simp [Array.getD, Array.size_ofFn, hv]

public theorem initBitSymState_inv {ns : Nat} {sIdx : Slot} {hCmp? : Option Slot}
    {hi0 hi mem0 : ByteArray} (hnsLe : ns ≤ 65536) (hhiSz : hi.size = hi0.size)
    (hmem0 : mem0.size < USize.size)
    (hagree : ∀ s : Slot, s.toNat < ns → hCmp? ≠ some s → bGetSlotD hi s = bGetSlotD hi0 s) :
    BitSymInv ns sIdx hi0 mem0 hmem0 (initBitSymState ns hCmp?) hi mem0 := by
  have hbase : ∀ (s : Slot), s.toNat < ns → UInt16.ofNat s.toNat = s := fun s hs =>
    UInt16.toNat.inj (by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
  have hofSz : (Array.ofFn (n := ns) fun s =>
      BitSymVal.inv (.slot (UInt16.ofNat s.val))).size = ns := Array.size_ofFn
  have hrepSz : (Array.replicate ns false).size = ns := Array.size_replicate
  have hplain : (∀ s : Slot, s.toNat < ns → bGetSlotD hi s = bGetSlotD hi0 s) →
      BitSymInv ns sIdx hi0 mem0 hmem0 (initBitSymState ns none) hi mem0 := fun hag =>
    ⟨hofSz, hrepSz, hrepSz, hhiSz, rfl,
     fun s hs _ => hag s hs, fun _ s hs _ => hag s hs,
     fun s hs => by
       dsimp only [initBitSymState]; rw [bitOfFn_init_getD]
       simp only [hs, ↓reduceIte, hbase s hs]
       exact ⟨hs, by dsimp only [evalInvD, evalInvExpr, getSlotOptD]; rw [hag s hs]⟩,
     ⟨fun _ => rfl, fun h => by cases h⟩, fun h => by cases h⟩
  cases hCmp? with
  | none => exact hplain fun s hs => hagree s hs (by simp)
  | some hcp =>
    dsimp only [initBitSymState]; by_cases hlt : hcp.toNat < ns
    · simp only [hlt, ↓reduceIte]
      have hszS : ((Array.ofFn (n := ns) fun s =>
          BitSymVal.inv (.slot (UInt16.ofNat s.val))).set! hcp.toNat .unk).size = ns := by
        simp [Array.set!, Array.setIfInBounds, Array.size_set, hofSz, hlt]
      have hszW : ((Array.replicate ns false).set! hcp.toNat true).size = ns := by
        simp [Array.set!, Array.setIfInBounds, Array.size_set, hrepSz, hlt]
      have hunwr : ∀ s : Slot, s.toNat < ns →
          ((Array.replicate ns false).set! hcp.toNat true).getD s.toNat false = false →
          bGetSlotD hi s = bGetSlotD hi0 s := fun s hs hu => by
        rw [array_getD_setBang _ _ _ _ _ (by omega)] at hu
        have hne : s ≠ hcp := fun h => by subst h; simp at hu
        exact hagree s hs (fun h => hne (Option.some.inj h).symm)
      refine ⟨hszS, hszW, hszW, hhiSz, rfl, hunwr, fun _ => hunwr, fun s hs => ?_,
        ⟨fun _ => rfl, fun h => by cases h⟩, fun h => by cases h⟩
      rw [array_getD_setBang _ _ _ _ _ (by omega)]
      by_cases heq : s.toNat = hcp.toNat
      · rw [ite_eq_left heq]; trivial
      simp only [heq, ↓reduceIte]; rw [bitOfFn_init_getD]; simp only [hs, ↓reduceIte, hbase s hs]
      have hag := hagree s hs (fun h => heq (congrArg UInt16.toNat (Option.some.inj h)).symm)
      exact ⟨hs, by dsimp only [evalInvD, evalInvExpr, getSlotOptD]; rw [hag]⟩
    · simp only [hlt, ↓reduceIte]
      exact hplain fun s hs => hagree s hs (fun h => hlt (by cases h; exact hs))

public theorem stepBitSym_trace {fnEntry sliceSize ns : Nat} {sIdx : Slot}
    {st st' : BitSymState} {ins : Instr}
    (hsz : st.slots.size = ns ∧ st.written.size = ns ∧ st.writtenPreScan.size = ns)
    (hinvFlag : st.stored = true → st.scanned = false)
    (hinvFlag2 : st.scanned = true → st.stored = false ∧ st.dstAddr? = none)
    (hstep : stepBitSym fnEntry sliceSize sIdx st ins = some st') :
    BitTracePost ns st st' := by
  have hSet : ∀ {d : Slot} {v : BitSymVal} {eL iL},
      (∀ x, x ∈ st.elemLoads → x ∈ eL) → (∀ x, x ∈ st.invLoads → x ∈ iL) →
      BitSymState.setSlot { st with elemLoads := eL, invLoads := iL } d v = some st' →
      BitTracePost ns st st' := fun {d v eL iL} heL hiL hset => by
    obtain ⟨_, h1, h2, h3, hst, hsc, hel, hil, hw, hda, hop, _, hgW, hgP⟩ :=
      bitSetSlot_props (st := { st with elemLoads := eL, invLoads := iL }) hsz hset
    refine ⟨h1, h2, h3,
      fun ht => hsc.trans (hinvFlag (hst.symm.trans ht)),
      fun ht => by
        have ⟨hsf, hdn⟩ := hinvFlag2 (hsc.symm.trans ht)
        exact ⟨hst.trans hsf, hda.trans hdn⟩,
      fun u hu => by
        rw [hgW]; by_cases hdu : u = d.toNat <;> simp only [hdu, ↓reduceIte] <;> exact hu,
      fun u hu => by
        rw [hgP]; cases st.scanned <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · by_cases hdu : u = d.toNat <;> simp only [hdu, ↓reduceIte] <;> exact hu
        · exact hu,
      fun x hx => hel ▸ heL x hx,
      fun x hx => hil ▸ hiL x hx,
      fun ht => ⟨hst.trans ht, hsc.trans (hinvFlag ht), hw, hda, hop⟩,
      fun ht => by
        have ⟨hsf, hdn⟩ := hinvFlag2 ht
        refine ⟨hsc.trans ht, hst.trans hsf, hw, hda.trans hdn, hop, ?_⟩
        apply Array.ext (by rw [h3, hsz.2.2])
        intro j hj1 hj2
        have hgj := hgP j
        simp only [ht, ↓reduceIte, Array.getD, hj1, hj2, ↓reduceDIte] at hgj
        exact hgj⟩
  have hSet0 : ∀ {d : Slot} {v : BitSymVal}, st.setSlot d v = some st' → BitTracePost ns st st' :=
    fun h => hSet (fun _ h => h) (fun _ h => h) h
  have hIfSet0 : ∀ {c : Prop} [Decidable c] {d : Slot} {v : BitSymVal},
      (if c then st.setSlot d v else none) = some st' → BitTracePost ns st st' :=
    fun {c _ _ _} h => by
      by_cases hc : c
      · rw [ite_eq_left hc] at h; exact hSet0 h
      · rw [ite_eq_right hc] at h; cases h
  have hStore : ∀ {w dstIdx dstAddr vSlot},
      stepBitStore sIdx st w dstIdx dstAddr vSlot = some st' → BitTracePost ns st st' :=
    fun {w dstIdx dstAddr vSlot} hst => by
      dsimp only [stepBitStore] at hst
      by_cases hc : (st.stored || st.scanned || dstIdx != sIdx) = true
      · rw [ite_eq_left hc] at hst; cases hst
      · rw [ite_eq_right hc] at hst
        have hstF : st.stored = false := by cases h : st.stored <;> simp_all
        have hscF : st.scanned = false := by cases h : st.scanned <;> simp_all
        have hMk : ∀ (op : MemBitOp),
            some ({ st with
              stored := true, width? := some w,
              dstAddr? := some dstAddr, op? := some op } : BitSymState) = some st' →
            BitTracePost ns st st' := fun op hm => by
          injection hm with hEq; subst hEq
          exact ⟨hsz.1, hsz.2.1, hsz.2.2, fun _ => hscF, fun h => absurd h (by simp [hscF]),
            fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
            fun h => absurd h (by simp [hstF]), fun h => absurd h (by simp [hscF])⟩
        cases hv : st.slots.getD vSlot.toNat .unk with
        | loaded w' src =>
          rw [hv] at hst; dsimp only at hst
          by_cases hw : (w' == w) = true
          · rw [ite_eq_left hw] at hst; exact hMk _ hst
          · rw [ite_eq_right hw] at hst; cases hst
        | bitUnaryVal w' op src mask =>
          rw [hv] at hst; dsimp only at hst
          by_cases hw : (w' == w) = true
          · rw [ite_eq_left hw] at hst; exact hMk _ hst
          · rw [ite_eq_right hw] at hst; cases hst
        | bitBinaryVal w' op srcA srcB =>
          rw [hv] at hst; dsimp only at hst
          by_cases hw : (w' == w) = true
          · rw [ite_eq_left hw] at hst; exact hMk _ hst
          · rw [ite_eq_right hw] at hst; cases hst
        | _ => rw [hv] at hst; cases hst
  have hScan : ∀ {w pred arr arg tgtPc},
      stepBitScanBranch fnEntry sliceSize st w pred arr arg tgtPc = some st' →
      BitTracePost ns st st' := fun {w pred arr arg tgtPc} hsc => by
    dsimp only [stepBitScanBranch] at hsc
    by_cases hc : (st.stored || st.scanned || tgtPc.toNat < fnEntry) = true
    · rw [ite_eq_left hc] at hsc; cases hsc
    · rw [ite_eq_right hc] at hsc
      have hstF : st.stored = false := by cases h : st.stored <;> simp_all
      have hscF : st.scanned = false := by cases h : st.scanned <;> simp_all
      by_cases hlt : tgtPc.toNat - fnEntry < sliceSize
      · rw [ite_eq_left hlt] at hsc
        injection hsc with hEq; subst hEq
        exact ⟨hsz.1, hsz.2.1, hsz.2.2, fun h => absurd h (by simp [hstF]), fun _ => ⟨hstF, rfl⟩,
          fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
          fun h => absurd h (by simp [hstF]), fun h => absurd h (by simp [hscF])⟩
      · rw [ite_eq_right hlt] at hsc; cases hsc
  have hBin : ∀ {bop d a b}, stepBitBinOp bop st d a b = some st' → BitTracePost ns st st' := by
    intro bop d a b hb; dsimp only [stepBitBinOp] at hb
    by_cases hc : (st.stored || st.scanned) = true
    · rw [ite_eq_left hc] at hb; cases hb
    · rw [ite_eq_right hc] at hb
      cases ha : st.slots.getD a.toNat .unk <;> cases hbv : st.slots.getD b.toNat .unk <;>
        rw [ha, hbv] at hb <;> dsimp only at hb <;>
        first | exact hSet0 hb | exact hIfSet0 hb | cases hb
  have hImm : ∀ {bop d a imm}, stepBitImmOp bop st d a imm = some st' → BitTracePost ns st st' := by
    intro bop d a imm hb; dsimp only [stepBitImmOp] at hb
    by_cases hc : (st.stored || st.scanned) = true
    · rw [ite_eq_left hc] at hb; cases hb
    · rw [ite_eq_right hc] at hb
      cases ha : st.slots.getD a.toNat .unk <;> rw [ha] at hb <;> dsimp only at hb <;>
        first | exact hSet0 hb | cases hb
  cases ins with
  | mov d a | zext d a => dsimp only [stepBitSym] at hstep; exact hIfSet0 hstep
  | movI d imm => dsimp only [stepBitSym] at hstep; exact hSet0 hstep
  | trunc d a mask =>
    dsimp only [stepBitSym] at hstep
    cases ha : st.slots.getD a.toNat .unk with
    | loaded _ _ | bitBinaryVal _ _ _ _ =>
      rw [ha] at hstep; dsimp only at hstep; exact hIfSet0 hstep
    | bitUnaryVal w _ _ _ =>
      rw [ha] at hstep
      cases w <;> dsimp only at hstep <;> first | exact hIfSet0 hstep | cases hstep
    | _ => rw [ha] at hstep; cases hstep
  | shlI d a amt mask =>
    dsimp only [stepBitSym] at hstep
    by_cases hm : (mask == 0xffffffffffffffff) = true
    · rw [ite_eq_left hm] at hstep
      cases hw : (if amt == 2 then some MemWidth.w4 else if amt == 3 then some .w8 else none) with
      | none => rw [hw] at hstep; cases hstep
      | some w =>
        rw [hw] at hstep; dsimp only at hstep
        cases ha : st.slots.getD a.toNat .unk with
        | inv e =>
          rw [ha] at hstep
          cases e <;> dsimp only at hstep <;> first | exact hIfSet0 hstep | cases hstep
        | offIdx _ _ _ => rw [ha] at hstep; dsimp only at hstep; exact hSet0 hstep
        | _ => rw [ha] at hstep; cases hstep
    · rw [ite_eq_right hm] at hstep; cases hstep
  | mulI d a imm mask =>
    dsimp only [stepBitSym] at hstep
    by_cases hm : (mask == 0xffffffffffffffff && (imm == 4 || imm == 8)) = true
    · rw [ite_eq_left hm] at hstep
      cases ha : st.slots.getD a.toNat .unk with
      | inv e =>
        rw [ha] at hstep
        cases e with
        | slot idx =>
          dsimp only at hstep
          by_cases hidx : (idx == sIdx) = true
          · rw [ite_eq_left hidx] at hstep; exact hSet0 hstep
          · rw [ite_eq_right hidx] at hstep; exact hSet0 hstep
        | _ => dsimp only at hstep; exact hSet0 hstep
      | offIdx _ _ _ => rw [ha] at hstep; dsimp only at hstep; exact hSet0 hstep
      | _ => rw [ha] at hstep; cases hstep
    · rw [ite_eq_right hm] at hstep
      cases ha : st.slots.getD a.toNat .unk with
      | inv e =>
        rw [ha] at hstep
        cases e with
        | slot _ => dsimp only at hstep; exact hIfSet0 hstep
        | _ => dsimp only at hstep; exact hSet0 hstep
      | _ => rw [ha] at hstep; cases hstep
  | subI d a imm mask =>
    dsimp only [stepBitSym] at hstep
    cases ha : st.slots.getD a.toNat .unk with
    | inv e =>
      rw [ha] at hstep
      cases e with
      | slot _ => dsimp only at hstep; exact hIfSet0 hstep
      | _ => dsimp only at hstep; exact hSet0 hstep
    | _ => rw [ha] at hstep; cases hstep
  | addM d a b mask =>
    dsimp only [stepBitSym] at hstep
    by_cases hm : (mask == 0xffffffffffffffff) = true
    · rw [ite_eq_left hm] at hstep
      cases ha : st.slots.getD a.toNat .unk <;> cases hbv : st.slots.getD b.toNat .unk <;>
        rw [ha, hbv] at hstep
      case inv.byteOff => dsimp only at hstep; exact hSet0 hstep
      case byteOff.inv => dsimp only at hstep; exact hSet0 hstep
      case inv.inv eA eB =>
        cases eA <;> cases eB <;> dsimp only at hstep <;> first | exact hIfSet0 hstep | cases hstep
      all_goals cases hstep
    · rw [ite_eq_right hm] at hstep
      by_cases hm32 : (mask == 0xffffffff) = true
      · rw [ite_eq_left hm32] at hstep
        cases ha : st.slots.getD a.toNat .unk <;> cases hbv : st.slots.getD b.toNat .unk <;>
          rw [ha, hbv] at hstep
        case inv.inv eA eB =>
          cases eA <;> cases eB <;> dsimp only at hstep <;>
            first | exact hIfSet0 hstep | cases hstep
        all_goals cases hstep
      · rw [ite_eq_right hm32] at hstep; cases hstep
  | addI d a imm mask =>
    dsimp only [stepBitSym] at hstep
    by_cases h1 : (imm == 1 && (mask == 0xffffffffffffffff || mask == 0xffffffff)) = true
    · rw [ite_eq_left h1] at hstep
      cases ha : st.slots.getD a.toNat .unk with
      | inv e =>
        rw [ha] at hstep
        cases e with
        | slot idx =>
          dsimp only at hstep
          by_cases hidx : (idx == sIdx) = true
          · rw [ite_eq_left hidx] at hstep; exact hSet0 hstep
          · rw [ite_eq_right hidx] at hstep; exact hSet0 hstep
        | _ => dsimp only at hstep; exact hSet0 hstep
      | _ => rw [ha] at hstep; cases hstep
    · rw [ite_eq_right h1] at hstep
      by_cases hm : (mask == 0xffffffffffffffff) = true
      · rw [ite_eq_left hm] at hstep
        cases ha : st.slots.getD a.toNat .unk with
        | ptrAddr _ _ _ => rw [ha] at hstep; dsimp only at hstep; exact hSet0 hstep
        | inv e =>
          rw [ha] at hstep
          cases e with
          | slot _ => dsimp only at hstep; exact hIfSet0 hstep
          | _ => dsimp only at hstep; exact hSet0 hstep
        | _ => rw [ha] at hstep; cases hstep
      · rw [ite_eq_right hm] at hstep
        cases ha : st.slots.getD a.toNat .unk with
        | inv e =>
          rw [ha] at hstep
          cases e with
          | slot _ => dsimp only at hstep; exact hIfSet0 hstep
          | _ => dsimp only at hstep; exact hSet0 hstep
        | _ => rw [ha] at hstep; cases hstep
  | and _ _ _ | or _ _ _ | xor _ _ _ => dsimp only [stepBitSym] at hstep; exact hBin hstep
  | andI _ _ _ | orI _ _ _ | xorI _ _ _ => dsimp only [stepBitSym] at hstep; exact hImm hstep
  | ld4 d a mask =>
    dsimp only [stepBitSym] at hstep
    by_cases hc : (!st.stored && !st.scanned && mask == 0xffffffff) = true
    · rw [ite_eq_left hc] at hstep
      cases hr : resolveBitPtr? .w4 (st.slots.getD a.toNat .unk) with
      | none => rw [hr] at hstep; cases hstep
      | some p =>
        rw [hr] at hstep; dsimp only at hstep
        by_cases hidx : (p.1 == sIdx) = true
        · rw [ite_eq_left hidx] at hstep
          exact hSet (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ h => h) hstep
        · rw [ite_eq_right hidx] at hstep; cases hstep
    · rw [ite_eq_right hc] at hstep; cases hstep
  | ld8 d a mask =>
    dsimp only [stepBitSym] at hstep
    by_cases hc : (!st.stored && !st.scanned && mask == 0xffffffffffffffff) = true
    · rw [ite_eq_left hc] at hstep
      cases hr : resolveBitPtr? .w8 (st.slots.getD a.toNat .unk) with
      | some p =>
        rw [hr] at hstep; dsimp only at hstep
        by_cases hidx : (p.1 == sIdx) = true
        · rw [ite_eq_left hidx] at hstep
          exact hSet (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ h => h) hstep
        · rw [ite_eq_right hidx] at hstep; cases hstep
      | none =>
        rw [hr] at hstep; dsimp only at hstep
        cases ha : st.slots.getD a.toNat .unk with
        | inv e =>
          rw [ha] at hstep
          cases e with
          | slot sPtr =>
            dsimp only at hstep
            by_cases hne : (sPtr != sIdx) = true
            · rw [ite_eq_left hne] at hstep
              exact hSet (fun _ h => h) (fun _ hx => List.mem_cons_of_mem _ hx) hstep
            · rw [ite_eq_right hne] at hstep; cases hstep
          | _ => dsimp only at hstep; cases hstep
        | _ => rw [ha] at hstep; cases hstep
    · rw [ite_eq_right hc] at hstep; cases hstep
  | ld4x d b i disp mask =>
    dsimp only [stepBitSym] at hstep
    by_cases hc : (!st.stored && !st.scanned && mask == 0xffffffff) = true
    · rw [ite_eq_left hc] at hstep
      cases hr : resolveBitIndexed4? st b i disp with
      | none => rw [hr] at hstep; cases hstep
      | some p =>
        rw [hr] at hstep; dsimp only at hstep
        by_cases hidx : (p.1 == sIdx) = true
        · rw [ite_eq_left hidx] at hstep
          exact hSet (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ h => h) hstep
        · rw [ite_eq_right hidx] at hstep; cases hstep
    · rw [ite_eq_right hc] at hstep; cases hstep
  | ld8d d b disp mask =>
    dsimp only [stepBitSym] at hstep
    by_cases hc : (!st.stored && !st.scanned && mask == 0xffffffffffffffff) = true
    · rw [ite_eq_left hc] at hstep
      cases hr : resolveBitPtr? .w8 (st.slots.getD b.toNat .unk) with
      | some p =>
        rw [hr] at hstep; dsimp only at hstep
        by_cases hidx : (p.1 == sIdx) = true
        · rw [ite_eq_left hidx] at hstep
          exact hSet (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ h => h) hstep
        · rw [ite_eq_right hidx] at hstep; cases hstep
      | none =>
        rw [hr] at hstep; dsimp only at hstep
        cases hb : st.slots.getD b.toNat .unk with
        | inv e =>
          rw [hb] at hstep
          cases e with
          | slot sPtr =>
            dsimp only at hstep
            by_cases hne : (sPtr != sIdx) = true
            · rw [ite_eq_left hne] at hstep
              exact hSet (fun _ h => h) (fun _ hx => List.mem_cons_of_mem _ hx) hstep
            · rw [ite_eq_right hne] at hstep; cases hstep
          | _ => dsimp only at hstep; cases hstep
        | _ => rw [hb] at hstep; cases hstep
    · rw [ite_eq_right hc] at hstep; cases hstep
  | st4 v a =>
    dsimp only [stepBitSym] at hstep
    cases hr : resolveBitPtr? .w4 (st.slots.getD a.toNat .unk) with
    | none => rw [hr] at hstep; cases hstep
    | some p => rw [hr] at hstep; dsimp only at hstep; exact hStore hstep
  | st8 v a =>
    dsimp only [stepBitSym] at hstep
    cases hr : resolveBitPtr? .w8 (st.slots.getD a.toNat .unk) with
    | none => rw [hr] at hstep; cases hstep
    | some p => rw [hr] at hstep; dsimp only at hstep; exact hStore hstep
  | st4x v b i disp =>
    dsimp only [stepBitSym] at hstep
    cases hr : resolveBitIndexed4? st b i disp with
    | none => rw [hr] at hstep; cases hstep
    | some p => rw [hr] at hstep; dsimp only at hstep; exact hStore hstep
  | st8d v b disp =>
    dsimp only [stepBitSym] at hstep
    cases hr : resolveBitPtr? .w8 (st.slots.getD b.toNat .unk) with
    | none => rw [hr] at hstep; cases hstep
    | some p => rw [hr] at hstep; dsimp only at hstep; exact hStore hstep
  | jneI a imm tgtPc =>
    rcases imm with ⟨⟨⟨v, hv⟩⟩⟩
    cases v with
    | zero =>
      change (match st.slots.getD a.toNat .unk with
        | .bitUnaryVal w .and arr mask =>
          stepBitScanBranch fnEntry sliceSize st w .andNz arr mask tgtPc
        | .loaded w arr =>
          stepBitScanBranch fnEntry sliceSize st w .neVal arr (.const 0) tgtPc
        | _ => none) = some st' at hstep
      cases ha : st.slots.getD a.toNat .unk with
      | bitUnaryVal _ bop _ _ =>
        rw [ha] at hstep
        cases bop <;> dsimp only at hstep <;> first | exact hScan hstep | cases hstep
      | loaded _ _ => rw [ha] at hstep; dsimp only at hstep; exact hScan hstep
      | _ => rw [ha] at hstep; cases hstep
    | succ v' =>
      change (match st.slots.getD a.toNat .unk with
        | .loaded w arr =>
          stepBitScanBranch fnEntry sliceSize st w .neVal arr
            (.const ⟨⟨⟨v' + 1, hv⟩⟩⟩) tgtPc
        | _ => none) = some st' at hstep
      cases ha : st.slots.getD a.toNat .unk with
      | loaded _ _ => rw [ha] at hstep; dsimp only at hstep; exact hScan hstep
      | _ => rw [ha] at hstep; cases hstep
  | jeqI a imm tgtPc =>
    rcases imm with ⟨⟨⟨v, hv⟩⟩⟩
    cases v with
    | zero =>
      change (match st.slots.getD a.toNat .unk with
        | .bitUnaryVal w .and arr mask =>
          stepBitScanBranch fnEntry sliceSize st w .andZero arr mask tgtPc
        | .loaded w arr =>
          stepBitScanBranch fnEntry sliceSize st w .eqVal arr (.const 0) tgtPc
        | _ => none) = some st' at hstep
      cases ha : st.slots.getD a.toNat .unk with
      | bitUnaryVal _ bop _ _ =>
        rw [ha] at hstep
        cases bop <;> dsimp only at hstep <;> first | exact hScan hstep | cases hstep
      | loaded _ _ => rw [ha] at hstep; dsimp only at hstep; exact hScan hstep
      | _ => rw [ha] at hstep; cases hstep
    | succ v' =>
      change (match st.slots.getD a.toNat .unk with
        | .loaded w arr =>
          stepBitScanBranch fnEntry sliceSize st w .eqVal arr
            (.const ⟨⟨⟨v' + 1, hv⟩⟩⟩) tgtPc
        | _ => none) = some st' at hstep
      cases ha : st.slots.getD a.toNat .unk with
      | loaded _ _ => rw [ha] at hstep; dsimp only at hstep; exact hScan hstep
      | _ => rw [ha] at hstep; cases hstep
  | jtst a imm tgtPc | jntst a imm tgtPc =>
    dsimp only [stepBitSym] at hstep
    cases ha : st.slots.getD a.toNat .unk with
    | loaded _ _ => rw [ha] at hstep; dsimp only at hstep; exact hScan hstep
    | _ => rw [ha] at hstep; cases hstep
  | jeq a b tgtPc | jne a b tgtPc =>
    dsimp only [stepBitSym] at hstep
    cases ha : st.slots.getD a.toNat .unk <;> cases hbv : st.slots.getD b.toNat .unk <;>
      rw [ha, hbv] at hstep <;> dsimp only at hstep <;> first | exact hScan hstep | cases hstep
  | _ => dsimp only [stepBitSym] at hstep; cases hstep

public theorem evalBitBody_trace {fnEntry ns : Nat} {slice : Array Instr} {sIdx : Slot}
    {stopOff : Nat} {stopAtExact : Bool} {fuel cur : Nat} {st stEnd : BitSymState}
    (hsz : st.slots.size = ns ∧ st.written.size = ns ∧ st.writtenPreScan.size = ns)
    (hf1 : st.stored = true → st.scanned = false)
    (hf2 : st.scanned = true → st.stored = false ∧ st.dstAddr? = none)
    (heval : evalBitBody fnEntry slice sIdx stopOff stopAtExact fuel cur st = some stEnd) :
    BitTracePost ns st stEnd := by
  induction fuel generalizing cur st with
  | zero => dsimp only [evalBitBody] at heval; cases heval
  | succ f ih =>
    have hRefl : st = stEnd → BitTracePost ns st stEnd := fun he => by
      subst he
      exact ⟨hsz.1, hsz.2.1, hsz.2.2, hf1, hf2, fun _ h => h, fun _ h => h,
        fun _ h => h, fun _ h => h,
        fun h => ⟨h, hf1 h, rfl, rfl, rfl⟩,
        fun h => ⟨h, (hf2 h).1, rfl, (hf2 h).2, rfl, rfl⟩⟩
    have hNext : ∀ ins st1,
        stepBitSym fnEntry slice.size sIdx st ins = some st1 →
        evalBitBody fnEntry slice sIdx stopOff stopAtExact f (cur + 1) st1 = some stEnd →
        BitTracePost ns st stEnd := fun ins st1 hst hm => by
      obtain ⟨s1, s2, s3, f1', f2', w1, wp1, el1, il1, stM1, scM1⟩ :=
        stepBitSym_trace hsz hf1 hf2 hst
      obtain ⟨e1, e2, e3, fe1, fe2, w2, wp2, el2, il2, stM2, scM2⟩ := ih ⟨s1, s2, s3⟩ f1' f2' hm
      refine ⟨e1, e2, e3, fe1, fe2,
        fun v hv => w2 v (w1 v hv),
        fun v hv => wp2 v (wp1 v hv),
        fun x hx => el2 x (el1 x hx),
        fun x hx => il2 x (il1 x hx),
        fun ht => by
          obtain ⟨a1, _, c1, d1, e1⟩ := stM1 ht
          obtain ⟨a2, b2, c2, d2, e2⟩ := stM2 a1
          exact ⟨a2, b2, c2.trans c1, d2.trans d1, e2.trans e1⟩,
        fun ht => by
          obtain ⟨a1, _, c1, _, e1, fp1⟩ := scM1 ht
          obtain ⟨a2, b2, c2, d2, e2, fp2⟩ := scM2 a1
          exact ⟨a2, b2, c2.trans c1, d2, e2.trans e1, fp2.trans fp1⟩⟩
    have hEqOpt : ∀ {x : Option BitSymState},
        evalBitBody.match_1 (fun _ => Option BitSymState) x (fun _ => none)
          (fun st' => evalBitBody fnEntry slice sIdx stopOff stopAtExact f (cur + 1) st') =
          some stEnd →
        ∃ st1, x = some st1 ∧
          evalBitBody fnEntry slice sIdx stopOff stopAtExact f (cur + 1) st1 = some stEnd :=
      fun {x} hx => by cases x with | none => cases hx | some st1 => exact ⟨st1, rfl, hx⟩
    dsimp only [evalBitBody] at heval
    by_cases h1 : (stopAtExact && cur == stopOff) = true
    · rw [ite_eq_left h1] at heval; exact hRefl (Option.some.inj heval)
    · rw [ite_eq_right h1] at heval
      by_cases h2 : (stopAtExact && stopOff < cur) = true
      · rw [ite_eq_left h2] at heval; cases heval
      · rw [ite_eq_right h2] at heval
        cases hg : slice[cur]? with
        | none => rw [hg] at heval; cases heval
        | some ins =>
          rw [hg] at heval
          cases ins with
          | jmp tgtPc =>
            dsimp only at heval
            by_cases h3 : (!stopAtExact && fnEntry ≤ tgtPc.toNat &&
                tgtPc.toNat - fnEntry == stopOff) = true
            · rw [ite_eq_left h3] at heval; exact hRefl (Option.some.inj heval)
            · rw [ite_eq_right h3] at heval; cases heval
          | _ =>
            dsimp only at heval
            first
            | (obtain ⟨st1, hst, heval'⟩ := hEqOpt heval; exact hNext _ st1 hst heval')
            | (dsimp only [stepBitSym] at heval; cases heval)

private theorem bitSymInv_setSlot {ns : Nat} {sIdx : Slot} {hi0 hi mem0 mem : ByteArray}
    {hmem0 : mem0.size < USize.size} {st st' : BitSymState} {d : Slot} {sv : BitSymVal} {v : UInt64}
    {eL iL}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hset : BitSymState.setSlot { st with elemLoads := eL, invLoads := iL } d sv = some st')
    (hsemV : BitSymValSem ns sIdx hi0 mem0 hmem0 sv v) :
    let hd : Frame.SlotOk hi d := bSlotOk_of_lt (hinv.hiSz.symm ▸ hns)
      (bitSetSlot_props (st := { st with elemLoads := eL, invLoads := iL })
        ⟨hinv.slotsSz, hinv.wrSz, hinv.wrPreSz⟩ hset).1
    BitSymInv ns sIdx hi0 mem0 hmem0 st' (Frame.set hi d v hd (hinv.hiSz.symm ▸ hhi0)) mem := by
  obtain ⟨hdLt, hs1, hs2, hs3, hst, hsc, _, _, hw, hda, hop, hgS, hgW, hgP⟩ :=
    bitSetSlot_props (st := { st with elemLoads := eL, invLoads := iL })
      ⟨hinv.slotsSz, hinv.wrSz, hinv.wrPreSz⟩ hset
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hd : Frame.SlotOk hi d := bSlotOk_of_lt (hinv.hiSz.symm ▸ hns) hdLt
  refine ⟨hs1, hs2, hs3, (Frame.set_size ..).trans hinv.hiSz, hinv.memSz,
    fun s hs hu => ?_, fun hscF s hs hu => ?_, fun s hs => ?_,
    ⟨fun hf => hinv.memInv.1 (hst.symm.trans hf),
     fun ht => by rw [hsc, hw, hda, hop]; exact hinv.memInv.2 (hst.symm.trans ht)⟩,
    fun ht => by rw [hst, hw, hda, hop]; exact hinv.scanInv (hsc.symm.trans ht)⟩
  · rw [hgW] at hu
    have hne : s ≠ d := fun h => by subst h; simp at hu
    simp only [show s.toNat ≠ d.toNat from fun h => hne (UInt16.toNat.inj h), ↓reduceIte] at hu
    rw [bGetSlotD_set hd hhi, bIte_ne hne]; exact hinv.unwr s hs hu
  · have hsc0 : st.scanned = false := hsc.symm.trans hscF
    rw [hgP] at hu; simp only [hsc0, Bool.false_eq_true, ↓reduceIte] at hu
    have hne : s ≠ d := fun h => by subst h; simp at hu
    simp only [show s.toNat ≠ d.toNat from fun h => hne (UInt16.toNat.inj h), ↓reduceIte] at hu
    rw [bGetSlotD_set hd hhi, bIte_ne hne]; exact hinv.unwrPre hsc0 s hs hu
  · rw [hgS, bGetSlotD_set hd hhi]
    by_cases heq : s = d
    · subst heq; simp only [↓reduceIte]; exact hsemV
    · simp only [heq, show s.toNat ≠ d.toNat from fun h => heq (UInt16.toNat.inj h), ↓reduceIte]
      exact hinv.sem s hs

public theorem bitSymInv_reg_step {P : Prog} {ns : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {d : Slot} {sv : BitSymVal} {v : UInt64} {ins : Instr}
    {eL iL}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hset : BitSymState.setSlot { st with elemLoads := eL, invLoads := iL } d sv = some st')
    (hsemV : BitSymValSem ns sIdx hi0 mem0 hmem0 sv v)
    (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins)
    (haux : ∀ (hd : Frame.SlotOk hi d) (hmem : mem.size < USize.size) (hhi : hi.size < USize.size),
      bVmStep0 P pc hi mem hmem hhi ins hins =
        .next (pc + 1) (Frame.set hi d v hd hhi) mem ⟨[], [], 0, 0⟩) :
    ∃ hi' mem', BitSteps P pc hi mem (pc + 1) hi' mem' ∧
      BitSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  have hd := bSlotOk_of_lt (hinv.hiSz.symm ▸ hns)
    (bitSetSlot_props (st := { st with elemLoads := eL, invLoads := iL })
      ⟨hinv.slotsSz, hinv.wrSz, hinv.wrPreSz⟩ hset).1
  exact ⟨Frame.set hi d v hd (hinv.hiSz.symm ▸ hhi0), mem,
    .one hpc (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0) hcode hcr hins
      (haux hd (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0)),
    bitSymInv_setSlot hns hhi0 hinv hset hsemV⟩

/-! ## 5. Pointer Resolution, Arithmetic & `BEq` Equality Helpers -/

public theorem resolveBitPtr?_sem {ns : Nat} {sIdx : Slot} {hi0 mem0 : ByteArray}
    {hmem0 : mem0.size < USize.size} {w : MemWidth} {sv : BitSymVal} {v : UInt64}
    {idx : Slot} {addr : BitAddrSpec}
    (hres : resolveBitPtr? w sv = some (idx, addr))
    (hsem : BitSymValSem ns sIdx hi0 mem0 hmem0 sv v) :
    idx.toNat < ns ∧ AddrSlotsP (fun s => s.toNat < ns) addr ∧
    evalBitAddrD w addr hi0 mem0 hmem0 (bGetSlotD hi0 idx) = some v := by
  cases sv <;> dsimp only [resolveBitPtr?] at hres <;> try cases hres
  rename_i w' idx' addr'
  by_cases hw : (w' == w) = true; rotate_left; simp [hw] at hres
  simp only [hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
  obtain ⟨rfl, rfl⟩ := hres; cases memWidth_eq_of_beq hw; exact hsem

public theorem resolveBitIndexed4?_sem {ns : Nat} {sIdx : Slot} {hi0 hi mem0 mem : ByteArray}
    {hmem0 : mem0.size < USize.size} {st : BitSymState} {b i : Slot} {disp : UInt64}
    {idx : Slot} {addr : BitAddrSpec}
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hres : resolveBitIndexed4? st b i disp = some (idx, addr)) :
    b.toNat < ns ∧ i.toNat < ns ∧ idx.toNat < ns ∧ AddrSlotsP (fun s => s.toNat < ns) addr ∧
    evalBitAddrD .w4 addr hi0 mem0 hmem0 (bGetSlotD hi0 idx) =
      some (bGetSlotD hi b + (bGetSlotD hi i <<< 2) + disp) := by
  dsimp only [resolveBitIndexed4?] at hres
  cases hb : st.slots.getD b.toNat .unk with
  | inv eBase =>
    rw [hb] at hres
    have hbLt : b.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hb]; intro h; cases h)
    have hsemB := hinv.sem b hbLt; rw [hb] at hsemB
    cases hi' : st.slots.getD i.toNat .unk with
    | inv eI =>
      rw [hi'] at hres
      cases eI with
      | slot idx' =>
        dsimp only at hres
        simp only [Option.some.injEq, Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
        have hiLt : i.toNat < ns :=
          hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hi']; intro h; cases h)
        have hsemI := hinv.sem i hiLt; rw [hi'] at hsemI
        have hvI : bGetSlotD hi i = bGetSlotD hi0 idx' := by
          dsimp only [BitSymValSem, evalInvD, evalInvExpr, getSlotOptD] at hsemI
          exact (Option.some.inj hsemI.2).symm
        refine ⟨hbLt, hiLt, hsemI.1, ⟨hsemB.1, fun _ h => by cases h⟩, ?_⟩
        dsimp only [evalBitAddrD, evalBitAddr]; rw [hsemB.2, hvI]; rfl
      | _ => dsimp only at hres; cases hres
    | offIdx idx' off? off32 =>
      rw [hi'] at hres; dsimp only at hres
      simp only [Option.some.injEq, Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
      have hiLt : i.toNat < ns :=
        hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hi']; intro h; cases h)
      have hsemI := hinv.sem i hiLt; rw [hi'] at hsemI
      cases off? with
      | none =>
        refine ⟨hbLt, hiLt, hsemI.1, ⟨hsemB.1, fun _ h => by cases h⟩, ?_⟩
        dsimp only [evalBitAddrD, evalBitAddr]; rw [hsemB.2, hsemI.2]; rfl
      | some eO =>
        obtain ⟨hidxLt, heO, o, hoEval, hvI⟩ := hsemI
        refine ⟨hbLt, hiLt, hidxLt, ⟨hsemB.1, fun _ h => by cases h; exact heO⟩, ?_⟩
        dsimp only [evalBitAddrD, evalBitAddr]; rw [hsemB.2, hoEval, hvI]; rfl
    | _ => rw [hi'] at hres; dsimp only at hres; cases hres
  | _ => rw [hb] at hres; dsimp only at hres; cases hres

public theorem mkBitOp_vm {P : Prog} {hi mem : ByteArray} {pc : USize}
    {d a b : Slot} {bop : BitOp}
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) :
    let ins : Instr := match bop with
      | .and => .and d a b | .or => .or d a b | .xor => .xor d a b
    ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
      bVmStep0 P pc hi mem hmem hhi ins hins =
        .next (pc + 1)
          (Frame.set hi d (evalBitOp bop (bGetSlotD hi a) (bGetSlotD hi b)) hd hhi)
          mem ⟨[], [], 0, 0⟩ := by
  cases bop <;> refine ⟨⟨hd, ha, hb⟩, ?_⟩ <;>
    dsimp only [bVmStep0, VM.stepSafeAux, evalBitOp] <;>
    rw [← bGetSlotD_eq ha hhi, ← bGetSlotD_eq hb hhi]

public theorem evalBitOp_comm (bop : BitOp) (x y : UInt64) :
    evalBitOp bop x y = evalBitOp bop y x := by
  cases bop with
  | and => exact UInt64.and_comm x y
  | or => exact UInt64.or_comm x y
  | xor => exact UInt64.xor_comm x y

public theorem evalInvD_addI {hi0 mem0 : ByteArray} {hmem0 : mem0.size < USize.size}
    {e : InvExpr} {imm mask v : UInt64}
    (h : evalInvD hi0 mem0 hmem0 e = some v) :
    evalInvD hi0 mem0 hmem0 (.addI e imm mask) = some ((v + imm) &&& mask) := by
  dsimp only [evalInvD, evalInvExpr]; dsimp only [evalInvD] at h; rw [h]

public theorem evalInvD_mulI {hi0 mem0 : ByteArray} {hmem0 : mem0.size < USize.size}
    {e : InvExpr} {imm mask v : UInt64}
    (h : evalInvD hi0 mem0 hmem0 e = some v) :
    evalInvD hi0 mem0 hmem0 (.mulI e imm mask) = some ((v * imm) &&& mask) := by
  dsimp only [evalInvD, evalInvExpr]; dsimp only [evalInvD] at h; rw [h]

public theorem evalInvD_subI {hi0 mem0 : ByteArray} {hmem0 : mem0.size < USize.size}
    {e : InvExpr} {imm mask v : UInt64}
    (h : evalInvD hi0 mem0 hmem0 e = some v) :
    evalInvD hi0 mem0 hmem0 (.subI e imm mask) = some ((v - imm) &&& mask) := by
  dsimp only [evalInvD, evalInvExpr]; dsimp only [evalInvD] at h; rw [h]

public theorem evalBitAddrD_add_disp {w : MemWidth} {addr : BitAddrSpec}
    {hi0 mem0 : ByteArray} {hmem0 : mem0.size < USize.size} {idxVal aVal disp : UInt64}
    (hAE : evalBitAddrD w addr hi0 mem0 hmem0 idxVal = some aVal) :
    evalBitAddrD w { addr with disp := addr.disp + disp } hi0 mem0 hmem0 idxVal =
      some (aVal + disp) := by
  dsimp only [evalBitAddrD] at hAE ⊢
  cases hb : evalInvD hi0 mem0 hmem0 addr.base with
  | none => rw [hb] at hAE; cases hAE
  | some bVal =>
    rw [hb] at hAE; dsimp only at hAE ⊢
    cases ho : addr.off? with
    | none =>
      rw [ho] at hAE; dsimp only at hAE ⊢
      injection hAE with hEq; congr 1; rw [← hEq]
      dsimp only [evalBitAddr]; rw [ho]; dsimp only; exact (UInt64.add_assoc _ _ _).symm
    | some eO =>
      rw [ho] at hAE; dsimp only at hAE ⊢
      cases hoe : evalInvD hi0 mem0 hmem0 eO with
      | none => rw [hoe] at hAE; cases hAE
      | some oVal =>
        rw [hoe] at hAE; dsimp only at hAE ⊢
        injection hAE with hEq; congr 1; rw [← hEq]
        dsimp only [evalBitAddr]; rw [ho]; dsimp only; exact (UInt64.add_assoc _ _ _).symm

private theorem invExpr_eq_of_beq {a b : InvExpr} (h : (a == b) = true) : a = b := by
  induction a generalizing b with
  | slot s1 => cases b <;> first | exact congrArg _ (beq_iff_eq.mp h) | cases h
  | const c1 => cases b <;> first | exact congrArg _ (beq_iff_eq.mp h) | cases h
  | mulI e1 i1 m1 ih =>
    cases b with
    | mulI e2 i2 m2 =>
      change (e1 == e2 && (i1 == i2 && m1 == m2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [ih h.1, h.2.1, h.2.2]
    | _ => cases h
  | subI e1 i1 m1 ih =>
    cases b with
    | subI e2 i2 m2 =>
      change (e1 == e2 && (i1 == i2 && m1 == m2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [ih h.1, h.2.1, h.2.2]
    | _ => cases h
  | addI e1 i1 m1 ih =>
    cases b with
    | addI e2 i2 m2 =>
      change (e1 == e2 && (i1 == i2 && m1 == m2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [ih h.1, h.2.1, h.2.2]
    | _ => cases h
  | load8 p1 d1 =>
    cases b with
    | load8 p2 d2 =>
      change (p1 == p2 && d1 == d2) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, h.2]
    | _ => cases h

public theorem bitAddrSpec_eq_of_beq {a b : BitAddrSpec} (h : (a == b) = true) : a = b := by
  cases a with | mk b1 o1 f1 d1 =>
  cases b with | mk b2 o2 f2 d2 =>
  change (b1 == b2 && (o1 == o2 && (f1 == f2 && d1 == d2))) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hb := invExpr_eq_of_beq h.1
  have ho : o1 = o2 := by
    cases o1 <;> cases o2
    · rfl
    · cases h.2.1
    · cases h.2.1
    · exact congrArg some (invExpr_eq_of_beq h.2.1)
  rw [hb, ho, h.2.2.1, h.2.2.2]

private theorem bitOp_eq_of_beq {a b : BitOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem bitScanPred_eq_of_beq {a b : BitScanPred} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem memBitOp_eq_of_beq {a b : MemBitOp} (h : (a == b) = true) : a = b := by
  cases a with
  | memcpy s1 =>
    cases b with
    | memcpy s2 => exact congrArg _ (bitAddrSpec_eq_of_beq h)
    | _ => cases h
  | bitUnary o1 s1 m1 =>
    cases b with
    | bitUnary o2 s2 m2 =>
      change (o1 == o2 && (s1 == s2 && m1 == m2)) = true at h
      simp only [Bool.and_eq_true] at h
      rw [bitOp_eq_of_beq h.1, bitAddrSpec_eq_of_beq h.2.1, invExpr_eq_of_beq h.2.2]
    | _ => cases h
  | bitBinary o1 a1 b1 =>
    cases b with
    | bitBinary o2 a2 b2 =>
      change (o1 == o2 && (a1 == a2 && b1 == b2)) = true at h
      simp only [Bool.and_eq_true] at h
      rw [bitOp_eq_of_beq h.1, bitAddrSpec_eq_of_beq h.2.1, bitAddrSpec_eq_of_beq h.2.2]
    | _ => cases h
  | bitScan p1 a1 g1 f1 =>
    cases b with
    | bitScan p2 a2 g2 f2 =>
      change (p1 == p2 && (a1 == a2 && (g1 == g2 && f1 == f2))) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [bitScanPred_eq_of_beq h.1, bitAddrSpec_eq_of_beq h.2.1, invExpr_eq_of_beq h.2.2.1,
        h.2.2.2]
    | _ => cases h

public theorem memBitDesc_eq_of_beq {a b : MemBitKernelDesc} (h : (a == b) = true) : a = b := by
  cases a with | mk wa o1 d1 si1 l1 in1 i321 h1 b1 e1 r1 =>
  cases b with | mk wb o2 d2 si2 l2 in2 i322 h2 b2 e2 r2 =>
  change (wa == wb && (o1 == o2 && (d1 == d2 && (si1 == si2 && (l1 == l2 &&
    (in1 == in2 && (i321 == i322 && (h1 == h2 && (b1 == b2 && (e1 == e2 && r1 == r2)))))))))) =
    true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hw, ho, hd, hsi, hl, hin, hi32, hh, hb, he, hr⟩ := h
  have hdEq : d1 = d2 := by
    cases d1 <;> cases d2
    · rfl
    · cases hd
    · cases hd
    · exact congrArg some (bitAddrSpec_eq_of_beq hd)
  rw [memWidth_eq_of_beq hw, memBitOp_eq_of_beq ho, hdEq, hsi, memLim_eq_of_beq hl,
    hin, hi32, hh, hb, he, hr]

public theorem usize_eq_of_toNat_eq {a b : USize} (h : a.toNat = b.toNat) : a = b := by
  rw [← @USize.ofNat_toNat a, ← @USize.ofNat_toNat b, h]

public theorem checkBitAddrRange_elem {memSize : Nat} {w : MemWidth} {spec : BitAddrSpec}
    {idx0 nU64 base off startAddr : UInt64} (hsz : memSize < USize.size)
    (hok : checkAddrRangeU64 memSize.toUInt64 w idx0 nU64 base off spec.disp
      spec.off?.isSome spec.off32 = some startAddr)
    {k : Nat} (hk : k < nU64.toNat) (hidxK : (idx0 + UInt64.ofNat k).toNat = idx0.toNat + k) :
    evalBitAddr w spec base off (idx0 + UInt64.ofNat k) =
      startAddr + UInt64.ofNat (k * w.bytes) ∧
    (startAddr + UInt64.ofNat (k * w.bytes)).toUSize.toNat = startAddr.toNat + k * w.bytes ∧
    startAddr.toNat + k * w.bytes + w.bytes ≤ memSize := by
  let sO? : Option Slot := spec.off?.map fun _ => 0
  have hsO : sO?.isSome = spec.off?.isSome := by dsimp only [sO?]; cases spec.off? <;> rfl
  let ms : MemAddrSpec := { sBase := 0, sOff? := sO?, off32 := spec.off32, disp := spec.disp }
  have hok' : checkAddrRangeU64 memSize.toUInt64 w idx0 nU64 base off ms.disp ms.sOff?.isSome
      ms.off32 = some startAddr := by simpa [ms, hsO] using hok
  obtain ⟨h1, _, h3, h4⟩ := checkAddrRangeU64_elem hsz hok' hk hidxK
  rw [← evalBitAddr_eq_evalMemAddr w spec base off (idx0 + UInt64.ofNat k) 0 sO? hsO] at h1
  exact ⟨h1, h3, h4⟩

public theorem validateBitState_props {fn : FnInfo} {liveIn : Array (Array Bool)}
    {hdr bodyOff exitOff : Nat} {sIdx : Slot} {lim : MemLim} {inclusive isRotated : Bool}
    {hCmp? : Option Slot} {st : BitSymState} {d : MemBitKernelDesc}
    (hv : validateBitState fn liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated hCmp? st =
      some d) :
    BitValProps fn liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated hCmp? st d := by
  dsimp only [validateBitState] at hv
  by_cases hc0 : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      !(st.stored || st.scanned)) = true
  · rw [ite_eq_left hc0] at hv; cases hv
  · rw [ite_eq_right hc0] at hv
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hc0
    cases hw : st.width? with
    | none => rw [hw] at hv; cases hv
    | some w =>
      rw [hw] at hv
      cases hop : st.op? with
      | none => rw [hop] at hv; cases hv
      | some op =>
        rw [hop] at hv; dsimp only at hv
        by_cases hw1 : (w == .w1) = true
        · rw [ite_eq_left hw1] at hv; cases hv
        · rw [ite_eq_right hw1] at hv
          cases hni : st.slots.getD sIdx.toNat .unk with
          | nextIdx si b32 =>
            rw [hni] at hv; dsimp only at hv
            by_cases hsi : (si == sIdx) = true
            · rw [ite_eq_left hsi] at hv; cases beq_iff_eq.mp hsi
              obtain ⟨hc1, hEq⟩ := ite_some_eq_some hv; subst hEq
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc1
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsIdxLt, hhCmp⟩, hdst⟩, hscanL⟩, hcov⟩, hhdrSz⟩, hexitSz⟩, hwrSz⟩,
                hslSz⟩, hlimI⟩, hopI⟩, hall⟩ := hc1
              have hstOrSc : st.stored = true ∨ st.scanned = true := by
                cases hs1 : st.stored <;> cases hs2 : st.scanned
                · exfalso; exact hc0 (Or.inr (by simp [hs1, hs2]))
                · exact Or.inr rfl
                · exact Or.inl rfl
                · exact Or.inl rfl
              refine ⟨by omega, by omega, hw, fun h => hw1 (by dsimp only at h; subst h; rfl),
                hop, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hni, hsIdxLt, ?_, hhdrSz, hexitSz,
                hwrSz, hslSz, ?_, ?_, hopI, hcov, ?_, ?_, hstOrSc⟩
              · intro hc hEq; rw [hEq] at hhCmp
                simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hhCmp
                refine ⟨hhCmp.1.1, hhCmp.1.2, fun sL hL => ?_⟩
                rw [hL] at hhCmp; simpa [bne_iff_ne] using hhCmp.2
              · intro sL hL; rw [hL] at hlimI
                dsimp only [memLimInvariant] at hlimI
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hlimI
                exact hlimI
              · refine ⟨fun pred arr arg fOff hOp => ?_, fun dst hD => ?_, fun hne => ?_⟩
                · dsimp only at hOp ⊢; rw [hOp] at hdst
                  cases hda : st.dstAddr? with
                  | none => rfl
                  | some _ => rw [hda] at hdst; cases hdst
                · dsimp only at hD; rw [hD] at hdst
                  cases hOp : op <;> rw [hOp] at hdst <;> dsimp only at hdst ⊢ <;>
                    first | exact hdst | cases hdst
                · dsimp only at hne ⊢
                  cases hOp : op with
                  | bitScan pred arr arg fOff => exact absurd hOp (hne pred arr arg fOff)
                  | memcpy _ | bitUnary _ _ _ | bitBinary _ _ _ =>
                    rw [hOp] at hdst
                    cases hda : st.dstAddr? <;> rw [hda] at hdst <;> dsimp only at hdst ⊢
                    · cases hdst
                    · rfl
              · intro pred arr arg fOff hOp; dsimp only at hOp; rw [hOp] at hscanL
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hscanL
                refine ⟨hscanL.1.1, hscanL.1.2, fun v hv hlv => ?_⟩
                have h1 := (allBelow_iff fn.numSlots.toNat _).mp hscanL.2 v hv
                simp only [hlv, Bool.not_true, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true,
                  Bool.not_eq_true', beq_iff_eq] at h1
                exact ⟨h1.1, fun hne => h1.2.resolve_right hne⟩
              · intro v hv hwr hne
                have h1 := (allBelow_iff fn.numSlots.toNat _).mp hall v hv
                simp only [hwr, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
                  Bool.and_eq_true, Bool.not_eq_true'] at h1
                exact h1.resolve_left hne
            · rw [ite_eq_right hsi] at hv; cases hv
          | _ => rw [hni] at hv; dsimp only at hv; cases hv

/-! ## 1b. Equivalence Theorems for Zero-Alloc CPS Runtime Helpers -/

public theorem withComputeTripCount_eq {α : Type} (i0 limVal : UInt64)
    (inclusive idx32 isRotated : Bool) (onFail : Unit → α) (onOk : UInt64 → UInt64 → α) :
    withComputeTripCount i0 limVal inclusive idx32 isRotated onFail onOk =
      match computeTripCount? i0 limVal inclusive idx32 isRotated with
      | none => onFail ()
      | some (nU64, iEnd) => onOk nU64 iEnd := by
  unfold withComputeTripCount computeTripCount?
  have hfn : ∀ (idx32 : Bool) (effLim : UInt64),
      (if isRotated then
        if (if idx32 then i0 < 0xffffffff else i0 < 0xffffffffffffffff) then
          if i0 + 1 < effLim then onOk (effLim - i0) effLim else onOk 1 (i0 + 1)
        else onFail ()
      else
        if i0 < effLim then onOk (effLim - i0) effLim else onOk 0 i0) =
      match (if isRotated then
        let canInc := if idx32 then i0 < 0xffffffff else i0 < 0xffffffffffffffff
        if canInc then
          let i1 := i0 + 1
          if i1 < effLim then some (effLim - i0, effLim) else some (1, i1)
        else none
      else if i0 < effLim then some (effLim - i0, effLim) else some (0, i0)) with
      | none => onFail ()
      | some (nU64, iEnd) => onOk nU64 iEnd := fun idx32 effLim => by
    cases isRotated <;> dsimp only
    · by_cases hlt : i0 < effLim <;> simp only [hlt, Bool.false_eq_true, ↓reduceIte]
    · by_cases hcan : (if idx32 then i0 < 0xffffffff else i0 < 0xffffffffffffffff)
      · by_cases hlt : i0 + 1 < effLim <;> simp only [hcan, hlt, ↓reduceIte]
      · simp only [hcan, ↓reduceIte]
  cases idx32 <;> cases inclusive <;> dsimp only
  · exact hfn false limVal
  · by_cases h : limVal < 0xffffffffffffffff
    · simp only [h, ↓reduceIte]; exact hfn false (limVal + 1)
    · simp only [h, ↓reduceIte]; try rfl
  · by_cases h : limVal ≤ 0xffffffff
    · simp only [h, ↓reduceIte]; exact hfn true limVal
    · simp only [h, ↓reduceIte]; try rfl
  · by_cases h : limVal < 0xffffffff
    · simp only [h, ↓reduceIte]; exact hfn true (limVal + 1)
    · simp only [h, ↓reduceIte]; try rfl

public theorem withComputeTripCount_bind {α β : Type} (i0 limVal : UInt64)
    (inclusive idx32 isRotated : Bool) (onFailA : Unit → α) (onFailB : Unit → β)
    (map : α → β) (hfail : map (onFailA ()) = onFailB ())
    (f : UInt64 → UInt64 → α) :
    withComputeTripCount i0 limVal inclusive idx32 isRotated onFailB (fun n i => map (f n i)) =
      map (withComputeTripCount i0 limVal inclusive idx32 isRotated onFailA f) := by
  rw [withComputeTripCount_eq, withComputeTripCount_eq]
  cases computeTripCount? i0 limVal inclusive idx32 isRotated with
  | none => exact hfail.symm
  | some p => rfl

public theorem withCheckAddrRangeU64_dite_eq {α : Type} (sz : UInt64) (w : MemWidth)
    (idx0 nU64 base off disp : UInt64) (hasOff off32 : Bool) (onFail : Unit → α)
    (f : (s : UInt64) →
      checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some s → α) :
    withCheckAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 onFail f =
      match h : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 with
      | none => onFail ()
      | some s => f s h := by
  have hmNone : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = none →
      (match h : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 with
       | none => onFail ()
       | some s => f s h) = onFail () := fun h => by
    split
    · rfl
    · rename_i s h'; rw [h] at h'; cases h'
  have hmSome : ∀ v (hv : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some v),
      (match h : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 with
       | none => onFail ()
       | some s => f s h) = f v hv := fun v hv => by
    split
    · rename_i h'; rw [hv] at h'; cases h'
    · rename_i s h'; rw [hv] at h'; cases Option.some.inj h'; rfl
  unfold withCheckAddrRangeU64
  by_cases hhas : hasOff = true
  · simp only [hhas, ↓reduceDIte]
    by_cases hle1 : off ≤ 0xffffffffffffffff - idx0
    · simp only [hle1, ↓reduceDIte]
      by_cases hle2 : nU64 ≤ 0xffffffffffffffff - (off + idx0)
      · simp only [hle2, ↓reduceDIte]
        by_cases hoff32 : (!off32 || off + idx0 + nU64 ≤ 0x100000000) = true
        · simp only [hoff32, ↓reduceDIte]
          by_cases h1 : (base ≤ sz && disp ≤ sz - base) = true
          · simp only [h1, ↓reduceDIte]
            by_cases h2 :
                off + idx0 + nU64 ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)
            · simp only [h2, ↓reduceDIte]
              have hv : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 =
                  some (base + disp + ((off + idx0) <<< w.shift.toUInt64)) := by
                unfold checkAddrRangeU64
                simp only [hhas, hle1, hle2, hoff32, h1, h2, ↓reduceIte]
              exact (hmSome _ hv).symm
            · rw [dite_eq_right_of_eq_false (eq_false h2)]
              exact (hmNone (by
                unfold checkAddrRangeU64
                simp only [hhas, hle1, hle2, hoff32, h1, h2, ↓reduceIte])).symm
          · rw [dite_eq_right_of_eq_false (eq_false h1)]
            exact (hmNone (by
              unfold checkAddrRangeU64
              simp only [hhas, hle1, hle2, hoff32, eq_false h1, ↓reduceIte])).symm
        · rw [dite_eq_right_of_eq_false (eq_false hoff32)]
          exact (hmNone (by
            unfold checkAddrRangeU64
            simp only [hhas, hle1, hle2, eq_false hoff32, ↓reduceIte])).symm
      · rw [dite_eq_right_of_eq_false (eq_false hle2)]
        exact (hmNone (by
          unfold checkAddrRangeU64
          simp only [hhas, hle1, hle2, ↓reduceIte])).symm
    · rw [dite_eq_right_of_eq_false (eq_false hle1)]
      exact (hmNone (by
        unfold checkAddrRangeU64
        simp only [hhas, hle1, ↓reduceIte])).symm
  · simp only [hhas, Bool.false_eq_true, ↓reduceDIte]
    by_cases hle2 : nU64 ≤ 0xffffffffffffffff - idx0
    · simp only [hle2, ↓reduceDIte]
      by_cases h1 : (base ≤ sz && disp ≤ sz - base) = true
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : idx0 + nU64 ≤ ((sz - (base + disp)) >>> w.shift.toUInt64)
        · simp only [h2, ↓reduceDIte]
          have hv : checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 =
              some (base + disp + (idx0 <<< w.shift.toUInt64)) := by
            unfold checkAddrRangeU64
            simp only [hhas, Bool.false_eq_true, hle2, h1, h2, ↓reduceIte]
          exact (hmSome _ hv).symm
        · rw [dite_eq_right_of_eq_false (eq_false h2)]
          exact (hmNone (by
            unfold checkAddrRangeU64
            simp only [hhas, Bool.false_eq_true, hle2, h1, h2, ↓reduceIte])).symm
      · rw [dite_eq_right_of_eq_false (eq_false h1)]
        exact (hmNone (by
          unfold checkAddrRangeU64
          simp only [hhas, Bool.false_eq_true, hle2, eq_false h1, ↓reduceIte])).symm
    · rw [dite_eq_right_of_eq_false (eq_false hle2)]
      exact (hmNone (by
        unfold checkAddrRangeU64
        simp only [hhas, Bool.false_eq_true, hle2, ↓reduceIte])).symm

public theorem withCheckAddrRangeU64_bind {α β : Type} (sz : UInt64) (w : MemWidth)
    (idx0 nU64 base off disp : UInt64) (hasOff off32 : Bool)
    (onFailA : Unit → α) (onFailB : Unit → β) (map : α → β) (hfail : map (onFailA ()) = onFailB ())
    (f : (s : UInt64) →
      checkAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 = some s → α) :
    withCheckAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 onFailB
        (fun s hs => map (f s hs)) =
      map (withCheckAddrRangeU64 sz w idx0 nU64 base off disp hasOff off32 onFailA f) := by
  rw [withCheckAddrRangeU64_dite_eq, withCheckAddrRangeU64_dite_eq]
  split
  · exact hfail.symm
  · rfl

/-- Logical slot reader matching `execMemBitKernelHi`'s `Frame.get`. -/
@[expose] public noncomputable def getSlotHiD (hi : ByteArray) (hhi : hi.size < USize.size)
    (s : Slot) : Option UInt64 :=
  if hs : s.toNat * 8 + 7 < hi.size then some (Frame.get hi s hs hhi) else none

private theorem evalInvExpr_eq_hi (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (hsz : mem.size < USize.size) (e : InvExpr) :
    evalInvExpr (getSlotHiD hi hhi) mem hsz e =
      if evalInvExprOkHi hi mem hhi hsz e then some (evalInvExprValHi hi mem hhi hsz e)
      else none := by
  induction e with
  | slot s =>
    dsimp only [evalInvExpr, evalInvExprOkHi, evalInvExprValHi, getSlotHiD]
    by_cases hs : membitSlotByteOkU hi.usize s
    · have hs' : s.toNat * 8 + 7 < hi.size := (membitSlotByteOkU_iff hhi s).mp hs
      simp only [hs, hs', ↓reduceDIte, ↓reduceIte]
    · have hs' : ¬ s.toNat * 8 + 7 < hi.size :=
        fun h => hs ((membitSlotByteOkU_iff hhi s).mpr h)
      simp only [eq_false hs, ↓reduceDIte, hs', ↓reduceIte]
  | const c => dsimp only [evalInvExpr, evalInvExprOkHi, evalInvExprValHi]; rfl
  | mulI e imm mask ih =>
    dsimp only [evalInvExpr, evalInvExprOkHi, evalInvExprValHi]; rw [ih]
    by_cases hok : evalInvExprOkHi hi mem hhi hsz e = true <;>
      simp only [hok, Bool.false_eq_true, ↓reduceIte]
  | subI e imm mask ih =>
    dsimp only [evalInvExpr, evalInvExprOkHi, evalInvExprValHi]; rw [ih]
    by_cases hok : evalInvExprOkHi hi mem hhi hsz e = true <;>
      simp only [hok, Bool.false_eq_true, ↓reduceIte]
  | addI e imm mask ih =>
    dsimp only [evalInvExpr, evalInvExprOkHi, evalInvExprValHi]; rw [ih]
    by_cases hok : evalInvExprOkHi hi mem hhi hsz e = true <;>
      simp only [hok, Bool.false_eq_true, ↓reduceIte]
  | load8 sPtr disp =>
    dsimp only [evalInvExpr, evalInvExprOkHi, evalInvExprValHi, getSlotHiD]
    by_cases hs : membitSlotByteOkU hi.usize sPtr
    · have hs' : sPtr.toNat * 8 + 7 < hi.size := (membitSlotByteOkU_iff hhi sPtr).mp hs
      simp only [hs, hs', ↓reduceDIte, membitU64Size_eq hsz]
      by_cases h1 :
          (Frame.get hi sPtr hs' hhi ≤ mem.size.toUInt64 &&
            disp ≤ mem.size.toUInt64 - Frame.get hi sPtr hs' hhi) = true
      · simp only [h1, ↓reduceDIte, ↓reduceIte]
        by_cases h2 : 8 ≤ mem.size.toUInt64 - (Frame.get hi sPtr hs' hhi + disp)
        · simp only [h2, ↓reduceDIte, decide_eq_true_eq, ↓reduceIte]
        · rw [dite_eq_right_of_eq_false (eq_false h2)]
          simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
      · simp only [eq_false h1, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    · have hs' : ¬ sPtr.toNat * 8 + 7 < hi.size :=
        fun h => hs ((membitSlotByteOkU_iff hhi sPtr).mpr h)
      simp only [eq_false hs, Bool.false_eq_true, ↓reduceDIte, hs', ↓reduceIte]

public theorem withEvalInvExprHi_eq {α : Type} (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (hsz : mem.size < USize.size) (e : InvExpr) (onNone : Unit → α) (onSome : UInt64 → α) :
    withEvalInvExprHi hi mem hhi hsz e onNone onSome =
      match evalInvExpr (getSlotHiD hi hhi) mem hsz e with
      | none => onNone ()
      | some v => onSome v := by
  have harith : ∀ e',
      withEvalInvExprHi hi mem hhi hsz e' onNone onSome =
        (if evalInvExprOkHi hi mem hhi hsz e' then onSome (evalInvExprValHi hi mem hhi hsz e')
          else onNone ()) →
      withEvalInvExprHi hi mem hhi hsz e' onNone onSome =
        match (if evalInvExprOkHi hi mem hhi hsz e' = true then
            some (evalInvExprValHi hi mem hhi hsz e') else none) with
        | none => onNone ()
        | some v => onSome v := fun e' he => by
    rw [he]
    by_cases hok : evalInvExprOkHi hi mem hhi hsz e' = true
    · simp only [hok, ↓reduceIte]
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]
  rw [evalInvExpr_eq_hi hi mem hhi hsz e]
  cases e with
  | const c => dsimp only [withEvalInvExprHi, evalInvExprOkHi, evalInvExprValHi]; rfl
  | slot s =>
    dsimp only [withEvalInvExprHi, evalInvExprOkHi, evalInvExprValHi]
    by_cases hs : membitSlotByteOkU hi.usize s
    · simp only [hs, ↓reduceDIte, ↓reduceIte]
    · simp only [eq_false hs, ↓reduceDIte, ↓reduceIte]
  | load8 sPtr disp =>
    dsimp only [withEvalInvExprHi, evalInvExprOkHi, evalInvExprValHi]
    by_cases hs : membitSlotByteOkU hi.usize sPtr
    · simp only [hs, ↓reduceDIte]
      by_cases h1 :
          (Frame.get hi sPtr ((membitSlotByteOkU_iff hhi sPtr).mp hs) hhi ≤ membitU64Size mem &&
            disp ≤ membitU64Size mem -
              Frame.get hi sPtr ((membitSlotByteOkU_iff hhi sPtr).mp hs) hhi) = true
      · simp only [h1, ↓reduceDIte, ↓reduceIte]
        by_cases h2 :
            8 ≤ membitU64Size mem -
              (Frame.get hi sPtr ((membitSlotByteOkU_iff hhi sPtr).mp hs) hhi + disp)
        · simp only [h2, ↓reduceDIte, decide_eq_true_eq, ↓reduceIte]
        · rw [dite_eq_right_of_eq_false (eq_false h2)]
          simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
      · simp only [eq_false h1, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    · simp only [eq_false hs, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
  | mulI _ _ _ => exact harith _ rfl
  | subI _ _ _ => exact harith _ rfl
  | addI _ _ _ => exact harith _ rfl

public theorem invExprDisjHi_eq (hi : ByteArray) (hhi : hi.size < USize.size)
    (dstStart byteLen : UInt64) (e : InvExpr) :
    invExprDisjHi hi hhi dstStart byteLen e =
      invExprDisjRange (getSlotHiD hi hhi) dstStart byteLen e := by
  induction e with
  | slot _ | const _ => rfl
  | mulI _ _ _ ih | subI _ _ _ ih | addI _ _ _ ih =>
    dsimp only [invExprDisjHi, invExprDisjRange]; exact ih
  | load8 sPtr disp =>
    dsimp only [invExprDisjHi, invExprDisjRange, getSlotHiD]
    by_cases hs : membitSlotByteOkU hi.usize sPtr
    · have hs' : sPtr.toNat * 8 + 7 < hi.size := (membitSlotByteOkU_iff hhi sPtr).mp hs
      simp only [hs, hs', ↓reduceDIte]
    · have hs' : ¬ sPtr.toNat * 8 + 7 < hi.size :=
        fun h => hs ((membitSlotByteOkU_iff hhi sPtr).mpr h)
      simp only [eq_false hs, ↓reduceDIte, hs']

public theorem bitAddrDisjHi_eq (hi : ByteArray) (hhi : hi.size < USize.size)
    (dstStart byteLen : UInt64) (addr : BitAddrSpec) :
    bitAddrDisjHi hi hhi dstStart byteLen addr =
      bitAddrDisjRange (getSlotHiD hi hhi) dstStart byteLen addr := by
  dsimp only [bitAddrDisjHi, bitAddrDisjRange]
  rw [invExprDisjHi_eq]
  cases addr.off? <;> simp only [invExprDisjHi_eq]

public theorem withBitAddrSpecHi_eq {α : Type} (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (hsz : mem.size < USize.size) (spec : BitAddrSpec)
    (onNone : Unit → α) (onSome : UInt64 → UInt64 → α) :
    withBitAddrSpecHi hi mem hhi hsz spec onNone onSome =
      match evalBitAddrSpec? (getSlotHiD hi hhi) mem hsz spec with
      | none => onNone ()
      | some (b, o) => onSome b o := by
  dsimp only [withBitAddrSpecHi, evalBitAddrSpec?]
  rw [withEvalInvExprHi_eq]
  cases evalInvExpr (getSlotHiD hi hhi) mem hsz spec.base with
  | none => rfl
  | some b =>
    cases spec.off? with
    | none => rfl
    | some eOff =>
      dsimp only; rw [withEvalInvExprHi_eq]
      cases evalInvExpr (getSlotHiD hi hhi) mem hsz eOff <;> rfl

public theorem bit_scan_left_eq {w : MemWidth} {pred : BitScanPred} {arg i0 iEnd nU64 : UInt64}
    {arrStart : UInt64} {mem : ByteArray} (hmem : mem.size < USize.size)
    (hfitA : arrStart.toNat + nU64.toNat * w.bytes ≤ mem.size)
    (hUszA : arrStart.toUSize.toNat = arrStart.toNat)
    (hremU : nU64.toNat < USize.size ∧ nU64.toUSize.toNat = nU64.toNat) :
    (let left := membitScanLoopUSize w pred arg arrStart.toUSize w.bytes.toUSize nU64.toUSize
        mem hmem (memWidth_bytes_toUSize w) (by rw [hUszA, hremU.2]; exact hfitA)
      if left == 0 then some (MemBitExit.done, iEnd, mem)
      else some (.found, i0 + (nU64 - left.toUInt64), mem)) =
      (match membitScanLoopCore w pred arg arrStart.toUSize 0 nU64.toNat mem hmem
          (by rw [hUszA]; exact hfitA) with
      | some k => some (MemBitExit.found, i0 + UInt64.ofNat k, mem)
      | none => some (.done, iEnd, mem)) := by
  dsimp only
  unfold membitScanLoopCore
  dsimp only
  have hu32 : nU64.toNat < 2 ^ System.Platform.numBits := hremU.1
  have hnu : nU64.toNat.toUSize = nU64.toUSize := by
    apply USize.toNat.inj
    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hu32]
    change (USize.ofNat nU64.toNat).toNat = nU64.toNat
    rw [USize.toNat_ofNat', Nat.mod_eq_of_lt hu32]
  simp only [hnu]
  by_cases hl :
      (membitScanLoopUSize w pred arg arrStart.toUSize w.bytes.toUSize nU64.toUSize
        mem hmem (memWidth_bytes_toUSize w) (by rw [hUszA, hremU.2]; exact hfitA) == 0) = true
  · simp only [hl, ↓reduceIte]
  · simp only [hl, Bool.false_eq_true, ↓reduceIte]
    have hleU :
        (membitScanLoopUSize w pred arg arrStart.toUSize w.bytes.toUSize nU64.toUSize
          mem hmem (memWidth_bytes_toUSize w) (by rw [hUszA, hremU.2]; exact hfitA)).toNat ≤
        nU64.toUSize.toNat := membitScanLoopUSize_le ..
    have husz : USize.size ≤ 2 ^ 64 := USize.size_le
    have hleNat :
        (membitScanLoopUSize w pred arg arrStart.toUSize w.bytes.toUSize nU64.toUSize
          mem hmem (memWidth_bytes_toUSize w) (by rw [hUszA, hremU.2]; exact hfitA)).toNat ≤
        nU64.toNat := Nat.le_trans hleU (Nat.le_of_eq hremU.2)
    have hle64 :
        (membitScanLoopUSize w pred arg arrStart.toUSize w.bytes.toUSize nU64.toUSize
          mem hmem (memWidth_bytes_toUSize w)
          (by rw [hUszA, hremU.2]; exact hfitA)).toUInt64 ≤ nU64 :=
      UInt64.le_iff_toNat_le.mpr (by rw [USize.toNat_toUInt64]; exact hleNat)
    apply congrArg (fun x => some (MemBitExit.found, i0 + x, mem))
    apply UInt64.toNat.inj
    rw [UInt64.toNat_sub_of_le _ _ hle64, USize.toNat_toUInt64, Nat.zero_add,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := nU64.toNat_lt; omega)]

public theorem bit_cpy_eq (desc : MemBitKernelDesc) (i0 nU64 dstStart srcStart : UInt64)
    {dstBase dstOff srcBase srcOff : UInt64} {dst src : BitAddrSpec}
    (mem : ByteArray) (hmem : mem.size < USize.size)
    (hdst : checkAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 dstBase dstOff
      dst.disp dst.off?.isSome dst.off32 = some dstStart)
    (hsrc : checkAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 srcBase srcOff
      src.disp src.off?.isSome src.off32 = some srcStart)
    (hno : checkNoOverlapU64 dstStart srcStart (nU64 <<< desc.width.shift.toUInt64) = true) :
    (let hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
        checkAddrRangeU64_fitU hmem hdst
      let hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
        checkAddrRangeU64_fitU hmem hsrc
      let hremU := bit_rem_lt_usize hmem hfitD
      let hUszD := bit_start_toUSize hmem hfitD
      let hUszS := bit_start_toUSize hmem hfitS
      if dstStart == srcStart then mem
      else membitCpyLoopUSize desc.width dstStart.toUSize srcStart.toUSize
        desc.width.bytes.toUSize nU64.toUSize mem hmem (memWidth_bytes_toUSize desc.width)
        (hUszD ▸ hremU.2 ▸ hfitD) (hUszS ▸ hremU.2 ▸ hfitS)) =
      runMemCpy desc.width dstStart srcStart nU64.toNat mem := by
  dsimp only
  have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
    checkAddrRangeU64_fitU hmem hdst
  have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
    checkAddrRangeU64_fitU hmem hsrc
  have hremU := bit_rem_lt_usize hmem hfitD
  have hUszD := bit_start_toUSize hmem hfitD
  have hUszS := bit_start_toUSize hmem hfitS
  by_cases heq : (dstStart == srcStart) = true
  · simp only [heq, ↓reduceIte]; unfold runMemCpy; simp only [heq, Bool.or_true, ↓reduceIte]
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    have husz : USize.size ≤ 2 ^ 64 := USize.size_le
    have hno' := hno
    rw [u64_shl_width_eq desc.width nU64 (by omega)] at hno'
    rw [runMemCpy_eq_seq desc.width dstStart srcStart nU64.toNat mem hmem hfitD hfitS hno']
    rw [membitCpyLoopUSize_eq_seq desc.width nU64.toNat dstStart.toUSize srcStart.toUSize
      desc.width.bytes.toUSize nU64.toUSize mem hmem (memWidth_bytes_toUSize desc.width) hremU.2]
    congr 1

end LeanQbe.T.FastInterp
