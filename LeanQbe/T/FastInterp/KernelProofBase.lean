/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.MemKernel
public import LeanQbe.T.FastInterp.Pack64VMStep
public import LeanQbe.T.FastInterp.CallBankLiveLemmas
public import LeanQbe.T.FastInterp.FuseLiveLemmas
public import LeanQbe.T.FastInterp.AVMFrameLemmas
public import LeanQbe.T.FastInterp.IndirectScanKernelPath
public import LeanQbe.T.Logic.PeelTactics
import LeanQbe.T.FastInterp.KernelMatchKit

/-!
# Shared FastInterp Kernel Proof Kit (`LeanQbe.T.FastInterp.KernelProofBase`)

Shared state-agnostic proof infrastructure for FastInterp verified stdlib loop kernels
(`MemKernelLemmas`, `Leb128KernelLemmas`, `MemBitKernel*Lemmas`, `ScanKernelLemmas`,
`LimbAddKernelLemmas`):
1. Direct non-call concrete `vmStep0`, `VMSafeSteps`, and `LocalSteps` (`.toPackedStepRel`,
   `.toVMSafeSteps`).
2. Total flat-frame slot reader `getSlotD`, `AVM.frameGet`/`AVM.frameSet`, and dirty `FrameLiveRel`
   bridge `frameLiveRel_getSlotD_eq`.
3. Slice code lookup (`extractSlice_code_props`, `prog_wf_fn_code_bound`, `code_at`, `code_at_pc`),
   `MemWidth.bytes`/`USize` fit lemmas, and `ldPtr_vm`/`stPtr_vm`.
4. State-agnostic counted-loop header and rotated-latch execution (`matchMemHeaders?_exec`,
   `matchMemRotLatch?_exec_raw`).
5. Generic side-table validator soundness combinator (`checkKernelSideTable_sound_of`).
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false

/-! ## 1. Direct Non-Call Concrete VM & `Pack64` Step Algebra -/

/-- Single non-call/non-ret concrete `VM.stepSafeAux` step with empty call stack. -/
public abbrev vmStep0 (P : Prog) (pc : USize) (hi mem : ByteArray)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ins : Instr) (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins) : VM.LoopOut :=
  VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi
    (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hins

/-- Next-PC `.toNat` equation under `Prog.wf P = true` and `pc.toNat + 1 < P.code.size`. -/
public theorem pc_add1_toNat {P : Prog} (hwf : Prog.wf P = true) {pc : USize}
    (hlt : pc.toNat + 1 < P.code.size) : (pc + 1).toNat = pc.toNat + 1 := by
  have hcode : P.code.size < 2 ^ 32 := by
    unfold Prog.wf at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf; exact hwf.1.1.1.2
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % 2 ^ System.Platform.numBits = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [USize.toNat_add, h1,
    Nat.mod_eq_of_lt (by change pc.toNat + 1 < 2 ^ System.Platform.numBits; omega)]

/-- Derive `Frame.SlotOk hi s` from `ns * 8 ≤ hi.size` and `s.toNat < ns`. -/
public theorem slotOk_of_lt {ns : Nat} {hi : ByteArray} (hns : ns * 8 ≤ hi.size)
    {s : Slot} (hs : s.toNat < ns) : Frame.SlotOk hi s := by
  unfold Frame.SlotOk; omega

private theorem stepBank_nonCallRet_aux {P : Prog} {c : BankCfg} {ins0 ins : Instr}
    (hmem : c.mem.size < USize.size) (hhi : c.hi.size < USize.size) (hbank : CallBankOk c.bank)
    (hins0 : VM.InstrSafe P c.toState ins0) (heq : ins0 = ins) (hcr : isCallOrRet ins = false) :
    stepBankAux P P.fns rfl P.callTables rfl P.fnStackBytes rfl P.roBase rfl
      c.pc c.hi c.mem c.bank hmem hhi hbank ins0 hins0 =
      BankOut.ofLoopOut c.bank (vmStep0 P c.pc c.hi c.mem hmem hhi ins
        (instrSafe_nonCallRet_irrel hcr (heq ▸ hins0))) := by
  subst heq; unfold stepBankAux; simp only [hcr, ↓reduceDIte]
  rw [stepBankNonCall_eq_stepSafeAux P P.fns rfl c.pc c.hi c.mem hmem hhi _ hcr]

/-- Lift a single `vmStep0` non-call/non-ret step into `PackedStepRel`. -/
public theorem packedStepRel_one_nonCallRet {P : Prog} {c : BankCfg} {ins : Instr}
    (hpc : c.pc.toNat < P.code.size) (hmem : c.mem.size < USize.size)
    (hhi : c.hi.size < USize.size) (hbank : CallBankOk c.bank)
    (hcode : P.code[c.pc.toNat]'hpc = ins) (hcr : isCallOrRet ins = false)
    (hins : VM.InstrSafe P ⟨c.pc, c.hi, c.mem, [], 0⟩ ins)
    {pc' : USize} {hi' mem' : ByteArray}
    (hstep : vmStep0 P c.pc c.hi c.mem hmem hhi ins hins = .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
    PackedStepRel P c (.next pc' hi' mem' c.bank) := by
  have hc : BankSafe P c :=
    ⟨hpc, hmem, hhi, hbank, by rw [hcode]; exact instrSafe_nonCallRet_irrel hcr hins⟩
  refine .one hc _ ?_
  unfold stepBank; rw [stepBank_nonCallRet_aux hc.hmem hc.hhi hc.hbank hc.hins hcode hcr, hstep]
  rfl

/-- Multi-step concrete `VM.stepSafe` relation (`≥ 1` safe VM steps from `s` to `s'`). -/
public inductive VMSafeSteps (P : Prog) : VM.State → VM.State → Prop where
  | one {s s' : VM.State} (hs : VM.SafeStep P s) :
      VM.stepSafe P s hs = .next s' → VMSafeSteps P s s'
  | trans {s s1 s2 : VM.State} : VMSafeSteps P s s1 → VMSafeSteps P s1 s2 → VMSafeSteps P s s2

/-- Multi-step stack-free intra-function concrete execution (`≥ 1` non-call/non-ret VM steps). -/
public inductive LocalSteps (P : Prog) :
    USize → ByteArray → ByteArray → USize → ByteArray → ByteArray → Prop where
  | one {pc pc' : USize} {hi mem hi' mem' : ByteArray} {ins : Instr}
      (hpc : pc.toNat < P.code.size) (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
      (hcode : P.code[pc.toNat]'hpc = ins) (hcr : isCallOrRet ins = false)
      (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins)
      (hstep : vmStep0 P pc hi mem hmem hhi ins hins = .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
      LocalSteps P pc hi mem pc' hi' mem'
  | trans {pc pc1 pc2 : USize} {hi mem hi1 mem1 hi2 mem2 : ByteArray} :
      LocalSteps P pc hi mem pc1 hi1 mem1 → LocalSteps P pc1 hi1 mem1 pc2 hi2 mem2 →
      LocalSteps P pc hi mem pc2 hi2 mem2

/-- Convert `LocalSteps` into `PackedStepRel` preserving any well-formed `CallBank`. -/
public theorem LocalSteps.toPackedStepRel {P : Prog} {pc pc' : USize}
    {hi mem hi' mem' : ByteArray} (hl : LocalSteps P pc hi mem pc' hi' mem')
    {bank : CallBank} (hbank : CallBankOk bank) :
    PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pc' hi' mem' bank) := by
  induction hl with
  | one hpc hmem hhi hcode hcr hins hstep =>
    exact packedStepRel_one_nonCallRet hpc hmem hhi hbank hcode hcr hins hstep
  | trans _ _ ih1 ih2 => exact PackedStepRel.append ih1 ih2

private theorem stepSafe_of_uget_eq_aux {P : Prog} {s : VM.State} {ins0 ins : Instr}
    (hmem : s.mem.size < USize.size) (hhi : s.hi.size < USize.size)
    (hins0 : VM.InstrSafe P s ins0) (heq : ins0 = ins) (hcr : isCallOrRet ins = false)
    {pc' : USize} {hi' mem' : ByteArray}
    (hstep : vmStep0 P s.pc s.hi s.mem hmem hhi ins
      (instrSafe_nonCallRet_irrel hcr (heq ▸ hins0)) = .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
    (VM.stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩ hmem hhi
      (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins0 hins0).toStepOut =
      .next ⟨pc', hi', mem', s.stk, s.retCount⟩ := by
  subst heq
  obtain ⟨pc1, hi1, mem1, hA, hB⟩ := stepSafeAux_nonCallRet_next s.pc s.hi s.mem
    ⟨s.stk, [], s.retCount, 0⟩ ⟨[], [], 0, 0⟩ hmem hhi
    (fun _ hx => by cases hx) (fun _ hx => by cases hx) ins0 hcr hins0
    (instrSafe_nonCallRet_irrel hcr hins0)
  dsimp only [vmStep0] at hstep; rw [hB] at hstep
  injection hstep with hp hh hm _; subst hp; subst hh; subst hm; rw [hA]

/-- Convert `LocalSteps` into `VMSafeSteps` preserving arbitrary `stk` and `retCount`. -/
public theorem LocalSteps.toVMSafeSteps {P : Prog} {pc pc' : USize}
    {hi mem hi' mem' : ByteArray} (hl : LocalSteps P pc hi mem pc' hi' mem')
    (stk : List VM.SavedFrame) (rc : UInt16) :
    VMSafeSteps P ⟨pc, hi, mem, stk, rc⟩ ⟨pc', hi', mem', stk, rc⟩ := by
  induction hl with
  | @one pc1 pc1' hi1 mem1 hi1' mem1' ins1 hpc hmem hhi hcode hcr hins hstep =>
    have hs : VM.SafeStep P ⟨pc1, hi1, mem1, stk, rc⟩ :=
      ⟨hpc, hmem, hhi, by
        rw [show P.code.uget pc1 hpc = ins1 from hcode]; exact instrSafe_nonCallRet_irrel hcr hins⟩
    exact .one hs (stepSafe_of_uget_eq_aux hs.hmem hs.hhi hs.hins hcode hcr hstep)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-! ## 2. Total Flat-Frame Slot Reader & Dirty-Frame `FrameLiveRel` Bridge -/

/-- Total 64-bit flat-frame slot reader returning `0` when out of bounds. -/
@[expose] public def getSlotD (hi : ByteArray) (s : Slot) : UInt64 :=
  if h : s.toNat * 8 + 7 < hi.size ∧ hi.size < USize.size then Frame.get hi s h.1 h.2 else 0

/-- Relate total `getSlotD` to bounds-checked `Frame.get`. -/
public theorem getSlotD_eq {hi : ByteArray} {s : Slot}
    (hs : Frame.SlotOk hi s) (hhi : hi.size < USize.size) :
    getSlotD hi s = Frame.get hi s hs hhi := by
  have hs' : s.toNat * 8 + 7 < hi.size := hs
  unfold getSlotD; simp only [hs', hhi, and_self, ↓reduceDIte]

/-- Total read-after-write equation for `getSlotD` and `Frame.set`. -/
public theorem getSlotD_set {hi : ByteArray} {d s : Slot} {v : UInt64}
    (hd : Frame.SlotOk hi d) (hhi : hi.size < USize.size) :
    getSlotD (Frame.set hi d v hd hhi) s = if s = d then v else getSlotD hi s := by
  have hsz := Frame.set_size hi d v hd hhi
  have hhi' : (Frame.set hi d v hd hhi).size < USize.size := hsz ▸ hhi
  by_cases heq : s = d
  · subst heq
    have hs' : Frame.SlotOk (Frame.set hi s v hd hhi) s := by
      unfold Frame.SlotOk; rw [hsz]; exact hd
    rw [getSlotD_eq hs' hhi', Frame.get_set_same]; simp
  · simp only [heq, ↓reduceIte]; by_cases hs : s.toNat * 8 + 7 < hi.size
    · have hs' : Frame.SlotOk (Frame.set hi d v hd hhi) s := by
        unfold Frame.SlotOk; rw [hsz]; exact hs
      rw [getSlotD_eq hs' hhi', getSlotD_eq hs hhi,
        Frame.get_set_other hi d s v (Ne.symm heq) hd hs hhi]
    · have hs' : ¬ s.toNat * 8 + 7 < (Frame.set hi d v hd hhi).size := by rw [hsz]; exact hs
      unfold getSlotD; simp only [hs, hs', false_and, ↓reduceDIte]

/-- Size preservation of `Frame.set` registered for `grind`. -/
@[grind =] public theorem frame_set_size (hi : ByteArray) (d : Slot) (v : UInt64)
    (hd : Frame.SlotOk hi d) (hhi : hi.size < USize.size) :
    (Frame.set hi d v hd hhi).size = hi.size :=
  Frame.set_size hi d v hd hhi

/-- Same-slot read-after-write equation for `getSlotD` and `Frame.set`. -/
@[grind =] public theorem getSlotD_set_same {hi : ByteArray} {d : Slot} {v : UInt64}
    (hd : Frame.SlotOk hi d) (hhi : hi.size < USize.size) :
    getSlotD (Frame.set hi d v hd hhi) d = v := by
  simp [getSlotD_set hd hhi]

/-- Distinct-slot read-after-write equation for `getSlotD` and `Frame.set`. -/
@[grind =] public theorem getSlotD_set_ne {hi : ByteArray} {d s : Slot} {v : UInt64}
    (hd : Frame.SlotOk hi d) (hhi : hi.size < USize.size) (hne : s ≠ d) :
    getSlotD (Frame.set hi d v hd hhi) s = getSlotD hi s := by
  simp [getSlotD_set hd hhi, hne]

/-- Opaque flat-frame slot update witness preventing nested `Frame.set` term growth across
multi-instruction straight-line basic blocks. -/
public theorem setSlot_opaque {hi : ByteArray} {d : Slot} {v : UInt64}
    (hd : Frame.SlotOk hi d) (hhi : hi.size < USize.size) :
    ∃ hi' : ByteArray, hi' = Frame.set hi d v hd hhi ∧ hi'.size = hi.size ∧
      ∀ s, getSlotD hi' s = if s = d then v else getSlotD hi s :=
  ⟨Frame.set hi d v hd hhi, rfl, Frame.set_size .., fun _ => getSlotD_set hd hhi⟩

/-- `O(1)` index-based distinctness projection from `List.Pairwise (· ≠ ·) L` without nested
`And.casesOn` destructuring. -/
public theorem list_pairwise_ne_at {α : Type} {L : List α} (h : List.Pairwise (· ≠ ·) L)
    (i j : Nat) (hi : i < L.length) (hj : j < L.length) (hne : i ≠ j) :
    L[i]'hi ≠ L[j]'hj := by
  have hpw := List.pairwise_iff_getElem.mp h
  by_cases hij : i < j
  · exact hpw i j hi hj hij
  · exact (hpw j i hj hi (by omega)).symm

/-- Read-after-write equation for abstract `AVM.frameGet` and `AVM.frameSet`. -/
public theorem frameGet_frameSet {ns : Nat} {xs : List UInt64} {d t : Slot} {v : UInt64}
    (hlen : xs.length = ns) (hd : d.toNat < ns) :
    AVM.frameGet (AVM.frameSet xs d v) t = if t = d then v else AVM.frameGet xs t := by
  unfold AVM.frameGet AVM.frameSet
  by_cases he : t = d
  · subst he; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self (hlen ▸ hd)]
  · simp [he, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (Ne.symm fun h => he (UInt16.toNat.inj h))]

/-- Extract `getSlotD hi s = AVM.frameGet af s` for live slots under `FrameLiveRel`. -/
public theorem frameLiveRel_getSlotD_eq {ns : UInt16} {row : Array Bool}
    {af : List UInt64} {hi : ByteArray} (hrel : FrameLiveRel ns row af hi)
    {s : Slot} (hs : s.toNat < ns.toNat) (hlv : row.getD s.toNat false = true) :
    getSlotD hi s = AVM.frameGet af s := by
  have hok := hrel.slotOk hs
  rw [getSlotD_eq hok hrel.hi_lt_usize]
  exact hrel.get hs hlv hok hrel.hi_lt_usize

/-! ## 3. Slice Code Lookup, `MemWidth`/`USize` Fit & Ptr Load/Store VM Bridges -/

/-- Relate a function's `extractSlice` array entries to `P.code` indices. -/
public theorem extractSlice_code_props {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) :
    ∀ k, k < slice.size →
      fn.entry.toNat + k < P.code.size ∧ P.code[fn.entry.toNat + k]? = slice[k]? := by
  intro k hk
  have hk' : k < fn.codeLen.toNat := by rw [hslice, extractSlice_size] at hk; exact hk
  refine ⟨by omega, ?_⟩
  rw [hslice, Array.getElem?_eq_getElem (by omega),
    Array.getElem?_eq_getElem (by rw [extractSlice_size]; exact hk'), extractSlice_get hk']
  simp [Array.getD, show fn.entry.toNat + k < P.code.size by omega]

/-- Extract `fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size` from `Prog.wf P = true`. -/
public theorem prog_wf_fn_code_bound {P : Prog} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) :
    fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size := by
  unfold Prog.wf at hwf
  simp only [Bool.and_eq_true, Array.all_eq_true] at hwf
  obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
  have h := hwf.2 idx hidx
  simp only [decide_eq_true_eq] at h
  exact h.1.1.2

/-- Lookup `P.code[fn.entry.toNat + k]` from `slice[k]? = some ins`. -/
public theorem code_at {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {ins : Instr} (hget : slice[k]? = some ins) :
    ∃ h : fn.entry.toNat + k < P.code.size, P.code[fn.entry.toNat + k]'h = ins := by
  have hk : k < slice.size :=
    Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at hget
  have hcb := hcode k hk
  refine ⟨hcb.1, ?_⟩
  have h1 : P.code[fn.entry.toNat + k]? = some ins := by rw [hcb.2, hget]
  rw [Array.getElem?_eq_getElem hcb.1] at h1
  exact Option.some.inj h1

/-- Lookup `P.code[pc.toNat]` from `pc.toNat = fn.entry.toNat + k` and `slice[k]? = some ins`. -/
public theorem code_at_pc {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    {k : Nat} {ins : Instr} {pc : USize}
    (hpc : pc.toNat = fn.entry.toNat + k) (hget : slice[k]? = some ins) :
    ∃ h : pc.toNat < P.code.size, P.code[pc.toNat]'h = ins := by
  obtain ⟨hlt, heq⟩ := code_at hcode hget
  exact ⟨hpc ▸ hlt, by simp only [hpc, heq]⟩

/-- Bounds on `MemWidth.bytes` (`1 ≤ w.bytes ≤ 8`). -/
public theorem memWidth_bytes_bounds (w : MemWidth) : 1 ≤ w.bytes ∧ w.bytes ≤ 8 := by
  cases w <;> decide

/-- Exact `USize` addition for `off + w.bytes.toUSize` when `off.toNat + w.bytes ≤ sz`. -/
public theorem usize_add_memWidth_bytes {off : USize} {w : MemWidth} {sz : Nat}
    (hsz : sz < USize.size) (hfit : off.toNat + w.bytes ≤ sz) :
    (off + w.bytes.toUSize).toNat = off.toNat + w.bytes := by
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  have hsz2 : sz < 2 ^ System.Platform.numBits := hsz
  have hw := memWidth_bytes_bounds w
  have hwN : w.bytes.toUSize.toNat = w.bytes := by
    change w.bytes % USize.size = w.bytes; exact Nat.mod_eq_of_lt (by omega)
  rw [USize.toNat_add, hwN, Nat.mod_eq_of_lt (by omega)]

/-- Convert a `MemWidth.w4` byte-range fit hypothesis into `off.toNat + 3 < sz`. -/
public theorem memWidth_w4_fit {off : USize} {aVal : UInt64} {sz : Nat}
    (heq : off = aVal.toUSize) (hfit : aVal.toUSize.toNat + MemWidth.w4.bytes ≤ sz) :
    off.toNat + 3 < sz := by
  subst heq; simp only [MemWidth.bytes] at hfit; omega

/-- Convert a `MemWidth.w8` byte-range fit hypothesis into `off.toNat + 7 < sz`. -/
public theorem memWidth_w8_fit {off : USize} {aVal : UInt64} {sz : Nat}
    (heq : off = aVal.toUSize) (hfit : aVal.toUSize.toNat + MemWidth.w8.bytes ≤ sz) :
    off.toNat + 7 < sz := by
  subst heq; simp only [MemWidth.bytes] at hfit; omega

/-- Proof-irrelevant offset congruence for `ld1`. -/
public theorem ld1_off_congr {mem : ByteArray} {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat < mem.size) (h2 : off2.toNat < mem.size) :
    ld1 mem off1 h1 = ld1 mem off2 h2 := by subst heq; rfl

/-- Proof-irrelevant offset congruence for `ld4`. -/
public theorem ld4_off_congr {mem : ByteArray} {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat + 3 < mem.size) (h2 : off2.toNat + 3 < mem.size)
    {hsz : mem.size < USize.size} :
    ld4 mem off1 h1 hsz = ld4 mem off2 h2 hsz := by subst heq; rfl

/-- Proof-irrelevant offset congruence for `ld8`. -/
public theorem ld8_off_congr {mem : ByteArray} {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat + 7 < mem.size) (h2 : off2.toNat + 7 < mem.size)
    {hsz : mem.size < USize.size} :
    ld8 mem off1 h1 hsz = ld8 mem off2 h2 hsz := by subst heq; rfl

/-- Proof-irrelevant offset congruence for `st1`. -/
public theorem st1_off_congr {mem : ByteArray} {off1 off2 : USize} {v : UInt64}
    (heq : off1 = off2) (h1 : off1.toNat < mem.size) (h2 : off2.toNat < mem.size) :
    st1 mem off1 v h1 = st1 mem off2 v h2 := by subst heq; rfl

/-- Proof-irrelevant offset congruence for `st4`. -/
public theorem st4_off_congr {mem : ByteArray} {off1 off2 : USize} {v : UInt64}
    (heq : off1 = off2) (h1 : off1.toNat + 3 < mem.size) (h2 : off2.toNat + 3 < mem.size)
    {hsz : mem.size < USize.size} :
    st4 mem off1 v h1 hsz = st4 mem off2 v h2 hsz := by subst heq; rfl

/-- Proof-irrelevant offset congruence for `st8`. -/
public theorem st8_off_congr {mem : ByteArray} {off1 off2 : USize} {v : UInt64}
    (heq : off1 = off2) (h1 : off1.toNat + 7 < mem.size) (h2 : off2.toNat + 7 < mem.size)
    {hsz : mem.size < USize.size} :
    st8 mem off1 v h1 hsz = st8 mem off2 v h2 hsz := by subst heq; rfl

/-- Construct the pointer-load `Instr` for `MemWidth` (`ld1`/`ld4`/`ld8`). -/
@[expose] public def mkLdPtr (w : MemWidth) (d a : Slot) (mask : UInt64) : Instr :=
  match w with | .w1 => .ld1 d a mask | .w4 => .ld4 d a mask | .w8 => .ld8 d a mask

/-- Construct the pointer-store `Instr` for `MemWidth` (`st1`/`st4`/`st8`). -/
@[expose] public def mkStPtr (w : MemWidth) (v a : Slot) : Instr :=
  match w with | .w1 => .st1 v a | .w4 => .st4 v a | .w8 => .st8 v a

/-- Concrete `vmStep0` execution lemma for `mkLdPtr w d a mask`. -/
public theorem ldPtr_vm {P : Prog} {pc : USize} {hi mem : ByteArray}
    {w : MemWidth} {d a : Slot} {mask : UInt64} {aU : USize}
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (haEq : (Frame.get hi a ha hhi).toUSize = aU) (hfit : aU.toNat + w.bytes ≤ mem.size) :
    ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (mkLdPtr w d a mask),
      vmStep0 P pc hi mem hmem hhi (mkLdPtr w d a mask) hins =
        .next (pc + 1) (Frame.set hi d (loadWidthBA w mem aU hfit hmem &&& mask) hd hhi)
          mem ⟨[], [], 0, 0⟩ := by
  cases w <;> simp only [MemWidth.bytes] at hfit <;>
    refine ⟨⟨hd, ha, fun _ _ => by dsimp only; rw [haEq]; omega⟩, ?_⟩ <;>
    dsimp only [mkLdPtr, vmStep0, VM.stepSafeAux, loadWidthBA]
  · rw [ld1_congr haEq _ (by omega)]
  · rw [ld4_congr haEq _ (by omega) hmem]
  · rw [ld8_congr haEq _ (by omega) hmem]

/-- Concrete `vmStep0` execution lemma for `mkStPtr w v a`. -/
public theorem stPtr_vm {P : Prog} {pc : USize} {hi mem : ByteArray}
    {w : MemWidth} {v a : Slot} {aU : USize}
    (hv : Frame.SlotOk hi v) (ha : Frame.SlotOk hi a)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (haEq : (Frame.get hi a ha hhi).toUSize = aU) (hfit : aU.toNat + w.bytes ≤ mem.size) :
    ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (mkStPtr w v a),
      vmStep0 P pc hi mem hmem hhi (mkStPtr w v a) hins =
        .next (pc + 1) hi (storeWidthBA w mem aU (getSlotD hi v) hfit hmem) ⟨[], [], 0, 0⟩ := by
  cases w <;> simp only [MemWidth.bytes] at hfit <;>
    refine ⟨⟨hv, ha, fun _ _ => by dsimp only; rw [haEq]; omega⟩, ?_⟩ <;>
    dsimp only [mkStPtr, vmStep0, VM.stepSafeAux, storeWidthBA] <;>
    (try simp only [Bool.false_eq_true, ↓reduceDIte]) <;>
    rw [getSlotD_eq hv hhi] <;> congr 1
  · exact st1_congr _ haEq _ (by omega)
  · exact st4_congr _ haEq _ (by omega) hmem
  · exact st8_congr _ haEq _ (by omega) hmem

/-! ## 4. State-Agnostic Counted-Loop Header & Rotated-Latch Execution -/

/-- Evaluate unsigned `<` / `≤` (`o = 2 ∨ o = 3`) in `VM.vmEvalCmp` via `loopCond`. -/
public theorem vmEvalCmp_ult_ule {o : CmpCode} (ho : o = 2 ∨ o = 3) (sh : UInt8)
    (a b : UInt64) : VM.vmEvalCmp o sh a b = (loopCond (o == 3) a b).toUInt64 := by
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

/-- Evaluate unsigned `<` (`o = 2`) in `VM.vmEvalCmp`. -/
public theorem vmEvalCmp_ult (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 2 sh a b = (decide (a < b)).toUInt64 := by
  simpa [loopCond] using vmEvalCmp_ult_ule (Or.inl rfl) sh a b

/-- Evaluate a `MemLim` bound against flat frame `hi`. -/
@[expose] public def evalLimSlotD (lim : MemLim) (hi : ByteArray) : UInt64 :=
  match lim with | .imm v => v | .slot s => getSlotD hi s

/-- Build a `.cmp` or `.cmpI` instruction comparing `sIdx` with `lim`. -/
@[expose] public def cmpLimInstr (o : CmpCode) (hCmp sIdx : Slot) (lim : MemLim)
    (sh : UInt8) : Instr :=
  match lim with | .slot sL => .cmp o hCmp sIdx sL sh | .imm v => .cmpI o hCmp sIdx v sh

section HeaderLatch
variable {P : Prog} {fn : FnInfo} {slice : Array Instr} {ns : Nat} {hi mem : ByteArray}
  {pc : USize}

/-- Execute a 2-instruction `cmp`/`cmpI` + `jnz`/`jeqI 0` loop test in `LocalSteps`. -/
public theorem cmp_branch_exec {hdr : Nat} {o : CmpCode} {hCmp sIdx : Slot} {lim : MemLim}
    {sh : UInt8} {tgtPc : UInt32} {isJeq0 : Bool} (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : ns * 8 ≤ hi.size) (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (ho : o = 2 ∨ o = 3) (hhdr : hdr + 1 < slice.size)
    (htgtGe : fn.entry.toNat ≤ tgtPc.toNat) (hfallLt : hdr + 2 < slice.size)
    (hsIdx : sIdx.toNat < ns) (hcmp : hCmp.toNat < ns)
    (hlim : ∀ sL, lim = .slot sL → sL.toNat < ns)
    (hins0 : slice[hdr]? = some (cmpLimInstr o hCmp sIdx lim sh))
    (hins1 : slice[hdr + 1]? = some (if isJeq0 then .jeqI hCmp 0 tgtPc else .jnz hCmp tgtPc))
    (hpc : pc.toNat = fn.entry.toNat + hdr) :
    ∃ pc' hi', pc'.toNat = fn.entry.toNat +
      (if loopCond (o == 3) (getSlotD hi sIdx) (evalLimSlotD lim hi)
       then (if isJeq0 then hdr + 2 else tgtPc.toNat - fn.entry.toNat)
       else (if isJeq0 then tgtPc.toNat - fn.entry.toNat else hdr + 2)) ∧
      LocalSteps P pc hi mem pc' hi' mem ∧ hi'.size = hi.size ∧
      (∀ s : Slot, s.toNat < ns → some hCmp ≠ some s → getSlotD hi' s = getSlotD hi s) := by
  have hpc1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (hdr + 1) hhdr).1; omega
  have hpc2Lt : (pc + 1).toNat + 1 < P.code.size := by
    rw [pc_add1_toNat hwf hpc1Lt]; have := (hcode (hdr + 2) hfallLt).1; omega
  have hpc1Eq : (pc + 1).toNat = fn.entry.toNat + (hdr + 1) := by
    rw [pc_add1_toNat hwf hpc1Lt, hpc]; omega
  obtain ⟨hpc0, hcode0⟩ := code_at_pc hcode hpc hins0
  obtain ⟨hpc1, hcode1⟩ := code_at_pc hcode hpc1Eq hins1
  have hcmpOk := slotOk_of_lt hns hcmp
  let cond := loopCond (o == 3) (getSlotD hi sIdx) (evalLimSlotD lim hi)
  let hi1 := Frame.set hi hCmp cond.toUInt64 hcmpOk hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size ..
  have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
  have hstep1 : LocalSteps P pc hi mem (pc + 1) hi1 mem := by
    cases lim with
    | slot sL =>
      refine .one hpc0 hmem hhi hcode0 rfl
        ⟨hcmpOk, slotOk_of_lt hns hsIdx, slotOk_of_lt hns (hlim sL rfl)⟩ ?_
      dsimp only [cmpLimInstr, vmStep0, VM.stepSafeAux, hi1, cond, evalLimSlotD]
      rw [← getSlotD_eq (slotOk_of_lt hns hsIdx) hhi,
        ← getSlotD_eq (slotOk_of_lt hns (hlim sL rfl)) hhi, vmEvalCmp_ult_ule ho sh]
    | imm v =>
      refine .one hpc0 hmem hhi hcode0 rfl ⟨hcmpOk, slotOk_of_lt hns hsIdx⟩ ?_
      dsimp only [cmpLimInstr, vmStep0, VM.stepSafeAux, hi1, cond, evalLimSlotD]
      rw [← getSlotD_eq (slotOk_of_lt hns hsIdx) hhi, vmEvalCmp_ult_ule ho sh]
  have hcmpOk1 : Frame.SlotOk hi1 hCmp := by unfold Frame.SlotOk; rw [hsz1]; exact hcmpOk
  have hg1 : Frame.get hi1 hCmp hcmpOk1 hhi1 = cond.toUInt64 := Frame.get_set_same ..
  have hag : ∀ s : Slot, s.toNat < ns → some hCmp ≠ some s → getSlotD hi1 s = getSlotD hi s :=
    fun s _ hne => by
      rw [getSlotD_set hcmpOk hhi]; simp [show s ≠ hCmp from fun h => hne (by rw [h])]
  cases isJeq0 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcode1 ⊢
    refine ⟨if (cond.toUInt64 != 0) = true then tgtPc.toUSize else pc + 1 + 1, hi1, ?_,
      .trans hstep1 (.one hpc1 hmem hhi1 hcode1 rfl hcmpOk1 (by
        dsimp only [vmStep0, VM.stepSafeAux]; rw [hg1])), hsz1, hag⟩
    dsimp only [cond]
    by_cases hc : loopCond (o == 3) (getSlotD hi sIdx) (evalLimSlotD lim hi) = true
    · simp only [hc, show (true.toUInt64 != 0) = true by decide, ↓reduceIte, UInt32.toNat_toUSize]
      omega
    · simp only [Bool.eq_false_iff.mpr hc, show (false.toUInt64 != 0) = false by decide,
        Bool.false_eq_true, ↓reduceIte]; rw [pc_add1_toNat hwf hpc2Lt, hpc1Eq]; omega
  | true =>
    simp only [↓reduceIte] at hcode1 ⊢
    refine ⟨if (cond.toUInt64 == 0) = true then tgtPc.toUSize else pc + 1 + 1, hi1, ?_,
      .trans hstep1 (.one hpc1 hmem hhi1 hcode1 rfl hcmpOk1 (by
        dsimp only [vmStep0, VM.stepSafeAux]; rw [hg1])), hsz1, hag⟩
    dsimp only [cond]
    by_cases hc : loopCond (o == 3) (getSlotD hi sIdx) (evalLimSlotD lim hi) = true
    · simp only [hc, show (true.toUInt64 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [pc_add1_toNat hwf hpc2Lt, hpc1Eq]; omega
    · simp only [Bool.eq_false_iff.mpr hc, show (false.toUInt64 == 0) = true by decide,
        Bool.false_eq_true, ↓reduceIte, UInt32.toNat_toUSize]; omega

/-- Execute a single `.jult` or `.juge` compare-and-branch instruction in `LocalSteps`. -/
public theorem jcmp_step {off : Nat} {a b : Slot} {tgtPc : UInt32} {isJuge : Bool}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : ns * 8 ≤ hi.size) (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hoff1 : off + 1 < slice.size) (hge : fn.entry.toNat ≤ tgtPc.toNat)
    (ha : a.toNat < ns) (hb : b.toNat < ns)
    (hins : slice[off]? = some (if isJuge then .juge a b tgtPc else .jult a b tgtPc))
    (hpc : pc.toNat = fn.entry.toNat + off) :
    ∃ pc', pc'.toNat = fn.entry.toNat +
      (if (if isJuge then decide (getSlotD hi b ≤ getSlotD hi a)
           else decide (getSlotD hi a < getSlotD hi b))
       then tgtPc.toNat - fn.entry.toNat else off + 1) ∧ LocalSteps P pc hi mem pc' hi mem := by
  have hpc1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (off + 1) hoff1).1; omega
  obtain ⟨hpc0, hcode0⟩ := code_at_pc hcode hpc hins
  cases isJuge <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcode0 ⊢
  · refine ⟨if getSlotD hi a < getSlotD hi b then tgtPc.toUSize else pc + 1, ?_,
      .one hpc0 hmem hhi hcode0 rfl ⟨slotOk_of_lt hns ha, slotOk_of_lt hns hb⟩ (by
        dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq (slotOk_of_lt hns ha) hhi, ← getSlotD_eq (slotOk_of_lt hns hb) hhi])⟩
    by_cases hlt : getSlotD hi a < getSlotD hi b <;>
      simp [hlt, UInt32.toNat_toUSize, pc_add1_toNat hwf hpc1Lt, hpc] <;> omega
  · refine ⟨if getSlotD hi b ≤ getSlotD hi a then tgtPc.toUSize else pc + 1, ?_,
      .one hpc0 hmem hhi hcode0 rfl ⟨slotOk_of_lt hns ha, slotOk_of_lt hns hb⟩ (by
        dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq (slotOk_of_lt hns ha) hhi, ← getSlotD_eq (slotOk_of_lt hns hb) hhi])⟩
    by_cases hle : getSlotD hi b ≤ getSlotD hi a <;>
      simp [hle, UInt32.toNat_toUSize, pc_add1_toNat hwf hpc1Lt, hpc] <;> omega

/-- Execute any top-tested loop header recognized by `matchMemHeaders?` in `LocalSteps`. -/
public theorem matchMemHeaders?_exec {hdr : Nat} {hinfo : MemHeaderInfo}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : ns * 8 ≤ hi.size) (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hmemL : hinfo ∈ matchMemHeaders? fn.entry.toNat slice hdr)
    (hsIdx : hinfo.sIdx.toNat < ns) (hlimLt : ∀ sL, hinfo.lim = .slot sL → sL.toNat < ns)
    (hcmpLt : ∀ hc, hinfo.hCmp? = some hc → hc.toNat < ns) (hpc : pc.toNat = fn.entry.toNat + hdr) :
    hdr < slice.size ∧ hinfo.bodyOff < slice.size ∧ hinfo.exitOff < slice.size ∧
      ∃ pc' hi', pc'.toNat = fn.entry.toNat +
        (if loopCond hinfo.inclusive (getSlotD hi hinfo.sIdx) (evalLimSlotD hinfo.lim hi)
         then hinfo.bodyOff else hinfo.exitOff) ∧
        LocalSteps P pc hi mem pc' hi' mem ∧ hi'.size = hi.size ∧
        (∀ s : Slot, s.toNat < ns → hinfo.hCmp? ≠ some s → getSlotD hi' s = getSlotD hi s) := by
  let Goal := hdr < slice.size ∧ hinfo.bodyOff < slice.size ∧ hinfo.exitOff < slice.size ∧
      ∃ pc' hi', pc'.toNat = fn.entry.toNat +
        (if loopCond hinfo.inclusive (getSlotD hi hinfo.sIdx) (evalLimSlotD hinfo.lim hi)
         then hinfo.bodyOff else hinfo.exitOff) ∧
        LocalSteps P pc hi mem pc' hi' mem ∧ hi'.size = hi.size ∧
        (∀ s : Slot, s.toNat < ns → hinfo.hCmp? ≠ some s → getSlotD hi' s = getSlotD hi s)
  have hjcmpHdr : ∀ (isJuge : Bool) (a b : Slot) (tgtPc : UInt32),
      slice[hdr]? = some (if isJuge then .juge a b tgtPc else .jult a b tgtPc) →
      fn.entry.toNat ≤ tgtPc.toNat → tgtPc.toNat - fn.entry.toNat < slice.size →
      hdr + 1 < slice.size →
      hinfo ∈ (let tOff := tgtPc.toNat - fn.entry.toNat; let fOff := hdr + 1
        (if (if isJuge then fOff else tOff) != hdr then
          [MemHeaderInfo.mk a (.slot b) false none (if isJuge then fOff else tOff)
            (if isJuge then tOff else fOff)] else []) ++
        (if (if isJuge then tOff else fOff) != hdr then
          [MemHeaderInfo.mk b (.slot a) true none (if isJuge then tOff else fOff)
            (if isJuge then fOff else tOff)] else [])) → Goal := by
    intro isJuge a b tgtPc hget hge htLt hfLt hm
    cases isJuge <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hget hm
    · rcases hm with hm | hm <;> (split at hm; rotate_left; simp at hm)
      · simp only [List.mem_singleton] at hm; subst hm
        obtain ⟨pc', hpc', hst⟩ := jcmp_step (isJuge := false) hwf hcode hns hhi hmem
          hfLt hge hsIdx (hlimLt b rfl) hget hpc
        exact ⟨by omega, htLt, hfLt, pc', hi, hpc', hst, rfl, fun _ _ _ => rfl⟩
      · simp only [List.mem_singleton] at hm; subst hm
        obtain ⟨pc', hpc', hst⟩ := jcmp_step (isJuge := false) hwf hcode hns hhi hmem
          hfLt hge (hlimLt a rfl) hsIdx hget hpc
        refine ⟨by omega, hfLt, htLt, pc', hi, ?_, hst, rfl, fun _ _ _ => rfl⟩
        unfold loopCond evalLimSlotD; by_cases h : getSlotD hi a < getSlotD hi b
        · have hn := (u64_not_le_iff_lt ..).mpr h; simp [h, hn] at hpc' ⊢; exact hpc'
        · have hl := (u64_not_lt_iff_le ..).mp h; simp [h, hl] at hpc' ⊢; exact hpc'
    · rcases hm with hm | hm <;> (split at hm; rotate_left; simp at hm)
      · simp only [List.mem_singleton] at hm; subst hm
        obtain ⟨pc', hpc', hst⟩ := jcmp_step (isJuge := true) hwf hcode hns hhi hmem
          hfLt hge hsIdx (hlimLt b rfl) hget hpc
        refine ⟨by omega, hfLt, htLt, pc', hi, ?_, hst, rfl, fun _ _ _ => rfl⟩
        unfold loopCond evalLimSlotD; by_cases h : getSlotD hi b ≤ getSlotD hi a
        · have hn : ¬ (getSlotD hi a < getSlotD hi b) :=
            fun hl => (u64_not_le_iff_lt ..).mpr hl h
          simp [h, hn] at hpc' ⊢; exact hpc'
        · have hl := (u64_not_le_iff_lt ..).mp h; simp [h, hl] at hpc' ⊢; exact hpc'
      · simp only [List.mem_singleton] at hm; subst hm
        obtain ⟨pc', hpc', hst⟩ := jcmp_step (isJuge := true) hwf hcode hns hhi hmem
          hfLt hge (hlimLt a rfl) hsIdx hget hpc
        exact ⟨by omega, htLt, hfLt, pc', hi, hpc', hst, rfl, fun _ _ _ => rfl⟩
  have hnil : ∀ {l : List MemHeaderInfo}, l = [] → hinfo ∈ l → False := by
    rintro _ rfl hm; cases hm
  have hcmpCase : ∀ (o : CmpCode) (hCmp sIdx : Slot) (lim : MemLim) (sh : UInt8), (o = 2 ∨ o = 3) →
      slice[hdr]? = some (cmpLimInstr o hCmp sIdx lim sh) →
      hinfo ∈ (match slice[hdr + 1]? with
        | some (.jnz cSlot bodyPc) =>
          if cSlot == hCmp && fn.entry.toNat ≤ bodyPc.toNat then
            if bodyPc.toNat - fn.entry.toNat < slice.size && hdr + 2 < slice.size &&
                bodyPc.toNat - fn.entry.toNat != hdr then
              [MemHeaderInfo.mk sIdx lim (o == 3) (some hCmp) (bodyPc.toNat - fn.entry.toNat)
                (hdr + 2)]
            else [] else []
        | some (.jeqI cSlot 0 exitPc) =>
          if cSlot == hCmp && fn.entry.toNat ≤ exitPc.toNat then
            if hdr + 2 < slice.size && exitPc.toNat - fn.entry.toNat < slice.size &&
                hdr + 2 != hdr then
              [MemHeaderInfo.mk sIdx lim (o == 3) (some hCmp) (hdr + 2)
                (exitPc.toNat - fn.entry.toNat)]
            else [] else []
        | _ => []) → Goal := by
    intro o hCmp sIdx lim sh ho hget0 hm
    rcases hget1 : slice[hdr + 1]? with _ | ins1 <;> rw [hget1] at hm
    · exact False.elim (hnil rfl hm)
    cases ins1 <;> (try dsimp only at hm) <;> try exact False.elim (hnil rfl hm)
    case jnz cSlot bodyPc =>
      by_cases hc2 : (cSlot == hCmp && decide (fn.entry.toNat ≤ bodyPc.toNat)) = true; rotate_left
      · rw [ite_eq_right hc2] at hm; exact False.elim (hnil rfl hm)
      rw [ite_eq_left hc2] at hm
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
      by_cases hc3 : (decide (bodyPc.toNat - fn.entry.toNat < slice.size) &&
          decide (hdr + 2 < slice.size) && (bodyPc.toNat - fn.entry.toNat != hdr)) = true
      rotate_left; · rw [ite_eq_right hc3] at hm; exact False.elim (hnil rfl hm)
      rw [ite_eq_left hc3] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc3
      simp only [List.mem_singleton] at hm; subst hm; obtain ⟨rfl, hge⟩ := hc2
      exact ⟨by omega, hc3.1.1, hc3.1.2, cmp_branch_exec (lim := lim) (isJeq0 := false) hwf hcode
        hns hhi hmem ho (by omega) hge hc3.1.2 hsIdx (hcmpLt cSlot rfl) hlimLt hget0 hget1 hpc⟩
    case jeqI cSlot imm0 exitPc =>
      by_cases himm : imm0 = 0
      · subst himm
        change hinfo ∈ (if (cSlot == hCmp && decide (fn.entry.toNat ≤ exitPc.toNat)) = true then
          if (decide (hdr + 2 < slice.size) &&
              decide (exitPc.toNat - fn.entry.toNat < slice.size) &&
              (hdr + 2 != hdr)) = true then
            [MemHeaderInfo.mk sIdx lim (o == 3) (some hCmp) (hdr + 2)
              (exitPc.toNat - fn.entry.toNat)]
          else [] else []) at hm
        by_cases hc2 : (cSlot == hCmp && decide (fn.entry.toNat ≤ exitPc.toNat)) = true; rotate_left
        · rw [ite_eq_right hc2] at hm; exact False.elim (hnil rfl hm)
        rw [ite_eq_left hc2] at hm
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
        by_cases hc3 : (decide (hdr + 2 < slice.size) &&
            decide (exitPc.toNat - fn.entry.toNat < slice.size) && (hdr + 2 != hdr)) = true
        rotate_left; · rw [ite_eq_right hc3] at hm; exact False.elim (hnil rfl hm)
        rw [ite_eq_left hc3] at hm
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc3
        simp only [List.mem_singleton] at hm; subst hm; obtain ⟨rfl, hge⟩ := hc2
        exact ⟨by omega, hc3.1.1, hc3.1.2, cmp_branch_exec (lim := lim) (isJeq0 := true) hwf hcode
          hns hhi hmem ho (by omega) hge hc3.1.1 hsIdx (hcmpLt cSlot rfl) hlimLt hget0 hget1 hpc⟩
      · have hne : ¬ (imm0 = 0) := himm
        cases imm0 with | ofBitVec bv =>
        cases bv with | ofFin f =>
        cases f with | mk v hv =>
        cases v with
        | zero => exact absurd rfl hne
        | succ _ => exact False.elim (hnil rfl hm)
  rcases hget0 : slice[hdr]? with _ | ins0
  · unfold matchMemHeaders? at hmemL; rw [hget0] at hmemL; exact False.elim (hnil rfl hmemL)
  unfold matchMemHeaders? at hmemL; rw [hget0] at hmemL
  cases ins0 <;> (try dsimp only at hmemL) <;> try exact False.elim (hnil rfl hmemL)
  case jult a b tgtPc =>
    by_cases hc1 : (decide (fn.entry.toNat ≤ tgtPc.toNat) && (a != b)) = true; rotate_left
    · rw [ite_eq_right hc1] at hmemL; exact False.elim (hnil rfl hmemL)
    rw [ite_eq_left hc1] at hmemL
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc1
    by_cases hc2 : (decide (tgtPc.toNat - fn.entry.toNat < slice.size) &&
        decide (hdr + 1 < slice.size)) = true; rotate_left
    · rw [ite_eq_right hc2] at hmemL; exact False.elim (hnil rfl hmemL)
    rw [ite_eq_left hc2] at hmemL; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
    exact hjcmpHdr false a b tgtPc hget0 hc1.1 hc2.1 hc2.2 hmemL
  case juge a b tgtPc =>
    by_cases hc1 : (decide (fn.entry.toNat ≤ tgtPc.toNat) && (a != b)) = true; rotate_left
    · rw [ite_eq_right hc1] at hmemL; exact False.elim (hnil rfl hmemL)
    rw [ite_eq_left hc1] at hmemL
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc1
    by_cases hc2 : (decide (tgtPc.toNat - fn.entry.toNat < slice.size) &&
        decide (hdr + 1 < slice.size)) = true; rotate_left
    · rw [ite_eq_right hc2] at hmemL; exact False.elim (hnil rfl hmemL)
    rw [ite_eq_left hc2] at hmemL; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
    exact hjcmpHdr true a b tgtPc hget0 hc1.1 hc2.1 hc2.2 hmemL
  case cmp o hCmp sIdx sLim sh =>
    by_cases hc1 : (((o == 2 || o == 3) && sIdx != sLim && hCmp != sIdx) && hCmp != sLim) = true
    rotate_left; · rw [ite_eq_right hc1] at hmemL; exact False.elim (hnil rfl hmemL)
    rw [ite_eq_left hc1] at hmemL
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hc1
    exact hcmpCase o hCmp sIdx (.slot sLim) sh hc1.1.1.1 hget0 hmemL
  case cmpI o hCmp sIdx limVal sh =>
    by_cases hc1 : ((o == 2 || o == 3) && hCmp != sIdx) = true
    rotate_left; · rw [ite_eq_right hc1] at hmemL; exact False.elim (hnil rfl hmemL)
    rw [ite_eq_left hc1] at hmemL
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hc1
    exact hcmpCase o hCmp sIdx (.imm limVal) sh hc1.1 hget0 hmemL

/-- State-agnostic execution lemma for any rotated loop latch recognized by `matchMemRotLatch?`. -/
public theorem matchMemRotLatch?_exec_raw {hdr latch : Nat} {linfo : MemRotLatchInfo}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : ns * 8 ≤ hi.size) (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (hsIdx : linfo.sIdx.toNat < ns) (hlimLt : ∀ sL, linfo.lim = .slot sL → sL.toNat < ns)
    (hcmpLt : ∀ hc, linfo.hCmp? = some hc → hc.toNat < ns)
    (hpc : pc.toNat = fn.entry.toNat + linfo.latchOff) :
    linfo.latchOff < slice.size ∧ linfo.exitOff < slice.size ∧ hdr ≤ linfo.latchOff ∧
      ∃ pc' hi', pc'.toNat = fn.entry.toNat +
        (if loopCond linfo.inclusive (getSlotD hi' linfo.sIdx) (evalLimSlotD linfo.lim hi')
         then hdr else linfo.exitOff) ∧
        LocalSteps P pc hi mem pc' hi' mem ∧ hi'.size = hi.size ∧
        (linfo.isIncJlt = true →
          linfo.hCmp? = none ∧
          hi' = Frame.set hi linfo.sIdx (getSlotD hi linfo.sIdx + 1)
            (slotOk_of_lt hns hsIdx) hhi) ∧
        (linfo.isIncJlt = false → linfo.hCmp? = none → hi' = hi) ∧
        (linfo.isIncJlt = false → ∀ hCmp, linfo.hCmp? = some hCmp →
          ∀ s : Slot, s.toNat < ns → some hCmp ≠ some s → getSlotD hi' s = getSlotD hi s) := by
  let Goal := linfo.latchOff < slice.size ∧ linfo.exitOff < slice.size ∧ hdr ≤ linfo.latchOff ∧
      ∃ pc' hi', pc'.toNat = fn.entry.toNat +
        (if loopCond linfo.inclusive (getSlotD hi' linfo.sIdx) (evalLimSlotD linfo.lim hi')
         then hdr else linfo.exitOff) ∧
        LocalSteps P pc hi mem pc' hi' mem ∧ hi'.size = hi.size ∧
        (linfo.isIncJlt = true →
          linfo.hCmp? = none ∧
          hi' = Frame.set hi linfo.sIdx (getSlotD hi linfo.sIdx + 1)
            (slotOk_of_lt hns hsIdx) hhi) ∧
        (linfo.isIncJlt = false → linfo.hCmp? = none → hi' = hi) ∧
        (linfo.isIncJlt = false → ∀ hCmp, linfo.hCmp? = some hCmp →
          ∀ s : Slot, s.toNat < ns → some hCmp ≠ some s → getSlotD hi' s = getSlotD hi s)
  have hjcmpL : ∀ (isJuge : Bool) (a b : Slot) (backPc : UInt32), hdr ≤ latch →
      slice[latch]? = some (if isJuge then .juge a b backPc else .jult a b backPc) →
      fn.entry.toNat ≤ backPc.toNat → backPc.toNat - fn.entry.toNat = hdr → latch + 1 < slice.size →
      linfo = MemRotLatchInfo.mk (if isJuge then b else a) (.slot (if isJuge then a else b))
        isJuge none latch (latch + 1) false → Goal := by
    intro isJuge a b backPc hleH hget hge hsub hlt rfl
    dsimp only at hpc
    have ha : a.toNat < ns := by
      cases isJuge with | false => exact hsIdx | true => exact hlimLt a rfl
    have hb : b.toNat < ns := by
      cases isJuge with | false => exact hlimLt b rfl | true => exact hsIdx
    obtain ⟨pc', hpc', hstep⟩ :=
      jcmp_step (isJuge := isJuge) hwf hcode hns hhi hmem hlt hge ha hb hget hpc
    refine ⟨Nat.lt_of_succ_lt hlt, hlt, hleH, pc', hi, ?_, hstep, rfl,
      (fun h => by cases h), (fun _ _ => rfl), (fun _ _ h => by cases h)⟩
    rw [hsub] at hpc'; cases isJuge <;> exact hpc'
  have hcmpL : ∀ (o : CmpCode) (hCmp sIdx : Slot) (lim : MemLim) (sh : UInt8), hdr ≤ latch →
      (o = 2 ∨ o = 3) → hCmp ≠ sIdx → (∀ sL, lim = .slot sL → hCmp ≠ sL) → latch + 2 < slice.size →
      slice[latch]? = some (cmpLimInstr o hCmp sIdx lim sh) →
      (match slice[latch + 1]? with
        | some (.jnz cSlot backPc) =>
          if cSlot == hCmp && fn.entry.toNat ≤ backPc.toNat && backPc.toNat - fn.entry.toNat == hdr
          then some (MemRotLatchInfo.mk sIdx lim (o == 3) (some hCmp) latch (latch + 2) false)
          else none
        | _ => none) = some linfo → Goal := by
    intro o hCmp sIdx lim sh hleH ho hneI hneL hlt2 hget0 hm1
    rcases hget1 : slice[latch + 1]? with _ | ins1 <;> rw [hget1] at hm1
    · cases hm1
    cases ins1 <;> (try dsimp only at hm1) <;> try (cases hm1; done)
    case jnz cSlot backPc =>
      obtain ⟨hc2, hm1⟩ := km_ite_some hm1; subst hm1
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
      dsimp only at hpc; rcases hc2 with ⟨⟨rfl, hgeB⟩, hsubB⟩
      obtain ⟨pc', hi', hpc', hsteps, hhi'Sz, hag⟩ := cmp_branch_exec (lim := lim) (isJeq0 := false)
        hwf hcode hns hhi hmem ho (by omega) hgeB hlt2 hsIdx (hcmpLt cSlot rfl) hlimLt
        hget0 hget1 hpc
      refine ⟨Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hlt2), hlt2, hleH, pc', hi', ?_, hsteps, hhi'Sz,
        (fun h => by cases h), (fun _ h => by cases h),
        (fun _ _ hEq s hs hne => hag s hs (Option.some.inj hEq ▸ hne))⟩
      rw [hag sIdx hsIdx (fun h => hneI (Option.some.inj h)),
        show evalLimSlotD lim hi' = evalLimSlotD lim hi from by
          cases lim with
          | imm _ => rfl
          | slot sL => exact hag sL (hlimLt sL rfl) (fun h => hneL sL rfl (Option.some.inj h))]
      rw [hsubB] at hpc'; exact hpc'
  unfold matchMemRotLatch? at hm
  obtain ⟨hleH, hm⟩ := km_prop_ite hm
  rcases hget0 : slice[latch]? with _ | ins0 <;> rw [hget0] at hm
  · cases hm
  cases ins0 <;> (try dsimp only at hm) <;> try (cases hm; done)
  case incjlt sIdx sLim backPc =>
    obtain ⟨hc, hm⟩ := km_ite_some hm; subst hm; dsimp only at hpc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
    have hpc1Lt : pc.toNat + 1 < P.code.size := by have := (hcode (latch + 1) hc.2).1; omega
    obtain ⟨hpc0, hcode0⟩ := code_at_pc hcode hpc hget0
    have hiOk := slotOk_of_lt hns hsIdx; have hlOk := slotOk_of_lt hns (hlimLt sLim rfl)
    let vi := getSlotD hi sIdx + 1; let hi' := Frame.set hi sIdx vi hiOk hhi
    have hsz' : hi'.size = hi.size := Frame.set_size ..
    have hstep : LocalSteps P pc hi mem (if vi < getSlotD hi' sLim then backPc.toUSize else pc + 1)
        hi' mem := by
      refine .one hpc0 hmem hhi hcode0 rfl ⟨hiOk, hlOk⟩ ?_
      dsimp only [vmStep0, VM.stepSafeAux]
      have hlo' : Frame.SlotOk hi' sLim := by unfold Frame.SlotOk; rw [hsz']; exact hlOk
      simp only [(getSlotD_eq hiOk hhi).symm, hi', vi, (getSlotD_eq hlo' (hsz' ▸ hhi)).symm]
    refine ⟨Nat.lt_of_succ_lt hc.2, hc.2, hleH, _, hi', ?_, hstep, hsz',
      (fun _ => ⟨rfl, rfl⟩), (fun h => by cases h), (fun h => by cases h)⟩
    unfold loopCond evalLimSlotD
    rw [(by rw [getSlotD_set hiOk hhi]; simp : getSlotD hi' sIdx = vi)]
    by_cases hlt : vi < getSlotD hi' sLim
    · simp only [hlt, decide_true, Bool.false_eq_true, ↓reduceIte, UInt32.toNat_toUSize]
      have := hc.1.1.1; have := hc.1.1.2; omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [pc_add1_toNat hwf hpc1Lt, hpc]; omega
  case jult sIdx sLim backPc =>
    obtain ⟨hc, hm⟩ := km_ite_some hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
    exact hjcmpL false sIdx sLim backPc hleH hget0 hc.1.1.1 hc.1.1.2 hc.2 hm.symm
  case juge sLim sIdx backPc =>
    obtain ⟨hc, hm⟩ := km_ite_some hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
    exact hjcmpL true sLim sIdx backPc hleH hget0 hc.1.1.1 hc.1.1.2 hc.2 hm.symm
  case cmp o hCmp sIdx sLim sh =>
    obtain ⟨hc1, hm⟩ := km_ite_bind hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc1
    exact hcmpL o hCmp sIdx (.slot sLim) sh hleH hc1.1.1.1.1 hc1.1.1.2
      (fun _ h => by cases h; exact hc1.1.2) hc1.2 hget0 hm
  case cmpI o hCmp sIdx limVal sh =>
    obtain ⟨hc1, hm⟩ := km_ite_bind hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc1
    exact hcmpL o hCmp sIdx (.imm limVal) sh hleH hc1.1.1 hc1.1.2 (fun _ h => by cases h)
      hc1.2 hget0 hm

/-- Structural slot-distinctness facts for any `MemRotLatchInfo` matched by `matchMemRotLatch?`. -/
public theorem matchMemRotLatch?_slot_props {fnEntry hdr latch : Nat} {linfo : MemRotLatchInfo}
    (hm : matchMemRotLatch? fnEntry slice hdr latch = some linfo) :
    (linfo.isIncJlt = true → linfo.hCmp? = none ∧ ∀ sL, linfo.lim = .slot sL → sL ≠ linfo.sIdx) ∧
    (∀ hc, linfo.hCmp? = some hc → hc ≠ linfo.sIdx ∧ ∀ sL, linfo.lim = .slot sL → hc ≠ sL) := by
  unfold matchMemRotLatch? at hm; obtain ⟨_, hm⟩ := km_prop_ite hm
  rcases h0 : slice[latch]? with _ | ins0 <;> rw [h0] at hm; · cases hm
  cases ins0 <;> (try dsimp only at hm) <;> try (cases hm; done)
  case incjlt sI sL _ =>
    obtain ⟨hc, rfl⟩ := km_ite_some hm; simp only [Bool.and_eq_true, bne_iff_ne] at hc
    exact ⟨(fun _ => ⟨rfl, fun _ h => by cases h; exact hc.1.2.symm⟩), (fun _ h => by cases h)⟩
  case jult _ _ _ =>
    obtain ⟨_, rfl⟩ := km_ite_some hm
    exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
  case juge _ _ _ =>
    obtain ⟨_, rfl⟩ := km_ite_some hm
    exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
  case cmp _ _ _ _ _ =>
    obtain ⟨hc1, hm⟩ := km_ite_bind hm; simp only [Bool.and_eq_true, bne_iff_ne] at hc1
    rcases h1 : slice[latch + 1]? with _ | ins1 <;> rw [h1] at hm; · cases hm
    cases ins1 <;> (try dsimp only at hm) <;> try (cases hm; done)
    obtain ⟨_, rfl⟩ := km_ite_some hm
    refine ⟨(fun h => by cases h), ?_⟩
    rintro hc ⟨⟩; exact ⟨hc1.1.1.2, fun sL hL => by cases hL; exact hc1.1.2⟩
  case cmpI _ _ _ _ _ =>
    obtain ⟨hc1, hm⟩ := km_ite_bind hm; simp only [Bool.and_eq_true, bne_iff_ne] at hc1
    rcases h1 : slice[latch + 1]? with _ | ins1 <;> rw [h1] at hm; · cases hm
    cases ins1 <;> (try dsimp only at hm) <;> try (cases hm; done)
    obtain ⟨_, rfl⟩ := km_ite_some hm
    refine ⟨(fun h => by cases h), ?_⟩
    rintro hc ⟨⟩; exact ⟨hc1.1.2, fun sL hL => by cases hL⟩

/-- Extract `linfo.hCmp? = none` and `sLim ≠ linfo.sIdx` when `linfo.isIncJlt = true`. -/
public theorem matchMemRotLatch?_incJlt_props {fnEntry hdr latch : Nat} {linfo : MemRotLatchInfo}
    (hm : matchMemRotLatch? fnEntry slice hdr latch = some linfo)
    (hinc : linfo.isIncJlt = true) :
    linfo.hCmp? = none ∧ ∀ sL, linfo.lim = .slot sL → sL ≠ linfo.sIdx :=
  (matchMemRotLatch?_slot_props hm).1 hinc

/-- Pre-state `iNext`-indexed rotated latch execution lemma (deriving `evalLimSlotD linfo.lim hi'
= evalLimSlotD linfo.lim hi` and `getSlotD hi' linfo.sIdx = iNext`). -/
public theorem matchMemRotLatch?_exec_inext {hdr latch : Nat} {linfo : MemRotLatchInfo}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : ns * 8 ≤ hi.size) (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (hsIdx : linfo.sIdx.toNat < ns) (hlimLt : ∀ sL, linfo.lim = .slot sL → sL.toNat < ns)
    (hcmpLt : ∀ hc, linfo.hCmp? = some hc → hc.toNat < ns)
    (hpc : pc.toNat = fn.entry.toNat + linfo.latchOff) :
    hdr ≤ linfo.latchOff ∧ linfo.latchOff < slice.size ∧ linfo.exitOff < slice.size ∧
      ∃ pc' hi',
        let iNext := if linfo.isIncJlt then getSlotD hi linfo.sIdx + 1 else getSlotD hi linfo.sIdx
        pc'.toNat = fn.entry.toNat +
          (if loopCond linfo.inclusive iNext (evalLimSlotD linfo.lim hi)
           then hdr else linfo.exitOff) ∧
        LocalSteps P pc hi mem pc' hi' mem ∧ hi'.size = hi.size ∧
        getSlotD hi' linfo.sIdx = iNext ∧
        (∀ s : Slot, s.toNat < ns → s ≠ linfo.sIdx → linfo.hCmp? ≠ some s →
          getSlotD hi' s = getSlotD hi s) := by
  obtain ⟨hIncP, hCmpP⟩ := matchMemRotLatch?_slot_props hm
  obtain ⟨hlLt, heLt, hleH, pc', hi', hpc', hst, hsz', hIncT, hIncFN, hIncFS⟩ :=
    matchMemRotLatch?_exec_raw hwf hcode hns hhi hmem hm hsIdx hlimLt hcmpLt hpc
  refine ⟨hleH, hlLt, heLt, pc', hi', ?_, hst, hsz', ?_, fun s hs hneI hneC => ?_⟩
  · cases hinc : linfo.isIncJlt
    · cases hhc : linfo.hCmp?
      · rw [hIncFN hinc hhc] at hpc'; simpa using hpc'
      · rename_i hc
        obtain ⟨hneI, hneL⟩ := hCmpP hc hhc
        have hidx' := hIncFS hinc hc hhc linfo.sIdx hsIdx (fun h => hneI (Option.some.inj h))
        have hlim' : evalLimSlotD linfo.lim hi' = evalLimSlotD linfo.lim hi := by
          cases hL : linfo.lim with
          | imm _ => rfl
          | slot sL =>
            exact hIncFS hinc hc hhc sL (hlimLt sL hL) (fun h => hneL sL hL (Option.some.inj h))
        rw [hidx', hlim'] at hpc'; simpa using hpc'
    · obtain ⟨_, hhi'⟩ := hIncT hinc
      obtain ⟨_, hneL⟩ := hIncP hinc
      have hidx' : getSlotD hi' linfo.sIdx = getSlotD hi linfo.sIdx + 1 := by
        rw [hhi', getSlotD_set_same]
      have hlim' : evalLimSlotD linfo.lim hi' = evalLimSlotD linfo.lim hi := by
        cases hL : linfo.lim with
        | imm _ => rfl
        | slot sL => rw [evalLimSlotD, evalLimSlotD, hhi', getSlotD_set_ne _ _ (hneL sL hL)]
      rw [hidx', hlim'] at hpc'; simpa using hpc'
  · cases hinc : linfo.isIncJlt
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hhc : linfo.hCmp?
      · rw [hIncFN hinc hhc]
      · rename_i hc
        exact hIncFS hinc hc hhc linfo.sIdx hsIdx (fun h => (hCmpP hc hhc).1 (Option.some.inj h))
    · simp only [↓reduceIte]; rw [(hIncT hinc).2, getSlotD_set_same]
  · cases hinc : linfo.isIncJlt
    · cases hhc : linfo.hCmp?
      · rw [hIncFN hinc hhc]
      · rename_i hc; exact hIncFS hinc hc hhc s hs (hhc ▸ hneC)
    · rw [(hIncT hinc).2, getSlotD_set_ne _ _ hneI]

end HeaderLatch

/-! ## 5. Generic Side-Table Validator Soundness Combinator -/

/-- Generic soundness combinator for `allBelow`-based kernel side-table validators. -/
public theorem checkKernelSideTable_sound_of {Desc : Type} [Inhabited Desc] [BEq Desc]
    (heqOfBeq : ∀ {a b : Desc}, (a == b) = true → a = b)
    (checkAt : FnInfo → Array Instr → Array (Array Bool) → Desc → Option Desc)
    (slotsLive : FnInfo → Array Instr → Array (Array Bool) → Desc → Bool)
    {P : Prog} {entries : Array (Nat × Desc)}
    (hchk : (allBelow entries.size fun i =>
      let (fnIdx, d) := entries.getD i (0, default)
      match P.fns[fnIdx]? with
      | none => false
      | some fn =>
        let slice := extractSlice P.code fn
        let liveIn := computeLiveHints P.fns fn slice
        checkFnLive P.fns fn slice liveIn &&
          checkAt fn slice liveIn d == some d &&
          slotsLive fn slice liveIn d) = true)
    {i fnIdx : Nat} {desc : Desc} (hget : entries[i]? = some (fnIdx, desc)) :
    ∃ fn, P.fns[fnIdx]? = some fn ∧
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn = true ∧
      checkAt fn slice liveIn desc = some desc ∧
      slotsLive fn slice liveIn desc = true := by
  have hi : i < entries.size :=
    Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at hget
  have h1 := (allBelow_iff entries.size _).mp hchk i hi
  rw [Array.getElem?_eq_getElem hi] at hget
  rw [show entries.getD i (0, default) = (fnIdx, desc) from by
    simpa [Array.getD, hi] using Option.some.inj hget] at h1
  dsimp only at h1
  cases hfn : P.fns[fnIdx]? with
  | none => simp [hfn] at h1
  | some fn =>
    rw [hfn] at h1; simp only [Bool.and_eq_true] at h1
    refine ⟨fn, rfl, h1.1.1, ?_, h1.2⟩
    cases hc : checkAt fn (extractSlice P.code fn)
        (computeLiveHints P.fns fn (extractSlice P.code fn)) desc with
    | none => rw [hc] at h1; cases h1.1.2
    | some _ => rw [hc] at h1; exact congrArg some (heqOfBeq h1.1.2)

/-! ## 6. Shared `peel_lets`, `indSetSz`, & `KernelLinOut` Combinators -/

/-- Eliminate an impossible `none = some x` hypothesis. -/
public theorem opt_none_ne_some {α : Type} {x : α} {P : Prop}
    (h : (none : Option α) = some x) : P := nomatch h

public theorem getSlotD_indSetSz {sz : Nat} {hsz : sz < USize.size} {b : ByteArray}
    {hb : b.size = sz} {d s : Slot} {v : UInt64} {hd : d.toNat * 8 + 7 < sz} :
    getSlotD (indSetSz sz hsz b hb d v hd).1 s = if s = d then v else getSlotD b s := by
  dsimp only [indSetSz]; exact getSlotD_set ..

public theorem getSlotD_indSetSz_same {sz : Nat} {hsz : sz < USize.size} {b : ByteArray}
    {hb : b.size = sz} {d : Slot} {v : UInt64} {hd : d.toNat * 8 + 7 < sz} :
    getSlotD (indSetSz sz hsz b hb d v hd).1 d = v := by
  rw [getSlotD_indSetSz, ite_eq_left_of_eq_true _ _ (eq_true rfl)]

public theorem getSlotD_indSetSz_ne {sz : Nat} {hsz : sz < USize.size} {b : ByteArray}
    {hb : b.size = sz} {d s : Slot} {v : UInt64} {hd : d.toNat * 8 + 7 < sz} (h : s ≠ d) :
    getSlotD (indSetSz sz hsz b hb d v hd).1 s = getSlotD b s := by
  rw [getSlotD_indSetSz, ite_eq_right_of_eq_false _ _ (eq_false h)]

public theorem getSlotD_indSetSz_beq {sz : Nat} {hlim : sz < USize.size} {hi : ByteArray}
    {hsz : hi.size = sz} {s d : Slot} {v : UInt64} {hd : d.toNat * 8 + 7 < sz} :
    getSlotD (indSetSz sz hlim hi hsz d v hd).1 s = if s == d then v else getSlotD hi s := by
  by_cases hsd : s = d
  · subst hsd; simp [getSlotD_indSetSz_same]
  · simp only [beq_eq_false_iff_ne.mpr hsd, Bool.false_eq_true, ↓reduceIte]
    exact getSlotD_indSetSz_ne hsd

public theorem getSlotD_indSetSz_elim {sz : Nat} {hsz : sz < USize.size} {b : ByteArray}
    {hb : b.size = sz} {d s : Slot} {v : UInt64} {hd : d.toNat * 8 + 7 < sz} {rhs : UInt64}
    (hEq : s = d → v = rhs) (hNe : s ≠ d → getSlotD b s = rhs) :
    getSlotD (indSetSz sz hsz b hb d v hd).1 s = rhs := by
  by_cases h : s = d
  · subst h; rw [getSlotD_indSetSz_same]; exact hEq rfl
  · rw [getSlotD_indSetSz_ne h]; exact hNe h

public theorem kernelLinOut_ok_exit {exTy : Type} {a b : exTy} {h1 h2 m1 m2 : ByteArray}
    (h : KernelLinOut.ok a h1 m1 = .ok b h2 m2) : b = a := by
  injection h with heq _ _; exact heq.symm

public theorem dite_ok_elim {P : Prop} [Decidable P] {exTy : Type} {nextOff : exTy}
    {hi mem hi' mem' : ByteArray} {t : P → KernelLinOut exTy}
    (h : (if hp : P then t hp else KernelLinOut.fallback hi mem) = .ok nextOff hi' mem') :
    ∃ hp : P, t hp = .ok nextOff hi' mem' := by
  by_cases hp : P
  · exact ⟨hp, by rwa [dite_eq_left_of_eq_true (eq_true hp)] at h⟩
  · rw [dite_eq_right_of_eq_false (eq_false hp)] at h; cases h

public theorem ite_ok_elim {P : Prop} [Decidable P] {exTy : Type} {nextOff : exTy}
    {hi mem hi' mem' : ByteArray} {t : KernelLinOut exTy}
    (h : (if P then t else KernelLinOut.fallback hi mem) = .ok nextOff hi' mem') :
    P ∧ t = .ok nextOff hi' mem' := by
  by_cases hp : P
  · exact ⟨hp, by rwa [ite_eq_left_of_eq_true _ _ (eq_true hp)] at h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)] at h; cases h

public meta section

/-- Peel leading `let`-bindings and head-beta redexes on the LHS of an equality hypothesis `h`,
lifting `indSetSz` applications into local `let` definitions in the context. -/
syntax (name := peelLets) "peel_lets" "at" ident : tactic

@[tactic peelLets] def evalPeelLets : Lean.Elab.Tactic.Tactic := fun stx =>
  Lean.Elab.Tactic.withMainContext do
    let fvarId ← Lean.Elab.Tactic.getFVarId stx[2]; let hypName ← fvarId.getUserName
    let mut g ← Lean.Elab.Tactic.getMainGoal
    let some (α, lhs0, rhs) := (← Lean.instantiateMVars (← fvarId.getType)).eq? | throwError "eq"
    let lvl ← Lean.Meta.getLevel α; let mut lhs := lhs0; let mut changed := false
    for _ in [:24] do
      let u := lhs.consumeMData
      if u.isLet then
        if u.letValue!.isAppOf ``indSetSz then
          let (xId, g') ← (← g.define u.letName! u.letType! u.letValue!).intro1P
          g := g'; lhs := u.letBody!.instantiate1 (Lean.mkFVar xId)
        else lhs := u.letBody!.instantiate1 u.letValue!
        changed := true
      else if u.isHeadBetaTarget then lhs := u.headBeta; changed := true
      else break
    if changed then
      let newTy := Lean.mkApp3 (Lean.mkConst ``Eq [lvl]) α lhs rhs
      let (_, g2) ← (← g.assert hypName newTy (Lean.mkFVar fvarId)).intro1P
      Lean.Elab.Tactic.replaceMainGoal [← g2.tryClear fvarId]

/-- Repeatedly peel head `dite`/`Bool.rec`/`ite` `KernelLinOut.fallback` guards from `h`
without unfolding loop terms when the head is no longer a fallback guard. -/
syntax (name := peelOkDite) "peel_ok_dite " ident : tactic

@[tactic peelOkDite] def evalPeelOkDite : Lean.Elab.Tactic.Tactic := fun stx => do
  let h : Lean.Ident := ⟨stx[1]⟩
  for _ in [:24] do
    let act? ← Lean.Elab.Tactic.withMainContext do
      let fvarId ← Lean.Elab.Tactic.getFVarId h
      let some (_, lhs, _) := (← Lean.instantiateMVars (← fvarId.getType)).eq? | return none
      let mut u := lhs.consumeMData
      let mut needPeel := false
      for _ in [:24] do
        if u.isLet && !u.letValue!.consumeMData.isAppOf ``indSetSz then
          u := (u.letBody!.instantiate1 u.letValue!).consumeMData; needPeel := true
        else if u.isHeadBetaTarget then
          u := u.headBeta.consumeMData; needPeel := true
        else break
      let args := u.getAppArgs
      if u.isAppOf ``Bool.rec && args.size >= 4 then
        let fb := args[1]!.consumeMData
        if fb.isLambda && fb.bindingBody!.consumeMData.isAppOf ``KernelLinOut.fallback then
          return some (needPeel, true)
        return none
      else if u.isAppOf ``dite && args.size >= 5 then
        let fb := args[4]!.consumeMData
        if fb.isLambda && fb.bindingBody!.consumeMData.isAppOf ``KernelLinOut.fallback then
          return some (needPeel, true)
        return none
      else if u.isAppOf ``ite && args.size >= 5 then
        if args[4]!.consumeMData.isAppOf ``KernelLinOut.fallback then
          return some (needPeel, false)
        return none
      else return none
    match act? with
    | some (needPeel, isDep) =>
      if needPeel then
        Lean.Elab.Tactic.evalTactic (← `(tactic| peel_lets at $h:ident))
      if isDep then
        Lean.Elab.Tactic.evalTactic (← `(tactic| obtain ⟨_, $h:ident⟩ := dite_ok_elim $h:ident))
      else
        Lean.Elab.Tactic.evalTactic (← `(tactic| obtain ⟨_, $h:ident⟩ := ite_ok_elim $h:ident))
    | none => break

end

/-! ## 7. Shared Concrete `LocalSteps` Micro-Step & `FrameLiveAgree` Helpers -/

public abbrev SliceCode (P : Prog) (fn : FnInfo) (slice : Array Instr) : Prop :=
  ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧ P.code[fn.entry.toNat + k]? = slice[k]?

public theorem frameLiveAgree_of_getSlotD {ns : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hrow : row.size = ns.toNat)
    (hnsA : ns.toNat * 8 ≤ hiA.size) (hszA : hiA.size < USize.size)
    (hnsB : ns.toNat * 8 ≤ hiB.size) (hszB : hiB.size < USize.size)
    (hget : ∀ s : Slot, s.toNat < ns.toNat → row.getD s.toNat false = true →
      getSlotD hiA s = getSlotD hiB s) :
    FrameLiveAgree ns row hiA hiB :=
  ⟨hrow, hnsA, hszA, hnsB, hszB, fun s hs hlv hA hB hsA hsB => by
    have := hget s hs hlv; rw [getSlotD_eq hA hsA, getSlotD_eq hB hsB] at this; exact this.symm⟩

public theorem ld1_and_255 {mem : ByteArray} {off : USize} (h : off.toNat < mem.size) :
    ld1 mem off h &&& 255 = ld1 mem off h := by
  have hlt : (ld1 mem off h).toNat < 256 := by unfold ld1; exact UInt8.toNat_lt _
  apply UInt64.toNat.inj; rw [UInt64.toNat_and]
  change ((ld1 mem off h).toNat &&& (2 ^ 8 - 1)) = (ld1 mem off h).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

public theorem ld4_and_u32Max {mem : ByteArray} {off : USize}
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    ld4 mem off h hsz &&& 0xffffffff = ld4 mem off h hsz := by
  have hlt : (ld4 mem off h hsz).toNat < 2 ^ 32 := by
    unfold ld4; rw [UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _
  apply UInt64.toNat.inj; rw [UInt64.toNat_and]
  change ((ld4 mem off h hsz).toNat &&& (2 ^ 32 - 1)) = (ld4 mem off h hsz).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

section KpLocalSteps
variable {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat} {pc : USize}
  {hi mem : ByteArray}

public theorem kp_step_seq {hi' mem' : ByteArray} {ins : Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some ins) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hcr : isCallOrRet ins = false) (hsafe : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins)
    (hstep : vmStep0 P pc hi mem hsz hhi ins hsafe = .next (pc + 1) hi' mem' ⟨[], [], 0, 0⟩) :
    LocalSteps P pc hi mem (pc + 1) hi' mem' ∧ (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have := (hcode (off + 1) hnext).1
  exact ⟨.one hlt hsz hhi hcd hcr hsafe hstep, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩

public theorem kp_step_br {pc' : USize} {hi' : ByteArray} {ins : Instr}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some ins) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hcr : isCallOrRet ins = false) (hsafe : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins)
    (hstep : vmStep0 P pc hi mem hsz hhi ins hsafe = .next pc' hi' mem ⟨[], [], 0, 0⟩) :
    LocalSteps P pc hi mem pc' hi' mem ∧ (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have := (hcode (off + 1) hnext).1
  exact ⟨.one hlt hsz hhi hcd hcr hsafe hstep, by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩

public theorem kp_step_mov {d a : Slot} (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.mov d a)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi])

public theorem kp_step_movI {d : Slot} {imm : UInt64}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.movI d imm)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d imm hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl hd rfl

public theorem kp_step_addM64 {d a b : Slot}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.addM d a b 0xffffffffffffffff))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a + getSlotD hi b) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha, hb⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi, u64_and_allOnes_eq])

public theorem kp_step_addI {d a : Slot} {imm mask : UInt64}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.addI d a imm mask)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d ((getSlotD hi a + imm) &&& mask) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi])

public theorem kp_step_shlI {d a : Slot} {sh : UInt8} {mask : UInt64}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.shlI d a sh mask)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d ((getSlotD hi a <<< sh.toUInt64) &&& mask) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi])

public theorem kp_step_lshrI {d a : Slot} {sh : UInt8}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.lshrI d a sh)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a >>> sh.toUInt64) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi])

public theorem kp_step_cmpI {o : CmpCode} {d a : Slot} {imm : UInt64} {sh : UInt8}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.cmpI o d a imm sh)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (VM.vmEvalCmp o sh (getSlotD hi a) imm) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi])

public theorem kp_step_ld1 {d a : Slot} (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.ld1 d a 255)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a)
    (hfit : (getSlotD hi a).toUSize.toNat < mem.size) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (ld1 mem (getSlotD hi a).toUSize hfit) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl
    ⟨hd, ha, fun _ _ => by rwa [← getSlotD_eq ha hhi]⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [ld1_off_congr (congrArg UInt64.toUSize (getSlotD_eq ha hhi).symm)
          (by rwa [← getSlotD_eq ha hhi]) hfit, ld1_and_255])

public theorem kp_step_st1 {v a : Slot} (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.st1 v a)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hv : Frame.SlotOk hi v) (ha : Frame.SlotOk hi a)
    (hfit : (getSlotD hi a).toUSize.toNat < mem.size) :
    LocalSteps P pc hi mem (pc + 1) hi (st1 mem (getSlotD hi a).toUSize (getSlotD hi v) hfit) ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl
    ⟨hv, ha, fun _ _ => by rwa [← getSlotD_eq ha hhi]⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq hv hhi, st1_off_congr (congrArg UInt64.toUSize (getSlotD_eq ha hhi).symm)
          (by rwa [← getSlotD_eq ha hhi]) hfit])

public theorem kp_step_ld4x0 {d b i : Slot}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.ld4x d b i 0 0xffffffff))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hfit : (getSlotD hi b + (getSlotD hi i <<< 2)).toUSize.toNat + 3 < mem.size) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (ld4 mem (getSlotD hi b + (getSlotD hi i <<< 2)).toUSize hfit hsz)
        hd hhi) mem ∧ (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  have haddr : Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< 2) + (0 : UInt64) =
      getSlotD hi b + (getSlotD hi i <<< 2) := by
    rw [← getSlotD_eq hb hhi, ← getSlotD_eq hiOk hhi, UInt64.add_zero]
  exact kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl
    ⟨hd, hb, hiOk, fun _ _ _ => by rw [haddr]; exact hfit⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [ld4_off_congr (congrArg UInt64.toUSize haddr)
          (by rw [haddr]; exact hfit) hfit (hsz := hsz), ld4_and_u32Max])

public theorem kp_step_st4x {v b i : Slot} {disp : UInt64}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.st4x v b i disp))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hv : Frame.SlotOk hi v) (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hfit : (getSlotD hi b + (getSlotD hi i <<< 2) + disp).toUSize.toNat + 3 < mem.size) :
    LocalSteps P pc hi mem (pc + 1) hi
        (st4 mem (getSlotD hi b + (getSlotD hi i <<< 2) + disp).toUSize
          (getSlotD hi v) hfit hsz) ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  have haddr : Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< 2) + disp =
      getSlotD hi b + (getSlotD hi i <<< 2) + disp := by
    rw [← getSlotD_eq hb hhi, ← getSlotD_eq hiOk hhi]
  exact kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl
    ⟨hv, hb, hiOk, fun _ _ _ => by rw [haddr]; exact hfit⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        simp only [dite_eq_ite, ite_self, ← getSlotD_eq hv hhi]
        rw [st4_off_congr (congrArg UInt64.toUSize haddr)
          (by rw [haddr]; exact hfit) hfit (hsz := hsz)])

public theorem kp_step_jmp {tgt : UInt32} (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.jmp tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size) :
    LocalSteps P pc hi mem tgt.toUSize hi mem := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; exact .one hlt hsz hhi hcd rfl trivial rfl

public theorem kp_step_jnz {c : Slot} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.jnz c tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hc : Frame.SlotOk hi c) :
    LocalSteps P pc hi mem (if getSlotD hi c != 0 then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_br hwf hcode hins hpc hnext hsz hhi rfl hc
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq hc hhi])

public theorem kp_step_jeq {a b : Slot} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.jeq a b tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (if getSlotD hi a == getSlotD hi b then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_br hwf hcode hins hpc hnext hsz hhi rfl ⟨ha, hb⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi])

public theorem kp_step_jult {a b : Slot} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.jult a b tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (if getSlotD hi a < getSlotD hi b then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_br hwf hcode hins hpc hnext hsz hhi rfl ⟨ha, hb⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi])

public theorem kp_step_jeqI {a : Slot} {imm : UInt64} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.jeqI a imm tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (if getSlotD hi a == imm then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_br hwf hcode hins hpc hnext hsz hhi rfl ha
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi])

public theorem kp_step_jneI {a : Slot} {imm : UInt64} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.jneI a imm tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (if getSlotD hi a != imm then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_br hwf hcode hins hpc hnext hsz hhi rfl ha
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi])

public theorem kp_step_jtst {a : Slot} {imm : UInt64} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.jtst a imm tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (if (getSlotD hi a &&& imm) != 0 then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_br hwf hcode hins hpc hnext hsz hhi rfl ha
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi])

public theorem kp_step_incjlt {i lim : Slot} {tgt : UInt32}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.incjlt i lim tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hiOk : Frame.SlotOk hi i) (hlim : Frame.SlotOk hi lim) (hne : i ≠ lim) :
    LocalSteps P pc hi mem
      (if getSlotD hi i + 1 < getSlotD hi lim then tgt.toUSize else pc + 1)
      (Frame.set hi i (getSlotD hi i + 1) hiOk hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_br hwf hcode hins hpc hnext hsz hhi rfl ⟨hiOk, hlim⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [Frame.get_set_other hi i lim _ hne hiOk hlim hhi, ← getSlotD_eq hiOk hhi,
          ← getSlotD_eq hlim hhi])

end KpLocalSteps

/-! ## 8. Targeted `Descr` / `Instr.sem` `AVM.step` & `AVM.run` Step Lemmas -/

section KpAvmSteps
variable {P : Prog} {fn : FnInfo} {slice : Array Instr}

public theorem avm_run_1 {s0 s1 : AVM.State} (h0 : AVM.step P s0 = .next s1) (r : Nat) :
    AVM.run P (1 + r) s0 = AVM.run P r s1 := by
  rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [h0]

public theorem avm_run_2 {s0 s1 s2 : AVM.State}
    (h0 : AVM.step P s0 = .next s1) (h1 : AVM.step P s1 = .next s2) (r : Nat) :
    AVM.run P (2 + r) s0 = AVM.run P r s2 := by
  rw [show 2 + r = 1 + (1 + r) by omega, avm_run_1 h0, avm_run_1 h1]

public theorem avm_run_3 {s0 s1 s2 s3 : AVM.State}
    (h0 : AVM.step P s0 = .next s1) (h1 : AVM.step P s1 = .next s2)
    (h2 : AVM.step P s2 = .next s3) (r : Nat) :
    AVM.run P (3 + r) s0 = AVM.run P r s3 := by
  rw [show 3 + r = 1 + (2 + r) by omega, avm_run_1 h0, avm_run_2 h1 h2]

public theorem avm_run_4 {s0 s1 s2 s3 s4 : AVM.State}
    (h0 : AVM.step P s0 = .next s1) (h1 : AVM.step P s1 = .next s2)
    (h2 : AVM.step P s2 = .next s3) (h3 : AVM.step P s3 = .next s4) (r : Nat) :
    AVM.run P (4 + r) s0 = AVM.run P r s4 := by
  rw [show 4 + r = 1 + (3 + r) by omega, avm_run_1 h0, avm_run_3 h1 h2 h3]

public theorem avm_run_5 {s0 s1 s2 s3 s4 s5 : AVM.State}
    (h0 : AVM.step P s0 = .next s1) (h1 : AVM.step P s1 = .next s2)
    (h2 : AVM.step P s2 = .next s3) (h3 : AVM.step P s3 = .next s4)
    (h4 : AVM.step P s4 = .next s5) (r : Nat) :
    AVM.run P (5 + r) s0 = AVM.run P r s5 := by
  rw [show 5 + r = 1 + (4 + r) by omega, avm_run_1 h0, avm_run_4 h1 h2 h3 h4]

public theorem avm_run_trap_0 {s0 : AVM.State} (ht : AVM.step P s0 = .trap) (r : Nat) :
    AVM.run P (0 + 1 + r) s0 = .trap := by
  rw [Nat.zero_add, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [ht]

public theorem avm_run_trap_1 {s0 s1 : AVM.State}
    (h0 : AVM.step P s0 = .next s1) (ht : AVM.step P s1 = .trap) (r : Nat) :
    AVM.run P (1 + 1 + r) s0 = .trap := by
  rw [show 1 + 1 + r = 1 + (0 + 1 + r) by omega, avm_run_1 h0, avm_run_trap_0 ht]

public theorem avm_run_trap_2 {s0 s1 s2 : AVM.State}
    (h0 : AVM.step P s0 = .next s1) (h1 : AVM.step P s1 = .next s2)
    (ht : AVM.step P s2 = .trap) (r : Nat) :
    AVM.run P (2 + 1 + r) s0 = .trap := by
  rw [show 2 + 1 + r = 2 + (0 + 1 + r) by omega, avm_run_2 h0 h1, avm_run_trap_0 ht]

public theorem avm_run_trap_3 {s0 s1 s2 s3 : AVM.State}
    (h0 : AVM.step P s0 = .next s1) (h1 : AVM.step P s1 = .next s2)
    (h2 : AVM.step P s2 = .next s3) (ht : AVM.step P s3 = .trap) (r : Nat) :
    AVM.run P (3 + 1 + r) s0 = .trap := by
  rw [show 3 + 1 + r = 3 + (0 + 1 + r) by omega, avm_run_3 h0 h1 h2, avm_run_trap_0 ht]

public theorem avm_step_at {off : Nat} {ins : Instr} {s : AVM.State} {out : AVM.StepResult}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlt : off < slice.size) (hins : slice[off]? = some ins)
    (hpc : s.pc = fn.entry.toNat + off) (hd : AVM.dstep P ins.sem s = out) :
    AVM.step P s = out := by
  unfold AVM.step; rw [hpc, hcode off hlt, hins]; exact hd

private theorem avm_state_pc_eq (s : AVM.State) {p1 p2 : Nat} (hp : p1 = p2) :
    { s with pc := p1 } = { s with pc := p2 } := by subst hp; rfl

private theorem avm_state_pc_frame_eq (s : AVM.State) {p1 p2 : Nat} {f1 f2 : List UInt64}
    (hp : p1 = p2) (hf : f1 = f2) :
    { s with pc := p1, frame := f1 } = { s with pc := p2, frame := f2 } := by
  subst hp; subst hf; rfl

public theorem avm_step_const {off : Nat} {d : Slot} {imm : UInt64} {ins : Instr} {s : AVM.State}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlt : off < slice.size) (hins : slice[off]? = some ins)
    (hsem : ins.sem = .const d imm) (hpc : s.pc = fn.entry.toNat + off) :
    AVM.step P s =
      .next { s with pc := fn.entry.toNat + (off + 1), frame := AVM.frameSet s.frame d imm } :=
  avm_step_at hcode hlt hins hpc <| by
    rw [hsem]; exact congrArg AVM.StepResult.next (avm_state_pc_frame_eq s (by omega) rfl)

public theorem avm_step_un {off : Nat} {f : UInt64 → UInt64} {d a : Slot} {ins : Instr}
    {s : AVM.State} {v : UInt64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlt : off < slice.size) (hins : slice[off]? = some ins)
    (hsem : ins.sem = .un f d a) (hpc : s.pc = fn.entry.toNat + off)
    (hv : f (AVM.frameGet s.frame a) = v) :
    AVM.step P s =
      .next { s with pc := fn.entry.toNat + (off + 1), frame := AVM.frameSet s.frame d v } :=
  avm_step_at hcode hlt hins hpc <| by
    rw [hsem]; exact congrArg AVM.StepResult.next (avm_state_pc_frame_eq s (by omega) (by rw [hv]))

public theorem avm_step_bin {off : Nat} {f : UInt64 → UInt64 → UInt64} {d a b : Slot}
    {ins : Instr} {s : AVM.State} {v : UInt64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlt : off < slice.size) (hins : slice[off]? = some ins)
    (hsem : ins.sem = .bin f d a b) (hpc : s.pc = fn.entry.toNat + off)
    (hv : f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) = v) :
    AVM.step P s =
      .next { s with pc := fn.entry.toNat + (off + 1), frame := AVM.frameSet s.frame d v } :=
  avm_step_at hcode hlt hins hpc <| by
    rw [hsem]; exact congrArg AVM.StepResult.next (avm_state_pc_frame_eq s (by omega) (by rw [hv]))

public theorem avm_step_binI {off : Nat} {f : UInt64 → UInt64 → UInt64} {d a : Slot}
    {imm : UInt64} {ins : Instr} {s : AVM.State} {v : UInt64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlt : off < slice.size) (hins : slice[off]? = some ins)
    (hsem : ins.sem = .binI f d a imm) (hpc : s.pc = fn.entry.toNat + off)
    (hv : f (AVM.frameGet s.frame a) imm = v) :
    AVM.step P s =
      .next { s with pc := fn.entry.toNat + (off + 1), frame := AVM.frameSet s.frame d v } :=
  avm_step_at hcode hlt hins hpc <| by
    rw [hsem]; exact congrArg AVM.StepResult.next (avm_state_pc_frame_eq s (by omega) (by rw [hv]))

public theorem avm_step_tern2 {off : Nat} {f : UInt64 → UInt64 → UInt64 → UInt64 × UInt64}
    {d0 d1 a b c : Slot} {ins : Instr} {s : AVM.State} {r0 r1 : UInt64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlt : off < slice.size) (hins : slice[off]? = some ins)
    (hsem : ins.sem = .tern2 f d0 d1 a b c) (hpc : s.pc = fn.entry.toNat + off)
    (hv : f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) (AVM.frameGet s.frame c) = (r0, r1)) :
    AVM.step P s = .next { s with
      pc := fn.entry.toNat + (off + 1)
      frame := AVM.frameSet (AVM.frameSet s.frame d0 r0) d1 r1 } :=
  avm_step_at hcode hlt hins hpc <| by
    rw [hsem]; dsimp only [AVM.dstep]; rw [hv]
    exact congrArg AVM.StepResult.next (avm_state_pc_frame_eq s (by omega) rfl)

public theorem avm_step_jmp {off : Nat} {tgt : UInt32} {s : AVM.State} {pc' : Nat}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlt : off < slice.size) (hins : slice[off]? = some (.jmp tgt))
    (hpc : s.pc = fn.entry.toNat + off) (htgt : tgt.toNat = pc') :
    AVM.step P s = .next { s with pc := pc' } :=
  avm_step_at hcode hlt hins hpc (congrArg AVM.StepResult.next (avm_state_pc_eq s htgt))

public theorem avm_step_jnz {off : Nat} {c : Slot} {tgt : UInt32} {s : AVM.State} {pc' : Nat}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlt : off < slice.size) (hins : slice[off]? = some (.jnz c tgt))
    (hpc : s.pc = fn.entry.toNat + off)
    (hnext : (if AVM.frameGet s.frame c != 0 then tgt.toNat else fn.entry.toNat + (off + 1)) =
      pc') :
    AVM.step P s = .next { s with pc := pc' } :=
  avm_step_at hcode hlt hins hpc <| congrArg AVM.StepResult.next <| avm_state_pc_eq s <| by
    rw [hpc, Nat.add_assoc]; exact hnext

public theorem avm_step_brc {off : Nat} {p : UInt64 → UInt64 → Bool} {a b : Slot}
    {tgt : UInt32} {ins : Instr} {s : AVM.State} {pc' : Nat}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlt : off < slice.size) (hins : slice[off]? = some ins)
    (hsem : ins.sem = .brc p a b tgt) (hpc : s.pc = fn.entry.toNat + off)
    (hnext : (if p (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) then tgt.toNat
              else fn.entry.toNat + (off + 1)) = pc') :
    AVM.step P s = .next { s with pc := pc' } :=
  avm_step_at hcode hlt hins hpc <| by
    rw [hsem]; exact congrArg AVM.StepResult.next
      (avm_state_pc_eq s (by rw [hpc, Nat.add_assoc]; exact hnext))

public theorem avm_step_brcI {off : Nat} {p : UInt64 → UInt64 → Bool} {a : Slot}
    {imm : UInt64} {tgt : UInt32} {ins : Instr} {s : AVM.State} {pc' : Nat}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlt : off < slice.size) (hins : slice[off]? = some ins)
    (hsem : ins.sem = .brcI p a imm tgt) (hpc : s.pc = fn.entry.toNat + off)
    (hnext : (if p (AVM.frameGet s.frame a) imm then tgt.toNat
              else fn.entry.toNat + (off + 1)) = pc') :
    AVM.step P s = .next { s with pc := pc' } :=
  avm_step_at hcode hlt hins hpc <| by
    rw [hsem]; exact congrArg AVM.StepResult.next
      (avm_state_pc_eq s (by rw [hpc, Nat.add_assoc]; exact hnext))

public theorem avm_step_ld {off bytes : Nat} {d a : Slot} {mask : UInt64} {ins : Instr}
    {s : AVM.State} {addr : UInt64} {res : Option UInt64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlt : off < slice.size) (hins : slice[off]? = some ins)
    (hsem : ins.sem = .ld bytes false d a mask)
    (hpc : s.pc = fn.entry.toNat + off) (haddr : AVM.frameGet s.frame a = addr)
    (hld : AVM.memLoad s.mem bytes false addr mask = res) :
    AVM.step P s = res.elim .trap fun v =>
      .next { s with pc := fn.entry.toNat + (off + 1), frame := AVM.frameSet s.frame d v } :=
  avm_step_at hcode hlt hins hpc <| by
    cases res <;> rw [hsem] <;> dsimp only [AVM.dstep, Option.elim] <;> rw [haddr, hld]
    exact congrArg AVM.StepResult.next (avm_state_pc_frame_eq s (by omega) rfl)

public theorem avm_step_ldx {off bytes : Nat} {sc : UInt64} {d b i : Slot} {disp mask : UInt64}
    {ins : Instr} {s : AVM.State} {addr : UInt64} {res : Option UInt64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlt : off < slice.size) (hins : slice[off]? = some ins)
    (hsem : ins.sem = .ldx bytes sc d b i disp mask)
    (hpc : s.pc = fn.entry.toNat + off)
    (haddr : AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< sc) + disp = addr)
    (hld : AVM.memLoad s.mem bytes false addr mask = res) :
    AVM.step P s = res.elim .trap fun v =>
      .next { s with pc := fn.entry.toNat + (off + 1), frame := AVM.frameSet s.frame d v } :=
  avm_step_at hcode hlt hins hpc <| by
    cases res <;> rw [hsem] <;> dsimp only [AVM.dstep, Option.elim] <;> rw [haddr, hld]
    exact congrArg AVM.StepResult.next (avm_state_pc_frame_eq s (by omega) rfl)

public theorem avm_step_st {off bytes : Nat} {v a : Slot} {ins : Instr} {s : AVM.State}
    {vv addr : UInt64} {res : Option (Mem 64)}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlt : off < slice.size) (hins : slice[off]? = some ins)
    (hsem : ins.sem = .st bytes v a) (hpc : s.pc = fn.entry.toNat + off)
    (hv : AVM.frameGet s.frame v = vv) (haddr : AVM.frameGet s.frame a = addr)
    (hst : AVM.memStore s.mem bytes addr vv = res) :
    AVM.step P s = res.elim .trap fun m' =>
      .next { s with pc := fn.entry.toNat + (off + 1), mem := m' } :=
  avm_step_at hcode hlt hins hpc <| by
    cases res <;> rw [hsem] <;> dsimp only [AVM.dstep, Option.elim] <;> rw [hv, haddr, hst]
    exact congrArg AVM.StepResult.next (by rw [hpc, Nat.add_assoc])

public theorem avm_step_stx {off bytes : Nat} {sc : UInt64} {v b i : Slot} {disp : UInt64}
    {ins : Instr} {s : AVM.State} {vv addr : UInt64} {res : Option (Mem 64)}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlt : off < slice.size) (hins : slice[off]? = some ins)
    (hsem : ins.sem = .stx bytes sc v b i disp)
    (hpc : s.pc = fn.entry.toNat + off) (hv : AVM.frameGet s.frame v = vv)
    (haddr : AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< sc) + disp = addr)
    (hst : AVM.memStore s.mem bytes addr vv = res) :
    AVM.step P s = res.elim .trap fun m' =>
      .next { s with pc := fn.entry.toNat + (off + 1), mem := m' } :=
  avm_step_at hcode hlt hins hpc <| by
    cases res <;> rw [hsem] <;> dsimp only [AVM.dstep, Option.elim] <;> rw [hv, haddr, hst]
    exact congrArg AVM.StepResult.next (by rw [hpc, Nat.add_assoc])

public theorem avm_step_incjlt {off : Nat} {i lim : Slot} {tgt : UInt32} {s : AVM.State}
    {vi vlim : UInt64} {pc' : Nat}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlt : off < slice.size) (hins : slice[off]? = some (.incjlt i lim tgt))
    (hpc : s.pc = fn.entry.toNat + off) (hvi : AVM.frameGet s.frame i + 1 = vi)
    (hvlim : AVM.frameGet (AVM.frameSet s.frame i vi) lim = vlim)
    (hnext : (if vi < vlim then tgt.toNat else fn.entry.toNat + (off + 1)) = pc') :
    AVM.step P s = .next { s with pc := pc', frame := AVM.frameSet s.frame i vi } :=
  avm_step_at hcode hlt hins hpc <| by
    dsimp only [Instr.sem, AVM.dstep]; rw [hvi, hvlim]
    exact congrArg AVM.StepResult.next (avm_state_pc_frame_eq s
      (by rw [hpc, Nat.add_assoc]; exact hnext) rfl)

end KpAvmSteps

end LeanQbe.T.FastInterp
