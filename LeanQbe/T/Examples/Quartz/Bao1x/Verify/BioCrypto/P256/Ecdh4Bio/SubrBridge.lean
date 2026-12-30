/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.BlockExecSound
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SeqCore
import LeanQbe.T.OpsLemmas

/-!
# `P256.Subr.All` → `CoreObsIoExec` Bridge (`Ecdh4Bio.SubrBridge`)

Lifts ANY `Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (coreBytes cid) 0#32)` theorem
(including single-subimage and tail-jumping `P256.Subr.All` kernels: `feAdd`, `feSub`, `feFreeze`,
`feCnegP`, `montRed8Lazy`, `copyW`, `zeroW`, `cmovW`, `isZeroMask`, `sgLimb0`, `dsSwarStep`,
`dsMul2x2`) directly into `CoreObsIoExec cid (pureStepsOfLeak L)` with exact `(pc, memAccess)`
traces and `imemAgreeOutside` stack framing!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. `CoreObsIoExec` State-Binding Combinator -/

theorem ioStepMatches_mono {cid : CoreId} {op : BioIoOp} {c : BioCoreState} {sh : BioSharedState}
    {M₁ M₂ : BioCoreState → Imem → Prop} (himp : ∀ c' im', M₁ c' im' → M₂ c' im')
    (h : IoStepMatches cid op c sh M₁) :
    IoStepMatches cid op c sh M₂ := by
  cases op with
  | pure =>
    intro env
    rcases h env with ⟨c', im', hst, hag, hm⟩
    exact ⟨c', im', hst, hag, himp c' im' hm⟩
  | readClk =>
    intro env
    rcases h env with ⟨c', hst, hm⟩
    exact ⟨c', hst, himp c' _ hm⟩
  | fifoPush fid val =>
    refine ⟨h.1, fun hw env => ?_⟩
    rcases h.2 hw env with ⟨c', hst, hm⟩
    exact ⟨c', hst, himp c' _ hm⟩
  | fifoPushAny fid =>
    refine ⟨h.1, fun hw env => ?_⟩
    rcases h.2 hw env with ⟨c', val, hst, hm⟩
    exact ⟨c', val, hst, himp c' _ hm⟩
  | fifoPop fid val =>
    refine ⟨h.1, fun rest hent env => ?_⟩
    rcases h.2 rest hent env with ⟨c', hst, hm⟩
    exact ⟨c', hst, himp c' _ hm⟩
  | evSet mask =>
    intro env
    rcases h env with ⟨c', hst, hm⟩
    exact ⟨c', hst, himp c' _ hm⟩
  | evClr mask =>
    intro env
    rcases h env with ⟨c', hst, hm⟩
    exact ⟨c', hst, himp c' _ hm⟩
  | evWait mask =>
    refine ⟨h.1, fun hnz env => ?_⟩
    rcases h.2 hnz env with ⟨c', hst, hm⟩
    exact ⟨c', hst, himp c' _ hm⟩
  | halt =>
    intro env
    exact ⟨(h env).1, himp _ _ (h env).2⟩

/-- Pointwise state-binding rule for `CoreObsIoExec`: if `tr` does not depend on the initial
state `(c, im)`, a pointwise proof from `(fun c0 im0 => c0 = c ∧ im0 = im)` lifts to `P`. -/
theorem CoreObsIoExec.bind_state {cid : CoreId} {tr : List CoreStepSpec}
    {P Q : BioCoreState → Imem → Prop}
    (h : ∀ c im, P c im → CoreObsIoExec cid tr (fun c0 im0 => c0 = c ∧ im0 = im) Q) :
    CoreObsIoExec cid tr P Q := by
  induction tr generalizing P with
  | nil =>
    refine .nil fun c im hp => ?_
    cases h c im hp with
    | nil hq => exact hq c im ⟨rfl, rfl⟩
  | cons st rest ih =>
    rcases st with ⟨pc, mem, op⟩
    let M : BioCoreState → Imem → Prop := fun c' im' =>
      CoreObsIoExec cid rest (fun c0 im0 => c0 = c' ∧ im0 = im') Q
    refine .step (fun c im sh hp him => ?_) (ih (P := M) fun _ _ hm => hm)
    cases h c im hp with
    | step hs hrest =>
      rcases hs c im sh ⟨rfl, rfl⟩ him with ⟨hpc, hnt, hma, hnq, hng, hio⟩
      exact ⟨hpc, hnt, hma, hnq, hng, ioStepMatches_mono (fun c' im' hm =>
        hrest.conseq (fun c0 im0 ⟨hc0, him0⟩ => hc0 ▸ him0 ▸ hm) (fun _ _ hq => hq)) hio⟩

/-! ## 2. Pure-Subroutine PC Predicate & Range Checker -/

/-- `pc` is an even byte offset in core `cid`'s `.text` that decodes to a pure RV32E+scratch
instruction whose `decodeMemAccessSpec` matches `opMemAccessSpec` and uses `.int64` offsets. -/
noncomputable def checkPurePc (cid : CoreId) (pc : Nat) : Bool :=
  if pc % 2 == 0 && pc < coreTextBytes cid &&
      (pc + 2 < coreTextBytes cid || (coreHwAt cid (pc / 2)).extractLsb' 0 2 != 3#2) then
    let lo := coreHwAt cid (pc / 2)
    let hi := coreHwAt cid (pc / 2 + 1)
    let w32 := if lo.extractLsb' 0 2 == 3#2 then hi ++ lo else 0#16 ++ lo
    match bioDecode lo w32 with
    | some d =>
      isPureRv32eScratchBioInstr d && noGpioDecoded d &&
      (decodeMemAccessSpec lo w32 == opMemAccessSpec d.instr.op) &&
      isRv32Int64MemOp d.instr.op
    | none => false
  else false

/-- Check `checkPurePc cid` at every even byte offset in `[lo, hi)`. -/
noncomputable def checkPureRange (cid : CoreId) (lo hi : Nat) : Bool :=
  (List.range ((hi - lo) / 2)).all fun k => checkPurePc cid (lo + 2 * k)

/-- `PurePcOk cid pc`: `pc` is an even in-text address of core `cid` whose fetched instruction
is pure RV32E+scratch, GPIO-free, and satisfies `decodeMemAccessSpec = opMemAccessSpec`. -/
def PurePcOk (cid : CoreId) (pc : BitVec 32) : Prop :=
  pc.toNat % 2 = 0 ∧ pc.toNat < coreTextBytes cid ∧
  ∃ d, isPureRv32eScratchBioInstr d = true ∧ noGpioDecoded d = true ∧
    isRv32Int64MemOp d.instr.op = true ∧
    ∀ {sh : BioSharedState}, coreImemLoaded cid (sh.imems.get cid) →
      bioDecode (bioFetchHalf cid sh (pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (pc &&& ~~~1#32)) = some d ∧
      decodeMemAccessSpec (bioFetchHalf cid sh (pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (pc &&& ~~~1#32)) = opMemAccessSpec d.instr.op

theorem purePcOk_of_check {cid : CoreId} {pc : Nat} (h : checkPurePc cid pc = true) :
    PurePcOk cid (BitVec.ofNat 32 pc) := by
  unfold checkPurePc at h
  split at h
  · next hcond =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨heven, hlt⟩, h16⟩
    dsimp only at h
    have htb := coreTextBytes_lt_0x1000 cid
    have htoNat : (BitVec.ofNat 32 pc).toNat = pc := by
      simp [Nat.mod_eq_of_lt (by omega : pc < 2 ^ 32)]
    generalize hw32 : (if (coreHwAt cid (pc / 2)).extractLsb' 0 2 == 3#2 then
        coreHwAt cid (pc / 2 + 1) ++ coreHwAt cid (pc / 2)
       else 0#16 ++ coreHwAt cid (pc / 2)) = w32 at h
    cases hd : bioDecode (coreHwAt cid (pc / 2)) w32 with
    | none =>
      rw [hd] at h
      cases h
    | some d =>
      rw [hd] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨hpure, hng⟩, hma⟩, hint⟩
      refine ⟨by rwa [htoNat], by rwa [htoNat], d, hpure, hng, hint, fun hload => ⟨?_, ?_⟩⟩
      · rw [bioDecode_core cid hload heven hlt h16]
        unfold coreDecodeAt
        dsimp only
        rw [hw32]
        exact hd
      · rw [bioFetchHalf_core cid hload heven hlt]
        rcases h16 with hlt2 | hcomp
        · rw [bioFetchWord32_core cid hload heven hlt2]
          rw [← hw32] at hma
          generalize coreHwAt cid (pc / 2) = lo at hma ⊢
          generalize coreHwAt cid (pc / 2 + 1) = hi at hma ⊢
          by_cases h32 : lo.extractLsb' 0 2 = 3#2
          · simpa [h32] using hma
          · have hf : (lo.extractLsb' 0 2 == 3#2) = false := beq_false_of_ne h32
            rw [decodeMemAccessSpec_of_lo16_non32 _ (0#16 ++ lo) hf]
            simpa [h32] using hma
        · rw [← hw32] at hma
          generalize coreHwAt cid (pc / 2) = lo at hma hcomp ⊢
          have hf : (lo.extractLsb' 0 2 == 3#2) = false := beq_false_of_ne hcomp
          rw [decodeMemAccessSpec_of_lo16_non32 _ (0#16 ++ lo) hf]
          simpa [hcomp] using hma
  · cases h

theorem purePcOk_of_range {cid : CoreId} {lo hi : Nat}
    (h : checkPureRange cid lo hi = true) (hlo : lo % 2 = 0) (hhi : hi % 2 = 0)
    {pc : BitVec 32} (hev : pc.toNat % 2 = 0) (hge : lo ≤ pc.toNat) (hlt : pc.toNat < hi) :
    PurePcOk cid pc := by
  have hk : (pc.toNat - lo) / 2 < (hi - lo) / 2 := by omega
  have hmem := List.mem_range.mpr hk
  have hc := List.all_eq_true.mp h _ hmem
  have heq : lo + 2 * ((pc.toNat - lo) / 2) = pc.toNat := by omega
  rw [heq] at hc
  have hp := purePcOk_of_check hc
  simpa using hp

/-- Every `.fetch pc _` event in `L` satisfies `PurePcOk cid pc`. -/
def LeakPureOnCore (cid : CoreId) (L : LeakTrace 32) : Prop :=
  ∀ pc sz, LeakEvent.fetch pc sz ∈ L → PurePcOk cid pc

/-! ## 3. `Imem`-Only Kraken Coupling & Observation-Trace Helpers -/

/-- `BioKrakenRelScratch` lifted to `(core, im)` (independent of `sh`'s fifos/gpio/events). -/
def BioImemKrakenRel (cid : CoreId) (c : BioCoreState) (im : Imem) (ks : MachineState 32) : Prop :=
  ∀ sh : BioSharedState, sh.imems.get cid = im →
    BioKrakenRelScratch cid (coreBytes cid) 0#32 c sh ks

/-- `dmem` lies strictly inside `[4 * baseWord, 0x1000)`. -/
def RangeDmemDom (baseWord : Nat) (dmem : Mem 32) : Prop :=
  ∀ a : BitVec 32, a ∈ dmem → 4 * baseWord ≤ a.toNat ∧ a.toNat < 0x1000

theorem rangeDmemDom_local {baseWord : Nat} {dmem : Mem 32} (h : RangeDmemDom baseWord dmem) :
    BioLocalSramDom dmem := fun a ha => (h a ha).2

theorem rangeDmemDom_codeDisj {cid : CoreId} {baseWord : Nat} {dmem : Mem 32}
    (hge : coreTextBytes cid ≤ 4 * baseWord) (h : RangeDmemDom baseWord dmem) :
    ∀ a : BitVec 32, a ∈ dmem →
      ¬((0#32 : BitVec 32).toNat ≤ a.toNat ∧
        a.toNat < (0#32 : BitVec 32).toNat + (coreBytes cid).size) := by
  intro a ha hbd
  have hst := (h a ha).1
  have hsz := coreBytes_size cid
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  omega

theorem imemAgreeOutside_of_offDmem_range {cid : CoreId} {baseWord : Nat} {dmem : Mem 32}
    {sh₀ sh₁ : BioSharedState}
    (hdom : RangeDmemDom baseWord dmem)
    (hoff : bioOffDmemPreserved cid dmem sh₀ sh₁) :
    imemAgreeOutside (sh₀.imems.get cid) (sh₁.imems.get cid) baseWord 1024 := by
  intro i hi hout
  have hlt4 : 4 * i + 3 < 0x1000 := by omega
  apply hoff.2.1 (BitVec.ofNat 10 i)
  intro k hk hmem
  have hbd := hdom _ hmem
  have htoNat : ((0#20 ++ BitVec.ofNat 10 i ++ 0#2) + BitVec.ofNat 32 k).toNat = 4 * i + k := by
    have h1 : (0#20 ++ BitVec.ofNat 10 i ++ 0#2 : BitVec 32).toNat = 4 * i := by
      have hof : (BitVec.ofNat 10 i).toNat = i := by
        simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hi
      simp only [BitVec.toNat_append, hof, BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_eq,
        Nat.zero_mul, Nat.zero_or, Nat.or_zero]
      omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [htoNat] at hbd
  omega

/-- `dmem` lies strictly inside core `cid`'s local stack `[coreStackBase cid, 0x1000)`. -/
def StackDmemDom (cid : CoreId) (dmem : Mem 32) : Prop :=
  ∀ a : BitVec 32, a ∈ dmem → coreStackBase cid ≤ a.toNat ∧ a.toNat < 0x1000

theorem stackDmemDom_local {cid : CoreId} {dmem : Mem 32} (h : StackDmemDom cid dmem) :
    BioLocalSramDom dmem := fun a ha => (h a ha).2

theorem stackDmemDom_codeDisj {cid : CoreId} {dmem : Mem 32} (h : StackDmemDom cid dmem) :
    ∀ a : BitVec 32, a ∈ dmem →
      ¬((0#32 : BitVec 32).toNat ≤ a.toNat ∧
        a.toNat < (0#32 : BitVec 32).toNat + (coreBytes cid).size) := by
  intro a ha hbd
  have hst := (h a ha).1
  have hsz := coreBytes_size cid
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  have hle : coreTextBytes cid ≤ coreStackBase cid := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  omega

private theorem bioReadByte_imem_only {cid : CoreId} {sh₁ sh₂ : BioSharedState}
    (him : sh₁.imems.get cid = sh₂.imems.get cid) {a : BitVec 32} (ha : a.toNat < 0x1000) :
    bioReadByte cid sh₁ a = bioReadByte cid sh₂ a := by
  have htop : ((a &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    have hle : (a &&& ~~~3#32).toNat ≤ a.toNat := Nat.and_le_left
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  unfold bioReadByte bioReadWord32 routeAddr
  simp only [htop, ↓reduceIte, him]

private theorem bioKrakenRelScratch_of_imem_eq {cid : CoreId} {c : BioCoreState}
    {sh₁ sh₂ : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch cid (coreBytes cid) 0#32 c sh₁ ks)
    (hloc : BioLocalSramDom ks.data.dmem)
    (him : sh₁.imems.get cid = sh₂.imems.get cid) :
    BioKrakenRelScratch cid (coreBytes cid) 0#32 c sh₂ ks := by
  have hltOff : ∀ off,
    off < (coreBytes cid).size → (0#32 + BitVec.ofNat 32 off).toNat < 0x1000 := by
    intro off hoff
    have hsz := coreBytes_size cid
    have htb := coreTextBytes_lt_0x1000 cid
    simp only [BitVec.zero_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨⟨hrel.notTrapped, hrel.noPending, hrel.pcEven, hrel.pcEq, hrel.regsEq,
    fun a v hv => ?_, bioLocalSramDom_implies_noAliasDom hloc,
    ⟨hrel.codeEq.1, fun off hoff => Or.inl (hltOff off hoff), fun off hoff => ?_⟩, hrel.codeDisj⟩,
    hrel.x26Eq, hrel.x27Eq⟩
  · have ha := hloc a (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr
      (by rw [← Std.ExtHashMap.get?_eq_getElem?, hv]; rfl))
    rw [← bioReadByte_imem_only him ha]
    exact hrel.memEq a v hv
  · rw [← bioReadByte_imem_only him (hltOff off hoff)]
    exact hrel.codeEq.2.2 off hoff

private theorem bioReadHalf_eq_bytes_even (cid : CoreId) (sh : BioSharedState) (a : BitVec 32)
    (heven : a.getLsbD 0 = false) :
    bioReadHalf cid sh a = bioReadByte cid sh (a + 1#32) ++ bioReadByte cid sh a := by
  have hmod0 : a.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at heven
    omega
  have hwMask : (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hadd : (a + 1#32).toNat = a.toNat + 1 := by
      have := a.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    simp only [BitVec.getLsbD_and]
    by_cases h2 : i < 2
    · have h01 : (~~~3#32 : BitVec 32).getLsbD i = false := by
        match i with
        | 0 | 1 => rfl
        | _ + 2 => omega
      rw [h01]
      simp
    · have htb : ∀ n : Nat, n % 2 = 0 → ∀ j, 2 ≤ j → (n + 1).testBit j = n.testBit j := by
        intro n hn j hj
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have h2j : 2 ∣ 2 ^ j := by
          cases j with
          | zero => omega
          | succ k => exact ⟨2 ^ k, by simp [Nat.pow_succ, Nat.mul_comm]⟩
        rcases h2j with ⟨q, hq⟩
        have hqpos : 0 < q := by
          have hpow : 0 < 2 ^ j := Nat.pow_pos (by decide)
          omega
        have hdiv : (n + 1) / (2 * q) = n / (2 * q) := by
          have hrem : n % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
          have hevRem : (n % (2 * q)) % 2 = 0 := by
            rw [Nat.mod_mod_of_dvd n ⟨q, rfl⟩]
            exact hn
          have hne : n % (2 * q) + 1 < 2 * q := by omega
          have h1 : n = (2 * q) * (n / (2 * q)) + n % (2 * q) := (Nat.div_add_mod n (2 * q)).symm
          have h2 : n + 1 = (2 * q) * (n / (2 * q)) + (n % (2 * q) + 1) := by omega
          rw [h2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hne, Nat.add_zero]
        rw [hq, hdiv]
      simp only [BitVec.getLsbD, hadd, htb a.toNat hmod0 i (by omega)]
  have hw : bioReadWord32 cid sh (a + 1#32) = bioReadWord32 cid sh a := by
    unfold bioReadWord32 routeAddr
    rw [hwMask]
  have hbit1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
    rw [hbit1]
    simp only [BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
    rw [hbit1]
    have := a.isLt
    have hex : ((a + 1#32).extractLsb' 0 2).toNat = (a.toNat + 1) % 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
      omega
    rw [hex]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  unfold bioReadHalf bioReadByte
  rw [hw, hl0, hl1]
  cases a.getLsbD 1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    grind
  · simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    grind

private theorem bioFetch_eq_readU_of_rel {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch cid img baseAddr core sh ks)
    (hin : pcInImage baseAddr img.size ks.pc) :
    (core.pc.toNat - baseAddr.toNat + 2 ≤ img.size →
      bioFetchHalf cid sh core.pc = readU16LE img (core.pc.toNat - baseAddr.toNat)) ∧
    (core.pc.toNat - baseAddr.toNat + 4 ≤ img.size →
      bioFetchWord32 cid sh core.pc = readU32LE img (core.pc.toNat - baseAddr.toNat)) := by
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]
    simp [Nat.mod_eq_of_lt (by have := core.pc.isLt; omega : core.pc.toNat < 2 ^ 64)]
  have hle : baseAddr.toNat ≤ core.pc.toNat := by
    have := hin.2.1
    rwa [hpcNat] at this
  have hbo := hrel.codeEq.1
  let off := core.pc.toNat - baseAddr.toNat
  have hRB : ∀ k, off + k < img.size →
      bioReadByte cid sh (core.pc + BitVec.ofNat 32 k) = (byteAt img (off + k)).toBitVec :=
    fun k hk => by
      have ha : core.pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 (off + k) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [ha]
      exact hrel.codeEq.2.2 (off + k) hk
  refine ⟨fun h2 => ?_, fun h4 => ?_⟩
  · have h0 : bioReadByte cid sh core.pc = (byteAt img off).toBitVec := by
      simpa using hRB 0 (by omega)
    unfold bioFetchHalf readU16LE
    rw [bioReadHalf_eq_bytes_even cid sh core.pc hrel.pcEven,
      show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl, hRB 1 (by omega), h0]
  · have h0 : bioReadByte cid sh core.pc = (byteAt img off).toBitVec := by
      simpa using hRB 0 (by omega)
    have he2 : (core.pc + 2#32).getLsbD 0 = false := by
      have h0' := hrel.pcEven
      simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not, BitVec.toNat_add,
        BitVec.toNat_ofNat] at h0' ⊢
      have := core.pc.isLt
      omega
    have hadd3 : core.pc + 2#32 + 1#32 = core.pc + BitVec.ofNat 32 3 := by
      rw [BitVec.add_assoc]
      rfl
    unfold bioFetchWord32 readU32LE
    rw [bioReadHalf_eq_bytes_even cid sh core.pc hrel.pcEven,
      bioReadHalf_eq_bytes_even cid sh (core.pc + 2#32) he2,
      hadd3,
      show core.pc + 2#32 = core.pc + BitVec.ofNat 32 2 from rfl,
      show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl,
      hRB 3 (by omega), hRB 2 (by omega), hRB 1 (by omega), h0]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    grind

private theorem bioGprVal_eq_kraken {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch cid img baseAddr core sh ks) {r : Reg}
    (hr : isRv32eScratchReg r = true) :
    bioGprVal core r.toBitVec5 = ks.data.regs.get r := by
  by_cases h16 : r.toNat < 16
  · have hlt := hrel.regsEq r h16
    have hg : bioGprVal core r.toBitVec5 = core.regs.get r := by
      cases r <;> first | rfl | exact absurd h16 (by decide)
    exact hg.trans hlt.symm
  · cases r with
    | x26 => exact hrel.x26Eq.symm
    | x27 => exact hrel.x27Eq.symm
    | _ => first | exact absurd (by decide) h16 | exact absurd hr (by decide)

private theorem op_ctClass_memLoad {op : Operation} {src : MemExpr} {mw : MemWidth}
    (hint : isRv32Int64MemOp op = true) (hcls : op.ctClass = .memLoad src mw) :
    ∃ (b : Reg) (off : Int64),
      src = ⟨b, .int64 off⟩ ∧ (opSrcRegs op).1 = some b ∧
      opMemAccessSpec op = some (false, b.toBitVec5, off.toBitVec.setWidth 32,
        memWidthBytes mw) := by
  cases op <;> simp only [Operation.ctClass] at hcls <;> try cases hcls
  all_goals
    try (cases hint)
  all_goals
    cases src with
    | mk b ce =>
      cases ce with
      | int64 off => exact ⟨b, off, rfl, rfl, rfl⟩
      | _ => cases hint

private theorem op_ctClass_memStore {op : Operation} {dst : MemExpr} {mw : MemWidth}
    (hint : isRv32Int64MemOp op = true) (hcls : op.ctClass = .memStore dst mw) :
    ∃ (b : Reg) (off : Int64),
      dst = ⟨b, .int64 off⟩ ∧ (opSrcRegs op).1 = some b ∧
      opMemAccessSpec op = some (true, b.toBitVec5, off.toBitVec.setWidth 32,
        memWidthBytes mw) := by
  cases op <;> simp only [Operation.ctClass] at hcls <;> try cases hcls
  all_goals
    try (cases hint)
  all_goals
    cases dst with
    | mk b ce =>
      cases ce with
      | int64 off => exact ⟨b, off, rfl, rfl, rfl⟩
      | _ => cases hint

private theorem opMemAccessSpec_none_of_nonMem {op : Operation}
    (hL : ∀ src mw, op.ctClass ≠ .memLoad src mw)
    (hS : ∀ dst mw, op.ctClass ≠ .memStore dst mw) :
    opMemAccessSpec op = none := by
  cases op <;> first | rfl | exact absurd rfl (hL _ _) | exact absurd rfl (hS _ _)

private theorem memAccessOfLeakEvents_op_eq {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {d : DecodedBioInstr}
    (hrel : BioKrakenRelScratch cid img baseAddr core sh ks)
    (hpure : isPureRv32eScratchBioInstr d = true)
    (hdec : decodeMemAccessSpec (bioFetchHalf cid sh (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (core.pc &&& ~~~1#32)) = opMemAccessSpec d.instr.op)
    (hint : isRv32Int64MemOp d.instr.op = true)
    (hfd : fetchDecode Config.rv32imc img baseAddr ks.pc = some (d.size, d.instr)) :
    let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr ks
    bioCoreMemAccess cid core sh = memAccessOfLeakEvents Δ ∧
    (∃ tail, Δ = .fetch (ks.pc.toBitVec.setWidth 32) d.size :: tail ∧
      (tail = [] ∨ (∃ a mw, tail = [.load a mw]) ∨ (∃ a mw, tail = [.store a mw]) ∨
        (∃ e, tail = [e] ∧ e.isFetch = false ∧
          (∀ a mw, e ≠ .load a mw) ∧ (∀ a mw, e ≠ .store a mw)))) := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hopSc : opUsesOnlyRv32eScratchRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hpure).2
  have hBaseSc : ∀ b : Reg, (opSrcRegs d.instr.op).1 = some b → isRv32eScratchReg b = true := by
    intro b hb
    unfold opUsesOnlyRv32eScratchRegs at hopSc
    rcases hs : opSrcRegs d.instr.op with ⟨s1, s2⟩
    rw [hs] at hopSc hb
    dsimp only at hb
    subst hb
    simp only [Bool.and_eq_true] at hopSc
    exact hopSc.1.2
  unfold bioCoreMemAccess
  rw [hrel.notTrapped]
  simp only [Bool.false_eq_true, ↓reduceIte, hdec]
  unfold byteStepDelta
  rw [hfd]
  dsimp only
  cases hcls : d.instr.op.ctClass with
  | memLoad src mw =>
    obtain ⟨b, off, rfl, hsrc, hspec⟩ := op_ctClass_memLoad hint hcls
    have hreg := bioGprVal_eq_kraken hrel (hBaseSc b hsrc)
    simp only [hspec, Operation.leakEvents, hcls, memAccessOfLeakEvents, MemExpr.eval,
      ConstExpr.interp!, hreg]
    exact ⟨trivial, _, rfl, Or.inr (Or.inl ⟨_, _, rfl⟩)⟩
  | memStore dst mw =>
    obtain ⟨b, off, rfl, hsrc, hspec⟩ := op_ctClass_memStore hint hcls
    have hreg := bioGprVal_eq_kraken hrel (hBaseSc b hsrc)
    simp only [hspec, Operation.leakEvents, hcls, memAccessOfLeakEvents, MemExpr.eval,
      ConstExpr.interp!, hreg]
    exact ⟨trivial, _, rfl, Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))⟩
  | _ =>
    have hspec : opMemAccessSpec d.instr.op = none :=
      opMemAccessSpec_none_of_nonMem
        (fun _ _ hc => by
          rw [hcls] at hc
          cases hc)
        (fun _ _ hc => by
          rw [hcls] at hc
          cases hc)
    simp only [hspec, Operation.leakEvents, hcls, CtProfile.bao1x, ↓reduceIte,
      memAccessOfLeakEvents]
    first
    | exact ⟨trivial, _, rfl, Or.inl rfl⟩
    | exact ⟨trivial, _, rfl, Or.inr (Or.inr (Or.inr
        ⟨_, rfl, rfl, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩))⟩

private def StartsWithFetchOrNil (L : LeakTrace 32) : Prop :=
  L = [] ∨ ∃ pc sz rest, L = .fetch pc sz :: rest

private theorem obsTraceOfLeak_append_step {pc : BitVec 32} {sz : Nat}
    {Δ tail L : LeakTrace 32}
    (hΔ : Δ = .fetch pc sz :: tail)
    (hL : StartsWithFetchOrNil L)
    (htail : tail = [] ∨ (∃ a mw, tail = [.load a mw]) ∨ (∃ a mw, tail = [.store a mw]) ∨
      (∃ e, tail = [e] ∧ e.isFetch = false ∧
        (∀ a mw, e ≠ .load a mw) ∧ (∀ a mw, e ≠ .store a mw))) :
    obsTraceOfLeak (Δ ++ L) =
      { pc := pc, memAccess := memAccessOfLeakEvents Δ, status := some .stepped } ::
        obsTraceOfLeak L := by
  subst hΔ
  rcases htail with rfl | ⟨a, mw, rfl⟩ | ⟨a, mw, rfl⟩ | ⟨e, rfl, hnf, hnl, hns⟩
  · rcases hL with rfl | ⟨pc2, sz2, rest, rfl⟩ <;> rfl
  · rfl
  · rfl
  · cases e with
    | fetch _ _ => cases hnf
    | load a mw => exact absurd rfl (hnl a mw)
    | store a mw => exact absurd rfl (hns a mw)
    | _ => rcases hL with rfl | ⟨pc2, sz2, rest, rfl⟩ <;> rfl

private theorem bioSharedState_eq_imem_set {cid : CoreId} {sh₀ sh₁ : BioSharedState}
    (hf : sh₁.fifos = sh₀.fifos) (hg : sh₁.gpio = sh₀.gpio)
    (he : sh₁.eventBits = sh₀.eventBits) (hfe : sh₁.fifoEvents = sh₀.fifoEvents)
    (hex : sh₁.extMem = sh₀.extMem) (hfl : sh₁.filter = sh₀.filter)
    (hi : sh₁.irqCfg = sh₀.irqCfg)
    (hoth : ∀ c' : CoreId, c' ≠ cid → sh₁.imems.get c' = sh₀.imems.get c') :
    sh₁ = { sh₀ with imems := sh₀.imems.set cid (sh₁.imems.get cid) } := by
  have him : sh₁.imems = sh₀.imems.set cid (sh₁.imems.get cid) := by
    cases h0 : sh₀.imems
    cases h1 : sh₁.imems
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · have h1' := hoth 1 (by decide)
      have h2' := hoth 2 (by decide)
      have h3' := hoth 3 (by decide)
      simp [h0, h1, Vec4.get, Vec4.set] at h1' h2' h3' ⊢
      exact ⟨h1', h2', h3'⟩
    · have h0' := hoth 0 (by decide)
      have h2' := hoth 2 (by decide)
      have h3' := hoth 3 (by decide)
      simp [h0, h1, Vec4.get, Vec4.set] at h0' h2' h3' ⊢
      exact ⟨h0', h2', h3'⟩
    · have h0' := hoth 0 (by decide)
      have h1' := hoth 1 (by decide)
      have h3' := hoth 3 (by decide)
      simp [h0, h1, Vec4.get, Vec4.set] at h0' h1' h3' ⊢
      exact ⟨h0', h1', h3'⟩
    · have h0' := hoth 0 (by decide)
      have h1' := hoth 1 (by decide)
      have h2' := hoth 2 (by decide)
      simp [h0, h1, Vec4.get, Vec4.set] at h0' h1' h2' ⊢
      exact ⟨h0', h1', h2'⟩
  cases sh₀
  cases sh₁
  simp only at hf hg he hfe hex hfl hi him
  subst hf hg he hfe hex hfl hi
  exact congrArg (fun m => BioSharedState.mk _ _ _ _ m _ _ _) him

private theorem wordMem_readWord_writeMasked_ne' {n : Nat} (m : WordMem n) {idx₁ idx₂ : BitVec n}
    (hne : idx₁ ≠ idx₂) (wdata : BitVec 32) (wstrb : BitVec 4) :
    (m.writeMasked idx₁ wdata wstrb).readWord idx₂ = m.readWord idx₂ := by
  unfold WordMem.writeMasked; split <;> first | rfl | exact WordMem.readWord_writeWord_ne m hne _

private theorem bioWriteMasked_local_stack_props (cid : CoreId) (sh : BioSharedState)
    {a : BitVec 32} (ha : coreStackBase cid ≤ a.toNat ∧ a.toNat < 0x1000)
    (w : BitVec 32) (strb : BitVec 4) :
    (bioWriteMasked cid sh a w strb).extMem = sh.extMem ∧
    imemAgreeOutside (sh.imems.get cid) ((bioWriteMasked cid sh a w strb).imems.get cid)
      (coreStackWord cid) 1024 := by
  have hexEq : (a &&& ~~~3#32).extractLsb' 2 10 = a.extractLsb' 2 10 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hbit : (~~~3#32 : BitVec 32).getLsbD (2 + j) = true := by
      have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by
        omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hj, hbit, Bool.and_true,
      decide_true, Bool.true_and]
  have hidxNat : ((a &&& ~~~3#32).extractLsb' 2 10).toNat = a.toNat / 4 := by
    rw [hexEq]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  have htop : ((a &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    have hle : (a &&& ~~~3#32).toNat ≤ a.toNat := Nat.and_le_left
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  unfold bioWriteMasked routeAddr
  simp only [htop, ↓reduceIte, true_and]
  have hget : (sh.imems.set cid
      ((sh.imems.get cid).writeMasked ((a &&& ~~~3#32).extractLsb' 2 10) w strb)).get cid =
      (sh.imems.get cid).writeMasked ((a &&& ~~~3#32).extractLsb' 2 10) w strb := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
  rw [hget]
  intro i hi hout
  have hbase : 4 * coreStackWord cid = coreStackBase cid := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  have hne : (a &&& ~~~3#32).extractLsb' 2 10 ≠ BitVec.ofNat 10 i := by
    intro heq
    have htn := congrArg BitVec.toNat heq
    rw [hidxNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] at htn
    omega
  exact wordMem_readWord_writeMasked_ne' _ hne _ _

private def effectsStackStores (cid : CoreId) : Kraken.RISCV.Effects 32 → Prop
  | .done _ => True
  | .require_read_access _ k | .require_write_access _ k | .require_exec_access _ k =>
    effectsStackStores cid (k ())
  | .nonmem_load _ _ _ k => ∀ v m, effectsStackStores cid (k v m)
  | @Kraken.Effects.nonmem_store _ _ _ a _ _ k =>
    (coreStackBase cid ≤ a.toNat ∧ a.toNat < 0x1000) ∧ ∀ m, effectsStackStores cid (k m)
  | _ => True

private theorem evalBioEffects_local_stack_props (cid : CoreId) (sh : BioSharedState)
    (eff : Kraken.RISCV.Effects 32) (hok : effectsStackStores cid eff) :
    ∀ st' sh', evalBioEffects cid sh eff = some (st', sh') →
      sh'.extMem = sh.extMem ∧
      imemAgreeOutside (sh.imems.get cid) (sh'.imems.get cid) (coreStackWord cid) 1024 := by
  induction eff generalizing sh with
  | done _ =>
    intro _ _ hev
    cases hev
    exact ⟨rfl, fun _ _ _ => rfl⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    intro st' sh' hev
    exact ih () sh hok st' sh' hev
  | nonmem_load _ _ _ _ ih =>
    intro st' sh' hev
    exact ih _ _ sh (hok _ _) st' sh' hev
  | nonmem_store _ a _ _ ih =>
    intro st' sh' hev
    rcases hok with ⟨ha, hk⟩
    have hwr := fun w s => bioWriteMasked_local_stack_props cid sh ha w s
    dsimp only [evalBioEffects] at hev
    split at hev
    · have ⟨he1, hi1⟩ := ih _ _ (hk _) st' sh' hev
      exact ⟨he1.trans (hwr _ _).1, fun w hw hout => (hi1 w hw hout).trans ((hwr _ _).2 w hw hout)⟩
    · split at hev
      · have ⟨he1, hi1⟩ := ih _ _ (hk _) st' sh' hev
        exact ⟨he1.trans (hwr _ _).1,
          fun w hw hout => (hi1 w hw hout).trans ((hwr _ _).2 w hw hout)⟩
      · have ⟨he1, hi1⟩ := ih _ _ (hk _) st' sh' hev
        exact ⟨he1.trans (hwr _ _).1,
          fun w hw hout => (hi1 w hw hout).trans ((hwr _ _).2 w hw hout)⟩
  | _ =>
    intro _ _ hev
    cases hev

private theorem effectsStackStores_require_access {cid : CoreId}
    {k : Unit → Kraken.RISCV.Effects 32}
    {ctor : Std.Rco (Kraken.AddressBound 32) → (Unit → Kraken.RISCV.Effects 32) →
      Kraken.RISCV.Effects 32}
    (hctor : ∀ r f, effectsStackStores cid (ctor r f) = effectsStackStores cid (f ()))
    {addr sz : BitVec 32} (hk : effectsStackStores cid (k ())) :
    effectsStackStores cid (Kraken.require_access ctor addr sz k) := by
  unfold Kraken.require_access
  dsimp only
  split <;> simp only [hctor, hk]

private theorem effectsReach_require_access {ms' : MachineState 32}
    {k : Unit → Kraken.RISCV.Effects 32}
    {ctor : Std.Rco (Kraken.AddressBound 32) → (Unit → Kraken.RISCV.Effects 32) →
      Kraken.RISCV.Effects 32}
    (hctor : ∀ r f, effectsReach ms' (ctor r f) → effectsReach ms' (f ()))
    {addr sz : BitVec 32} (h : effectsReach ms' (Kraken.require_access ctor addr sz k)) :
    effectsReach ms' (k ()) := by
  unfold Kraken.require_access at h
  dsimp only at h
  split at h
  · exact hctor _ _ h
  · exact hctor _ _ (hctor _ _ h)

private theorem stepCore_local_stack_props {cid : CoreId} {core : BioCoreState}
    {sh : BioSharedState} {ks ks' : MachineState 32} {d : DecodedBioInstr}
    (hrel : BioKrakenRelScratch cid (coreBytes cid) 0#32 core sh ks)
    (hloc : BioLocalSramDom ks.data.dmem)
    (hbd : bioDecode (bioFetchHalf cid sh (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (core.pc &&& ~~~1#32)) = some d)
    (hpure : isPureRv32eScratchBioInstr d = true)
    (hint : isRv32Int64MemOp d.instr.op = true)
    (hstoreGe : ∀ (rs2 b : Reg) (off : Int64),
      (d.instr.op = .SB rs2 ⟨b, .int64 off⟩ ∨ d.instr.op = .SH rs2 ⟨b, .int64 off⟩ ∨
       d.instr.op = .SW rs2 ⟨b, .int64 off⟩) →
      (ks.data.regs.get b + off.toBitVec.setWidth 32) ∈ ks.data.dmem →
      coreStackBase cid ≤ (ks.data.regs.get b + off.toBitVec.setWidth 32).toNat)
    (hexec : effectsReach ks' (execDecoded Config.rv32imc ks d.size d.instr .done)) :
    (stepCore cid core sh {}).2.1.extMem = sh.extMem ∧
    imemAgreeOutside (sh.imems.get cid) ((stepCore cid core sh {}).2.1.imems.get cid)
      (coreStackWord cid) 1024 := by
  have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
  rw [stepCore_eq_clean_of_wellFormed cid core sh {} hrel.notTrapped hrel.noPending hbd hwf]
  have hdev : ∀ c' sh' rd w,
      (applyDeviceWrite c' sh' rd w).2.extMem = sh'.extMem ∧
      (applyDeviceWrite c' sh' rd w).2.imems = sh'.imems :=
    fun _ _ rd _ => by cases rd <;> exact ⟨rfl, rfl⟩
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hopSc := ((Bool.and_eq_true _ _).mp hpure).2
  have hStoreAddr : ∀ (rs2 : Reg) (b : Reg) (off : Int64),
      (d.instr.op = .SB rs2 ⟨b, .int64 off⟩ ∨ d.instr.op = .SH rs2 ⟨b, .int64 off⟩ ∨
       d.instr.op = .SW rs2 ⟨b, .int64 off⟩) →
      coreStackBase cid ≤
        ((archEvalRegs cid core sh {} d.instr.op).get b + off.toBitVec.setWidth 32).toNat ∧
      ((archEvalRegs cid core sh {} d.instr.op).get b + off.toBitVec.setWidth 32).toNat <
        0x1000 := by
    intro rs2 b off hst
    have hbaseSc : isRv32eScratchReg b = true := by
      rcases hst with h | h | h <;>
        (rw [h] at hopSc
         simp only [opUsesOnlyRv32eScratchRegs, opSrcRegs, Bool.and_eq_true] at hopSc
         exact hopSc.1.2)
    have hReadSc : ∀ r : Reg, isRv32eScratchReg r = true →
        readBioReg cid core sh {} r = ks.data.regs.get r := fun r hr => by
      by_cases h16 : r.toNat < 16
      · have hrg : readBioReg cid core sh {} r = core.regs.get r := by
          cases r <;> first | rfl | exact absurd h16 (by decide)
        exact hrg.trans (hrel.regsEq r h16).symm
      · cases r with
        | x26 => exact hrel.x26Eq.symm
        | x27 => exact hrel.x27Eq.symm
        | _ => first | exact absurd (by decide) h16 | exact absurd hr (by decide)
    have hbaseEq : (archEvalRegs cid core sh {} d.instr.op).get b = ks.data.regs.get b := by
      have hsrc : opSrcRegs d.instr.op = (some b, some rs2) := by
        rcases hst with h | h | h <;> simp [h, opSrcRegs]
      unfold archEvalRegs
      rw [hsrc]
      dsimp only
      by_cases h2ge : rs2.toNat ≥ 16
      · simp only [h2ge, ↓reduceIte]
        by_cases heq : b = rs2
        · subst heq
          rw [RegFile.get_set_same _ (fun h0 => by subst h0; exact absurd h2ge (by decide))]
          exact hReadSc b hbaseSc
        · rw [RegFile.get_set_of_ne _ (Ne.symm heq)]
          by_cases h1ge : b.toNat ≥ 16
          · simp only [h1ge, ↓reduceIte]
            rw [RegFile.get_set_same _ (fun h0 => by subst h0; exact absurd h1ge (by decide))]
            exact hReadSc b hbaseSc
          · simp only [h1ge, ↓reduceIte]
            rw [BioRegs.toRegFile_get_lt16 _ (by omega)]
            exact (hrel.regsEq b (by omega)).symm
      · simp only [h2ge, ↓reduceIte]
        by_cases h1ge : b.toNat ≥ 16
        · simp only [h1ge, ↓reduceIte]
          rw [RegFile.get_set_same _ (fun h0 => by subst h0; exact absurd h1ge (by decide))]
          exact hReadSc b hbaseSc
        · simp only [h1ge, ↓reduceIte]
          rw [BioRegs.toRegFile_get_lt16 _ (by omega)]
          exact (hrel.regsEq b (by omega)).symm
    rw [hbaseEq]
    have hmem0 : ks.data.regs.get b + off.toBitVec.setWidth 32 ∈ ks.data.dmem := by
      unfold execDecoded Instr.interp at hexec
      rcases hst with hop | hop | hop <;>
        (rw [hop] at hexec
         unfold Operation.interp MemExpr.eval ConstExpr.interp! MachineData.store at hexec
         dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits] at hexec
         split at hexec
         · cases hexec
         · have hexec'' := effectsReach_require_access
             (ctor := Kraken.Effects.require_write_access) (fun _ _ h => h) hexec
           cases hld : Mem.loadInt ks.data.dmem
               (ks.data.regs.get b + off.toBitVec.setWidth 32) _ with
           | none =>
             rw [hld] at hexec''
             cases hexec''
           | some _ =>
             rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hld
             cases h0 : ks.data.dmem[ks.data.regs.get b + off.toBitVec.setWidth 32]? with
             | none =>
               simp [List.range, List.range.loop, h0] at hld
             | some v =>
               exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h0]; rfl))
    exact ⟨hstoreGe rs2 b off hst hmem0, hloc _ hmem0⟩
  have hStoreEff : ∀ {rf : RegFile 32} {mw : MemWidth} {addr : BitVec 32} {v : mw.type}
      {ret : MachineData 32 → Kraken.RISCV.Effects 32},
      (coreStackBase cid ≤ addr.toNat ∧ addr.toNat < 0x1000) →
      (∀ md, effectsStackStores cid (ret md)) →
      effectsStackStores cid (MachineData.store
        { regs := rf, dmem := ∅, csrs := {} } addr v ret) := fun hL hret => by
    unfold MachineData.store
    split
    · trivial
    · refine effectsStackStores_require_access
        (ctor := Kraken.Effects.require_write_access) (fun _ _ => rfl) ?_
      cases Mem.loadInt (∅ : Mem 32) _ _ with
      | some _ => exact hret _
      | none => exact ⟨hL, fun _ => hret _⟩
  have hLoadEff : ∀ {rf : RegFile 32} (addr : BitVec 32) (mw : MemWidth)
      {ret : mw.type → MachineData 32 → Kraken.RISCV.Effects 32},
      (∀ v md, effectsStackStores cid (ret v md)) →
      effectsStackStores cid (MachineData.load
        { regs := rf, dmem := ∅, csrs := {} } addr mw ret) := by
    intro rf addr mw ret hret
    unfold MachineData.load
    split
    · simp [effectsStackStores]
    · refine effectsStackStores_require_access
        (ctor := Kraken.Effects.require_read_access) (fun _ _ => rfl) ?_
      cases Mem.loadInt (∅ : Mem 32) _ _ with
      | some _ => exact hret _ _
      | none => exact fun _ _ => hret _ _
  unfold stepCoreCleanOp
  cases checkArchReadBlock core sh d.instr.op with
  | some _ => exact ⟨rfl, fun _ _ _ => rfl⟩
  | none =>
    dsimp only
    cases hdp : execBioDatapathOp cid (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs cid core sh {} d.instr.op) (core.pc &&& ~~~1#32) d.instr.op d.size
        (opArchRd d.instr.op) with
    | none => exact ⟨rfl, fun _ _ _ => rfl⟩
    | some res =>
      rcases res with ⟨np, wb, shM⟩
      have hshM : shM.extMem = sh.extMem ∧
          imemAgreeOutside (sh.imems.get cid) (shM.imems.get cid) (coreStackWord cid) 1024 := by
        have hpop : (popMaskedFifos sh (archFifoRdMask d.instr.op)).extMem = sh.extMem ∧
            (popMaskedFifos sh (archFifoRdMask d.instr.op)).imems = sh.imems := ⟨rfl, rfl⟩
        rw [← hpop.1, ← hpop.2]
        unfold execBioDatapathOp at hdp
        dsimp only at hdp
        cases hev : evalBioEffects cid (popMaskedFifos sh (archFifoRdMask d.instr.op)) _ with
        | some p =>
          rw [hev] at hdp
          cases hdp
          refine evalBioEffects_local_stack_props cid _ _ ?_ _ _ hev
          cases hop : d.instr.op
          case SB rs2 mem =>
            cases mem with
            | mk b ce =>
              cases ce with
              | int64 off =>
                have ha := hStoreAddr rs2 b off (.inl hop)
                rw [hop] at ha
                dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, Config.bits,
                  Xlen.bits]
                exact hStoreEff ha (fun _ => trivial)
              | _ => rw [hop] at hint; cases hint
          case SH rs2 mem =>
            cases mem with
            | mk b ce =>
              cases ce with
              | int64 off =>
                have ha := hStoreAddr rs2 b off (.inr (.inl hop))
                rw [hop] at ha
                dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, Config.bits,
                  Xlen.bits]
                exact hStoreEff ha (fun _ => trivial)
              | _ => rw [hop] at hint; cases hint
          case SW rs2 mem =>
            cases mem with
            | mk b ce =>
              cases ce with
              | int64 off =>
                have ha := hStoreAddr rs2 b off (.inr (.inr hop))
                rw [hop] at ha
                dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, Config.bits,
                  Xlen.bits]
                exact hStoreEff ha (fun _ => trivial)
              | _ => rw [hop] at hint; cases hint
          case SD => rw [hop] at hint; cases hint
          case LB | LBU | LH | LHU | LW =>
            dsimp only [Operation.interp, Config.bits, Xlen.bits]
            exact hLoadEff _ _ (fun _ _ => trivial)
          case LWU | LD => rw [hop] at hint; cases hint
          all_goals
            dsimp only [Operation.interp, MachineData.setReg, effectsStackStores]
            repeat (first | split | trivial)
        | none =>
          rw [hev] at hdp
          cases hop : d.instr.op <;> rw [hop] at hdp <;>
            simp only [execMisalignedFallback] at hdp
          case SH rs2 mem =>
            cases mem with
            | mk b ce =>
              cases ce with
              | int64 off =>
                have ha := hStoreAddr rs2 b off (.inr (.inl hop))
                rw [hop] at ha
                dsimp only [MemExpr.eval, ConstExpr.interp!] at hdp
                cases hdp
                unfold bioWriteHalf
                exact bioWriteMasked_local_stack_props cid _ ha _ _
              | _ => rw [hop] at hint; cases hint
          case SW rs2 mem =>
            cases mem with
            | mk b ce =>
              cases ce with
              | int64 off =>
                have ha := hStoreAddr rs2 b off (.inr (.inr hop))
                rw [hop] at ha
                dsimp only [MemExpr.eval, ConstExpr.interp!] at hdp
                cases hdp
                unfold bioWriteWord32
                exact bioWriteMasked_local_stack_props cid _ ha _ _
              | _ => rw [hop] at hint; cases hint
          all_goals
            cases hdp <;> exact ⟨rfl, fun _ _ _ => rfl⟩
      cases opArchRd d.instr.op <;> cases wb <;> dsimp only
      all_goals try exact hshM
      rename_i rd wdata
      cases checkWriteBlock shM {} rd with
      | none =>
        have ⟨hd1, hd2⟩ := hdev core shM rd wdata
        exact ⟨hd1.trans hshM.1, by rw [hd2]; exact hshM.2⟩
      | some _ =>
        cases archHasSideEffectOrVolatileRead d.instr.op
        · exact ⟨rfl, fun _ _ _ => rfl⟩
        · exact hshM

/-! ## 4. Master `byteStepCT` → `CoreObsIoExec` Lifter -/

private theorem eventually_ct_leak_ext {img : ByteArray} {baseAddr : BitVec 32}
    {Q : MachineStateCT 32 → Prop} {st₀ : MachineStateCT 32}
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr) Q st₀) :
    ∃ stF Ls, Q stF ∧ stF.leak = st₀.leak ++ Ls := by
  induction hev with
  | done st hq => exact ⟨st, [], hq, by simp⟩
  | step st midP hstep _ ih =>
    have hstep1 := (byteStepCT_iff_byteStep1_delta ..).mp hstep
    rcases st with ⟨ks, k⟩
    by_cases hin : pcInImage baseAddr img.size ks.pc
    · obtain ⟨ks1, _, hmid1⟩ := byteStepRel_exists hstep1
      obtain ⟨stF, Ls, hqF, hExt⟩ := ih _ hmid1
      exact ⟨stF, byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr ks ++ Ls, hqF,
        by simpa [List.append_assoc] using hExt⟩
    · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr ks = [] := by
        unfold byteStepDelta fetchDecode
        simp [hin]
      have hmid : midP ⟨ks, k⟩ := by
        unfold byteStep1 stepB at hstep1
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hstep1
        exact hstep1
      exact ih _ hmid

private theorem coreObsIoExec_of_kraken_ct_range_aux {cid : CoreId} {baseWord : Nat}
    {ks₀ : MachineState 32} {k₀ L : LeakTrace 32}
    {Qct : MachineStateCT 32 → Prop} {Q : MachineState 32 → Prop}
    (hge : coreRodataWord cid ≤ baseWord) (hle : baseWord ≤ 1024)
    (hdom₀ : RangeDmemDom baseWord ks₀.data.dmem)
    (hpureL : LeakPureOnCore cid L)
    (hstoreOk : (∀ a : BitVec 32, a ∈ ks₀.data.dmem → coreStackBase cid ≤ a.toNat) ∨
      (∀ a mw, LeakEvent.store a mw ∈ L → coreStackBase cid ≤ a.toNat))
    (hQct : ∀ st, Qct st → st.leak = k₀ ++ L ∧ Q st.ms)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (coreBytes cid) 0#32)
      Qct ⟨ks₀, k₀⟩) :
    StartsWithFetchOrNil L ∧
    ∀ (c₀ : BioCoreState) (im₀ : Imem),
      coreImemLoaded cid im₀ → BioImemKrakenRel cid c₀ im₀ ks₀ →
      CoreObsIoExec cid (pureStepsOfLeak L)
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' => ∃ ks', Q ks' ∧ coreImemLoaded cid im' ∧
          BioImemKrakenRel cid c' im' ks' ∧
          imemAgreeOutside im₀ im' baseWord 1024 ∧
          (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem)) := by
  generalize hst₀ : (⟨ks₀, k₀⟩ : MachineStateCT 32) = st₀ at hev
  induction hev generalizing ks₀ k₀ L with
  | done st hq =>
    cases hst₀
    rcases hQct ⟨ks₀, k₀⟩ hq with ⟨hlk, hqm⟩
    have hLnil : L = [] := by
      have hlen := congrArg List.length hlk
      simp only [List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hLnil
    exact ⟨.inl rfl, fun c₀ im₀ hload hrel =>
      .nil fun c im ⟨hc, him⟩ =>
        ⟨ks₀, hqm, him ▸ hload, hc ▸ him ▸ hrel, fun _ _ _ => by rw [him], fun _ => Iff.rfl⟩⟩
  | step st midP hstep hnext ih =>
    cases hst₀
    have hstep1 : byteStep1 Config.rv32imc (coreBytes cid) 0#32 ks₀ (fun ms' =>
        midP ⟨ms', k₀ ++ byteStepDelta Config.rv32imc CtProfile.bao1x (coreBytes cid) 0#32 ks₀⟩) :=
      (byteStepCT_iff_byteStep1_delta ..).mp hstep
    by_cases hin : pcInImage 0#32 (coreBytes cid).size ks₀.pc
    · let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x (coreBytes cid) 0#32 ks₀
      obtain ⟨ks1', hr1, hmid1'⟩ := byteStepRel_exists hstep1
      obtain ⟨stF, Ls, hqF, hExt⟩ := eventually_ct_leak_ext (hnext _ hmid1')
      have hLkF := (hQct stF hqF).1
      have hLeq : L = Δ ++ Ls := by
        have heq : k₀ ++ L = (k₀ ++ Δ) ++ Ls := hLkF.symm.trans hExt
        rw [List.append_assoc] at heq
        exact List.append_cancel_left heq
      have hQct' : ∀ st, Qct st → st.leak = (k₀ ++ Δ) ++ Ls ∧ Q st.ms := fun st hq => by
        rcases hQct st hq with ⟨hl, hm⟩
        exact ⟨by simpa [hLeq, List.append_assoc] using hl, hm⟩
      obtain ⟨sz, ins, hfd, _, hexec1⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr1
      have hΔshape0 := byteStepDelta_shape_of_inImage (prof := CtProfile.bao1x) hin hr1
      rcases hΔshape0 with ⟨sz0, w0, _, hΔeq0, _⟩
      have hfetchMem : LeakEvent.fetch (ks₀.pc.toBitVec.setWidth 32) sz0 ∈ Δ := by
        dsimp only [Δ]
        rw [hΔeq0]
        simp
      have hpurePc : PurePcOk cid (ks₀.pc.toBitVec.setWidth 32) :=
        hpureL _ _ (hLeq ▸ List.mem_append_left Ls hfetchMem)
      rcases hpurePc with ⟨hpcEv, hpcLt, d, hpureD, hngD, hintD, hdecD⟩
      have hΔpure : LeakPureOnCore cid Ls := fun p s hm =>
        hpureL p s (hLeq ▸ List.mem_append_right Δ hm)
      have hHeadAll : StartsWithFetchOrNil L := by
        rw [hLeq]
        exact .inr ⟨ks₀.pc.toBitVec.setWidth 32, sz0, w0 ++ Ls, by
          dsimp only [Δ]
          rw [hΔeq0, List.cons_append]⟩
      refine ⟨hHeadAll, fun c₀ im₀ hload₀ hrel₀ => ?_⟩
      let shBase : BioSharedState := {}
      let sh₀ : BioSharedState := { shBase with imems := shBase.imems.set cid im₀ }
      have him₀ : sh₀.imems.get cid = im₀ := by
        rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
      have hr₀ := hrel₀ sh₀ him₀
      have hpcEq : c₀.pc = ks₀.pc.toBitVec.setWidth 32 := by
        rw [hr₀.pcEq, int64_setWidth32_zeroExtend]
      have hpcAl : c₀.pc &&& ~~~1#32 = c₀.pc := by
        have hpcOf : c₀.pc = BitVec.ofNat 32 c₀.pc.toNat := by simp
        rw [hpcOf]
        exact X25519_1Bio.bv32_even_and_not1 (by rw [hpcEq]; exact hpcEv)
          (by have := coreTextBytes_lt_0x1000 cid; rw [hpcEq]; omega)
      have hMatch : d.size = sz ∧ d.instr = ins := by
        have ⟨hbd0, _⟩ := hdecD (him₀ ▸ hload₀)
        rw [← hpcEq] at hbd0
        have hpcNat : ks₀.pc.toUInt64.toNat = c₀.pc.toNat := by
          rw [hr₀.pcEq]
          simp [Nat.mod_eq_of_lt (by have := c₀.pc.isLt; omega : c₀.pc.toNat < 2 ^ 64)]
        obtain ⟨hloFn, hw32Fn⟩ := bioFetch_eq_readU_of_rel hr₀ hin
        unfold fetchDecode at hfd
        simp only [hin, ↓reduceIte, hpcNat] at hfd
        split at hfd
        · split at hfd
          · rename_i _ h2
            have h0s : (0#32 : BitVec 32).toNat = 0 := rfl
            simp only [h0s, Nat.sub_zero] at hloFn hw32Fn hfd h2
            by_cases h32 : ((readU16LE (coreBytes cid) c₀.pc.toNat).extractLsb' 0 2 == 3#2) = true
            · rw [ite_eq_left h32] at hfd
              split at hfd
              · rename_i h4
                rw [hpcAl, hloFn h2, hw32Fn h4] at hbd0
                unfold bioDecode at hbd0
                rw [ite_eq_left h32] at hbd0
                cases hd32 : decode32 .RV32 (readU32LE (coreBytes cid) c₀.pc.toNat) with
                | none =>
                  rw [hd32] at hfd
                  cases hfd
                | some ins0 =>
                  rw [hd32] at hfd hbd0
                  cases hfd
                  dsimp only at hbd0
                  cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hbd0
                  · cases hbd0
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      Option.some.injEq] at hbd0
                    subst hbd0
                    exact ⟨rfl, rfl⟩
              · cases hfd
            · rw [ite_eq_right h32] at hfd
              rw [hpcAl, hloFn h2] at hbd0
              unfold bioDecode at hbd0
              rw [ite_eq_right h32] at hbd0
              cases hd16 : decode16 .RV32 (readU16LE (coreBytes cid) c₀.pc.toNat) with
              | none =>
                rw [hd16] at hfd
                cases hfd
              | some ins0 =>
                rw [hd16] at hfd hbd0
                cases hfd
                dsimp only at hbd0
                cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hbd0
                · cases hbd0
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    Option.some.injEq] at hbd0
                  subst hbd0
                  exact ⟨rfl, rfl⟩
          · cases hfd
        · cases hfd
      have hfd' : fetchDecode Config.rv32imc (coreBytes cid) 0#32 ks₀.pc = some (d.size,
        d.instr) := by
        rw [hMatch.1, hMatch.2]
        exact hfd
      have hObs0 : bioCoreMemAccess cid c₀ sh₀ = memAccessOfLeakEvents Δ ∧
          ∃ tail, Δ = .fetch (ks₀.pc.toBitVec.setWidth 32) d.size :: tail ∧
            (tail = [] ∨ (∃ a mw, tail = [.load a mw]) ∨ (∃ a mw, tail = [.store a mw]) ∨
              (∃ e, tail = [e] ∧ e.isFetch = false ∧
                (∀ a mw, e ≠ .load a mw) ∧ (∀ a mw, e ≠ .store a mw))) := by
        have ⟨_, hma0⟩ := hdecD (him₀ ▸ hload₀)
        rw [← hpcEq] at hma0
        exact memAccessOfLeakEvents_op_eq hr₀ hpureD hma0 hintD hfd'
      rcases hObs0.2 with ⟨tail, hΔt, htail⟩
      have hbio0 : match bioDecode (bioFetchHalf cid sh₀ c₀.pc) (bioFetchWord32 cid sh₀ c₀.pc) with
          | some d => isPureRv32eScratchBioInstr d = true | none => False := by
        have ⟨hbd0, _⟩ := hdecD (him₀ ▸ hload₀)
        rw [← hpcEq, hpcAl] at hbd0
        rw [hbd0]
        exact hpureD
      have hsim0 := stepCore_simulates_byteStep1_scratch (env := {}) hr₀ hin hstep1 hbio0
      rcases hst0 : stepCore cid c₀ sh₀ {} with ⟨c1_0, sh1_0, st1_0⟩
      dsimp only at hsim0
      rw [hst0] at hsim0
      rcases hsim0 with ⟨_, _, _, _, _, _, _, _, _, ks1_0, hdom1_0, _, hmid1_0⟩
      have hdom1_0' : RangeDmemDom baseWord ks1_0.data.dmem :=
        fun a ha => hdom₀ a ((hdom1_0 a).mp ha)
      have hstore1_0 : (∀ a : BitVec 32, a ∈ ks1_0.data.dmem → coreStackBase cid ≤ a.toNat) ∨
          (∀ a mw, LeakEvent.store a mw ∈ Ls → coreStackBase cid ≤ a.toNat) :=
        hstoreOk.elim (fun hd => .inl fun a ha => hd a ((hdom1_0 a).mp ha))
          (fun hl => .inr fun a mw hm => hl a mw (hLeq ▸ List.mem_append_right Δ hm))
      have hHeadLs : StartsWithFetchOrNil Ls :=
        (ih ⟨ks1_0, k₀ ++ Δ⟩ hmid1_0 hdom1_0' hΔpure hstore1_0 hQct' rfl).1
      have hPureApp : pureStepsOfLeak L =
          (c₀.pc, memAccessOfLeakEvents Δ, .pure) :: pureStepsOfLeak Ls := by
        unfold pureStepsOfLeak
        rw [hLeq, obsTraceOfLeak_append_step (hpcEq ▸ hΔt) hHeadLs htail]
        rfl
      rw [hPureApp]
      let M : BioCoreState → Imem → Prop := fun c' im' =>
        CoreObsIoExec cid (pureStepsOfLeak Ls) (fun c1 im1 => c1 = c' ∧ im1 = im')
          (fun cF imF => ∃ ks', Q ks' ∧ coreImemLoaded cid imF ∧
            BioImemKrakenRel cid cF imF ks' ∧
            imemAgreeOutside im₀ imF baseWord 1024 ∧
            (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem))
      refine .step (fun c im sh hEq him => ?_) (CoreObsIoExec.bind_state fun _ _ hm => hm)
      rcases hEq with ⟨rfl, rfl⟩
      have hr := hrel₀ sh him
      have ⟨hbd, hma⟩ := hdecD (him ▸ hload₀)
      rw [← hpcEq] at hbd hma
      have hbio : match bioDecode (bioFetchHalf cid sh c.pc) (bioFetchWord32 cid sh c.pc) with
          | some d => isPureRv32eScratchBioInstr d = true | none => False := by
        rw [← hpcAl, hbd]
        exact hpureD
      have hsim := stepCore_simulates_byteStep1_scratch (env := {}) hr hin hstep1 hbio
      have hexecD : effectsReach ks1' (execDecoded Config.rv32imc ks₀ d.size d.instr .done) := by
        rw [hMatch.1, hMatch.2]
        exact hexec1
      have hstoreGe : ∀ (rs2 b : Reg) (off : Int64),
          (d.instr.op = .SB rs2 ⟨b, .int64 off⟩ ∨ d.instr.op = .SH rs2 ⟨b, .int64 off⟩ ∨
           d.instr.op = .SW rs2 ⟨b, .int64 off⟩) →
          (ks₀.data.regs.get b + off.toBitVec.setWidth 32) ∈ ks₀.data.dmem →
          coreStackBase cid ≤ (ks₀.data.regs.get b + off.toBitVec.setWidth 32).toNat := by
        intro rs2 b off hst hmem
        rcases hstoreOk with hd | hl
        · exact hd _ hmem
        · have hmemΔ : ∃ mw,
            LeakEvent.store (ks₀.data.regs.get b + off.toBitVec.setWidth 32) mw ∈ Δ := by
            dsimp only [Δ]
            unfold byteStepDelta
            rw [hfd']
            dsimp only [Operation.leakEvents]
            rcases hst with hop | hop | hop <;>
              (rw [hop]; dsimp only [Operation.ctClass, MemExpr.eval, ConstExpr.interp!]
               exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)
          rcases hmemΔ with ⟨mw, hmw⟩
          exact hl _ mw (hLeq ▸ List.mem_append_left Ls hmw)
      have hlocProps := stepCore_local_stack_props hr (rangeDmemDom_local hdom₀)
        hbd hpureD hintD hstoreGe hexecD
      rcases hst : stepCore cid c sh {} with ⟨c1, sh1, st1⟩
      dsimp only at hsim hlocProps
      rw [hst] at hsim hlocProps
      rcases hlocProps with ⟨hext, hagStack1⟩
      rcases hsim with ⟨rfl, hfif, hgp, hevb, hfev, hflt, hirq, hoth, hoff,
        ks1, hdom1, hr1', hmid1⟩
      have hirr : ∀ env, stepCore cid c sh env = (c1, sh1, .stepped) := fun env => by
        rw [← hst]
        exact stepCore_env_irrelevant_of_pureRv32eScratch cid c sh env {}
          hr.notTrapped hr.noPending hbd hpureD
      have hsh1 : sh1 = { sh with imems := sh.imems.set cid (sh1.imems.get cid) } :=
        bioSharedState_eq_imem_set hfif hgp hevb hfev hext hflt hirq hoth
      have hag1 : imemAgreeOutside im (sh1.imems.get cid) baseWord 1024 :=
        him ▸ imemAgreeOutside_of_offDmem_range hdom₀ hoff
      have hload1 : coreImemLoaded cid (sh1.imems.get cid) := by
        intro j hj
        have hltw : j / 2 < baseWord := by
          unfold coreRodataWord at hge
          omega
        rw [hag1 (j / 2) (by omega) (.inl hltw)]
        exact hload₀ j hj
      have hdom1' : RangeDmemDom baseWord ks1.data.dmem := fun a ha => hdom₀ a ((hdom1 a).mp ha)
      have hstore1 : (∀ a : BitVec 32, a ∈ ks1.data.dmem → coreStackBase cid ≤ a.toNat) ∨
          (∀ a mw, LeakEvent.store a mw ∈ Ls → coreStackBase cid ≤ a.toNat) :=
        hstoreOk.elim (fun hd => .inl fun a ha => hd a ((hdom1 a).mp ha))
          (fun hl => .inr fun a mw hm => hl a mw (hLeq ▸ List.mem_append_right Δ hm))
      have hrel1 : BioImemKrakenRel cid c1 (sh1.imems.get cid) ks1 := fun sh' him' =>
        bioKrakenRelScratch_of_imem_eq hr1' (rangeDmemDom_local hdom1') him'.symm
      have hObs := memAccessOfLeakEvents_op_eq hr hpureD hma hintD hfd'
      have hcont := (ih ⟨ks1, k₀ ++ Δ⟩ hmid1 hdom1' hΔpure hstore1 hQct' rfl).2 c1
        (sh1.imems.get cid) hload1 hrel1
      have hM : M c1 (sh1.imems.get cid) :=
        hcont.conseq (fun _ _ h => h) fun cF imF ⟨ks', hq', hl', hr', hag', hd'⟩ =>
          ⟨ks', hq', hl', hr', fun w hw hdisj => (hag' w hw hdisj).trans (hag1 w hw hdisj),
           fun a => (hd' a).trans (hdom1 a)⟩
      exact ⟨rfl, hr.notTrapped, hObs.1,
        noQuantumAccess_of_stepped (hirr { quantum := false }),
        noGpioAccess_of_decoded hr.notTrapped hr.noPending hbd hngD,
        fun env => ⟨c1, sh1.imems.get cid, hsh1 ▸ hirr env, hagStack1, hM⟩⟩
    · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x (coreBytes cid) 0#32 ks₀ = [] := by
        unfold byteStepDelta fetchDecode
        simp [hin]
      have hmid : midP ⟨ks₀, k₀⟩ := by
        unfold byteStep1 stepB at hstep1
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hstep1
        exact hstep1
      exact ih ⟨ks₀, k₀⟩ hmid hdom₀ hpureL hstoreOk hQct rfl

/-- Generalized range lifter from `Eventually (byteStepCT ...)` over `coreBytes cid` into
`CoreObsIoExec cid (pureStepsOfLeak L)`, supporting `.rodata` + stack reads when
`coreRodataWord cid ≤ baseWord` and all stores target `[coreStackBase cid, 0x1000)`. -/
theorem coreObsIoExec_of_kraken_ct_range {cid : CoreId} {baseWord : Nat}
    {c₀ : BioCoreState} {im₀ : Imem} {ks₀ : MachineState 32} {L : LeakTrace 32}
    {Q : MachineState 32 → Prop}
    (hge : coreRodataWord cid ≤ baseWord) (hle : baseWord ≤ 1024)
    (hload₀ : coreImemLoaded cid im₀)
    (hrel₀ : BioImemKrakenRel cid c₀ im₀ ks₀)
    (hdom₀ : RangeDmemDom baseWord ks₀.data.dmem)
    (hpureL : LeakPureOnCore cid L)
    (hstoreL : ∀ a mw, LeakEvent.store a mw ∈ L → coreStackBase cid ≤ a.toNat)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (coreBytes cid) 0#32)
      (fun st => st.leak = L ∧ Q st.ms) ⟨ks₀, []⟩) :
    CoreObsIoExec cid (pureStepsOfLeak L)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' => ∃ ks', Q ks' ∧ coreImemLoaded cid im' ∧
        BioImemKrakenRel cid c' im' ks' ∧
        imemAgreeOutside im₀ im' baseWord 1024 ∧
        (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem)) :=
  (coreObsIoExec_of_kraken_ct_range_aux (k₀ := []) hge hle hdom₀ hpureL (.inr hstoreL)
    (fun _ h => h) hev).2 c₀ im₀ hload₀ hrel₀

/-- One-shot lifter from any `P256.Subr.All` `Eventually (byteStepCT ...)` proof over
`coreBytes cid` directly into `CoreObsIoExec cid (pureStepsOfLeak L)`! -/
theorem coreObsIoExec_of_kraken_ct {cid : CoreId}
    {c₀ : BioCoreState} {im₀ : Imem} {ks₀ : MachineState 32} {L : LeakTrace 32}
    {Q : MachineState 32 → Prop}
    (hload₀ : coreImemLoaded cid im₀)
    (hrel₀ : BioImemKrakenRel cid c₀ im₀ ks₀)
    (hdom₀ : StackDmemDom cid ks₀.data.dmem)
    (hpureL : LeakPureOnCore cid L)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (coreBytes cid) 0#32)
      (fun st => st.leak = L ∧ Q st.ms) ⟨ks₀, []⟩) :
    CoreObsIoExec cid (pureStepsOfLeak L)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' => ∃ ks', Q ks' ∧ coreImemLoaded cid im' ∧
        BioImemKrakenRel cid c' im' ks' ∧
        imemAgreeOutside im₀ im' (coreStackWord cid) 1024 ∧
        (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem)) := by
  have hge : coreRodataWord cid ≤ coreStackWord cid := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  have hle : coreStackWord cid ≤ 1024 := Nat.le_of_lt (coreStackWord_lt_1024 cid)
  have hbase : 4 * coreStackWord cid = coreStackBase cid := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  exact (coreObsIoExec_of_kraken_ct_range_aux (k₀ := []) hge hle
    (fun a ha => by rw [hbase]; exact hdom₀ a ha) hpureL
    (.inl fun a ha => (hdom₀ a ha).1) (fun _ h => h) hev).2 c₀ im₀ hload₀ hrel₀

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
