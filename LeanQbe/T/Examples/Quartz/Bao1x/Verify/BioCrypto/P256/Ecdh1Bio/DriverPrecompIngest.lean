/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.DriverKit

/-!
# 1-Core P-256 ECDH: `_start` Prologue (`0x0000..0x000a`) & FIFO0/1/2 Ingest (`0x000c..0x0028`)

Verifies:
1. `ecdh_prologue_exec` (`0x0000..0x000a`): initializes `sp = ecdhSp0 = 0x0d40#32`.
2. `ecdh_ingest_exec` (`0x000c..0x0028`): saves `savedT6` at `8(sp)` and drains 8 words each from
   `FIFO0` (`k`), `FIFO1` (`Px`), and `FIFO2` (`Py`) into `sp + 0x2a0`, `sp + 0x60` (`S2`), and
   `sp + 0x80` (`S3`), preserving `FIFO3` and all other stack/rodata memory.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Public Trace Builders -/

noncomputable def ecdhPrologueOps : List (Nat × Operation) :=
  [(2, .ADDI .x0 .x0 (.int64 0)), (4, .LUI .sp (.int64 1)),
   (4, .ADDI .sp .sp (.int64 (-0x2c0)))]

noncomputable def ecdhProloguePcsObs : List (BitVec 32) × List BioObsStep :=
  let l := aluBlockLeak 0#32 0 ecdhPrologueOps
  (fetchPcsOfLeak l, obsTraceOfLeak l)

noncomputable def ecdhIngestIterPcsObs (kPtr pPtr : BitVec 32) (taken : Bool) :
    List (BitVec 32) × List BioObsStep :=
  let l1 : LeakTrace 32 := [.fetch 0x16#32 2, .store kPtr .W32]
  let l2 : LeakTrace 32 := [.fetch 0x1a#32 2, .store pPtr .W32]
  let l3 : LeakTrace 32 :=
    [.fetch 0x1e#32 2, .store (pPtr + 0x20#32) .W32,
     .fetch 0x20#32 2, .fetch 0x22#32 2, .fetch 0x24#32 2, .fetch 0x26#32 2, .branch taken]
  ([0x14#32] ++ fetchPcsOfLeak l1 ++ [0x18#32] ++ fetchPcsOfLeak l2 ++
    [0x1c#32] ++ fetchPcsOfLeak l3,
   [mkStepObs 0x14#32] ++ obsTraceOfLeak l1 ++ [mkStepObs 0x18#32] ++ obsTraceOfLeak l2 ++
    [mkStepObs 0x1c#32] ++ obsTraceOfLeak l3)

noncomputable def ecdhIngestLoopPcsObs : BitVec 32 → BitVec 32 → Nat →
    List (BitVec 32) × List BioObsStep
  | _, _, 0 => ([], [])
  | kPtr, pPtr, n + 1 =>
    let (p1, o1) := ecdhIngestIterPcsObs kPtr pPtr (decide (n ≠ 0))
    let (p2, o2) := ecdhIngestLoopPcsObs (kPtr + 4#32) (pPtr + 4#32) n
    (p1 ++ p2, o1 ++ o2)

noncomputable def ecdhIngestPcsObs : List (BitVec 32) × List BioObsStep :=
  let preL : LeakTrace 32 :=
    [.fetch 0x0c#32 2, .store (ecdhSp0 + 8#32) .W32,
     .fetch 0x0e#32 2, .fetch 0x10#32 2, .fetch 0x12#32 2]
  let (lp, lo) := ecdhIngestLoopPcsObs (ecdhSp0 + 0x2a0#32) (ecdhSp0 + 0x60#32) 8
  (fetchPcsOfLeak preL ++ lp, obsTraceOfLeak preL ++ lo)

/-! ## 2. Prologue (`0x0000..0x000a`) -/

theorem ecdh_prologue_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0) :
    let (pcs, obs) := ecdhProloguePcsObs
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0x0a ∧ ks₁.data.dmem = ks₀.data.dmem ∧
      ks₁.data.regs.get .sp = ecdhSp0 ∧ sh₁.fifos = sh₀.fifos := by
  dsimp only [ecdhProloguePcsObs]
  refine (ecdhRun_aluBlock_at (off := 0) (byteLen := 10) ecdhPrologueOps
    hrel₀ hdom₀ him₀ hpc (by decide) (by decide)
      (by dsimp only [ecdhPrologueOps, aluBlockLeak, fetchPcsOfLeak]; decide +kernel)
    rfl (by decide) (by decide) (by decide +kernel)).conseq fun ks₁ sh₁ ⟨hp, hd, hr, hf⟩ => ?_
  refine ⟨hp, hd, ?_, hf⟩
  rw [hr]
  dsimp only [ecdhPrologueOps, evalAluOps, evalAluOp32, ecdhSp0]
  rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)]
  decide

/-! ## 3. BIO FIFO0/1/2 Ingest Loop (`0x000c..0x0028`) -/

private theorem sep_of_ac {P Q : Mem 32 → Prop} {m : Mem 32} (h : P = Q) (hp : P m) : Q m :=
  h ▸ hp

private theorem ecdhRun_pop_a3 {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {off : Nat} {fid : FifoId} {v : BitVec 32} {rest : List (BitVec 32)}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 off) (hoffLt : off + 4 < 3054) (hne264 : off ≠ 0x0264)
    (hvalid : fastValidEcdhPc (BitVec.ofNat 32 off) = true)
    (hchk : checkBioAddFifoAt (BitVec.ofNat 32 off) .a3 .x0 fid 2 = true)
    (hFifo : (sh₀.fifos.get fid).entries = v :: rest) :
    EcdhRun c₀ sh₀ ks₀ [BitVec.ofNat 32 off] [mkStepObs (BitVec.ofNat 32 off)] fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 (off + 2) ∧ ks₁.data.dmem = ks₀.data.dmem ∧
      ks₁.data.regs = ks₀.data.regs.set .a3 v ∧
      sh₁.fifos = sh₀.fifos.set fid { entries := rest, lastRead := v } := by
  have hoffMod : (BitVec.ofNat 32 off).toNat = off := by simp only [BitVec.toNat_ofNat]; omega
  have hpcC := EcdhRun.pc_eq_of_rel (pc := BitVec.ofNat 32 off) hrel₀ (by rw [hpc, hoffMod])
  have hRun := ecdhRun_addFifo_at (pc := BitVec.ofNat 32 off) (rd := .a3) (rs1 := .x0)
    (fid := fid) (sz := 2) hrel₀ hdom₀ him₀ hpcC hvalid
    (by rw [hoffMod]; exact hne264) hchk (Or.inl rfl)
    (by decide) (by decide) (by decide) hFifo (by rw [hoffMod]; exact hoffLt)
  refine hRun.conseq fun ks₁ sh₁ ⟨hks, hsh⟩ => ?_
  rw [hks, hsh]
  refine ⟨?_, rfl, ?_, rfl⟩
  · unfold pcAt; rw [BitVec.zero_add]
    apply congrArg Int64.ofBitVec; apply congrArg (BitVec.zeroExtend 64)
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [RegFile.get_x0, BitVec.zero_add]

private theorem ingest_sw_pure {off swOff : Nat} {rs1 : Reg} {ptr val old : BitVec 32}
    {d : MachineData 32} {R : Mem 32 → Prop}
    (_hoffEv : off % 2 =
      0) (hoffLt : off < 3054) (hswAl : isAligned .W32 (ptr + BitVec.ofNat 32 swOff) = true)
    (hdec : decodeAt ecdhImg off = some (2, ⟨.SW .a3 ⟨rs1, .int64 (Int64.ofNat swOff)⟩⟩))
    (hrs1 : d.regs.get rs1 = ptr) (ha3 : d.regs.get .a3 = val)
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec old).At (ptr + BitVec.ofNat 32 swOff)) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 (off + 2) ∧ st.ms.data.regs = d.regs ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec val).At (ptr + BitVec.ofNat 32 swOff)) ⋆ R)) ∧
        st.leak = [] ++ [.fetch (BitVec.ofNat 32 off) 2, .store (ptr + BitVec.ofNat 32 swOff) .W32])
      ⟨⟨d, pcAt 0#32 off⟩, []⟩ := by
  refine reloc_sw_off (sz := 2) (off := swOff) (rs2 := .a3) (rs1 := rs1) (old := old)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; exact hoffLt) hdec
    (by rw [hrs1]; exact hmem) (by rw [hrs1]; exact hswAl) fun dm1 hdm1 => ?_
  rw [hrs1, ha3] at hdm1
  exact .done _ ⟨⟨rfl, rfl, hdm1⟩, by rw [hrs1]; simp only [List.nil_append, BitVec.zero_add]⟩

private theorem ecdh_ingest_loop_exec :
    ∀ (n : Nat) {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
      {kPtr pPtr : BitVec 32} {oldK oldX oldY ks xs ys : List (BitVec 32)} {R : Mem 32 → Prop},
      1 ≤ n → n ≤ 8 →
      oldK.length = n → oldX.length = n → oldY.length = n →
      ks.length = n → xs.length = n → ys.length = n →
      BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀ →
      EcdhDmemDom ks₀.data.dmem → EcdhImemLoaded sh₀.imems →
      ks₀.pc = pcAt 0#32 0x14 →
      isAligned .W32 kPtr = true → isAligned .W32 pPtr = true →
      (0x0d30 ≤ kPtr.toNat ∧ kPtr.toNat + 4 * n ≤ 0x1000) →
      (0x0d30 ≤ pPtr.toNat ∧ pPtr.toNat + 0x20 + 4 * n ≤ 0x1000) →
      ks₀.data.regs.get .sp = ecdhSp0 →
      ks₀.data.regs.get .a0 = kPtr → ks₀.data.regs.get .a1 = pPtr →
      ks₀.data.regs.get .a2 = BitVec.ofNat 32 n →
      (ks₀.data.dmem =⋆ wordsAt kPtr oldK ⋆ wordsAt pPtr oldX ⋆
        wordsAt (pPtr + 0x20#32) oldY ⋆ R) →
      (sh₀.fifos.get 0).entries = ks → (sh₀.fifos.get 1).entries = xs →
      (sh₀.fifos.get 2).entries = ys →
      let (pcs, obs) := ecdhIngestLoopPcsObs kPtr pPtr n
      EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
        ks₁.pc = pcAt 0#32 0x28 ∧ ks₁.data.regs.get .sp = ecdhSp0 ∧
        (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
        (sh₁.fifos.get 2).entries = [] ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
        (ks₁.data.dmem =⋆ wordsAt kPtr ks ⋆ wordsAt pPtr xs ⋆
          wordsAt (pPtr + 0x20#32) ys ⋆ R) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ h1; omega
  | succ j ih =>
    intro c₀ sh₀ ks₀ kPtr pPtr oldK oldX oldY ks xs ys R _ hj8
      hOK hOX hOY hK hX hY hrel₀ hdom₀ him₀ hpc hkAl hpAl hkRng hpRng
      hsp ha0 ha1 ha2 hmem hf0 hf1 hf2
    rcases oldK with _ | ⟨ok, okr⟩; · cases hOK
    rcases oldX with _ | ⟨ox, oxr⟩; · cases hOX
    rcases oldY with _ | ⟨oy, oyr⟩; · cases hOY
    rcases ks with _ | ⟨kw, kwr⟩; · cases hK
    rcases xs with _ | ⟨xw, xwr⟩; · cases hX
    rcases ys with _ | ⟨yw, ywr⟩; · cases hY
    dsimp only [ecdhIngestLoopPcsObs, ecdhIngestIterPcsObs]
    simp only [List.append_assoc]
    -- 1. 0x14: mv a3, a6 (FIFO0 pop kw)
    have hPop0 := ecdhRun_pop_a3 (off := 0x14) (fid := 0)
      hrel₀ hdom₀ him₀ hpc (by decide) (by decide) (by decide) (by decide +kernel) hf0
    refine hPop0.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨hpc1, hdm1, hrf1, hff1⟩ => ?_
    -- 2. 0x16: sw a3, 0(a0)
    have hEvSw0 := ingest_sw_pure (off := 0x16) (swOff := 0) (rs1 := .a0) (ptr := kPtr)
      (val := kw) (old := ok)
      (R := wordsAt (kPtr + 4#32) okr ⋆ wordsAt pPtr (ox :: oxr) ⋆
        wordsAt (pPtr + 0x20#32) (oy :: oyr) ⋆ R)
      (by decide) (by decide) (by rw [BitVec.add_zero]; exact hkAl)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [hrf1, RegFile.get_set_of_ne _ (by decide), ha0])
      (by rw [hrf1, RegFile.get_set_same _ (by decide)])
      (by rw [hdm1, BitVec.add_zero]
          change ((Eq ((UInt32.ofBitVec ok).At kPtr) ⋆ wordsAt (kPtr + 4#32) okr) ⋆
            wordsAt pPtr (ox :: oxr) ⋆ wordsAt (pPtr + 0x20#32) (oy :: oyr) ⋆ R) _ at hmem
          exact sep_of_ac (by ac_rfl) hmem)
    have hOkSw0 : EcdhPureLeakOk [.fetch 0x16#32 2, .store (kPtr + 0#32) .W32] :=
      ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun a _ h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
            false_or, LeakEvent.store.injEq] at h; rcases h with ⟨rfl,
            _⟩; rw [BitVec.add_zero]; omega)
    have hSw0 := EcdhRun.of_pure
      (P := fun ms => ms.pc = pcAt 0#32 0x18 ∧ ms.data.regs = ks1.data.regs ∧
        (ms.data.dmem =⋆ Eq ((UInt32.ofBitVec kw).At (kPtr + 0#32)) ⋆
          (wordsAt (kPtr + 4#32) okr ⋆ wordsAt pPtr (ox :: oxr) ⋆
           wordsAt (pPtr + 0x20#32) (oy :: oyr) ⋆ R)))
      hrel1 hdom1 him1
        (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x16#32) hrel1 hpc1]; decide))
      (by rcases ks1 with ⟨d1, pc1⟩; dsimp only at hpc1; subst hpc1; exact hEvSw0)
      hOkSw0 (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
    rw [BitVec.add_zero] at hSw0
    refine hSw0.trans fun c2 sh2 ks2 hrel2 hdom2 him2 ⟨⟨hpc2, hrf2, hdm2⟩, hff2⟩ => ?_
    -- 3. 0x18: mv a3, a7 (FIFO1 pop xw)
    have hPop1 := ecdhRun_pop_a3 (off := 0x18) (fid := 1)
      hrel2 hdom2 him2 hpc2 (by decide) (by decide) (by decide) (by decide +kernel)
      (by rw [hff2, hff1, Vec4.get_set_of_ne _ (by decide), hf1])
    refine hPop1.trans fun c3 sh3 ks3 hrel3 hdom3 him3 ⟨hpc3, hdm3, hrf3, hff3⟩ => ?_
    -- 4. 0x1a: sw a3, 0(a1)
    have hEvSw1 := ingest_sw_pure (off := 0x1a) (swOff := 0) (rs1 := .a1) (ptr := pPtr)
      (val := xw) (old := ox)
      (R := Eq ((UInt32.ofBitVec kw).At kPtr) ⋆ wordsAt (kPtr + 4#32) okr ⋆
        wordsAt (pPtr + 4#32) oxr ⋆ wordsAt (pPtr + 0x20#32) (oy :: oyr) ⋆ R)
      (by decide) (by decide) (by rw [BitVec.add_zero]; exact hpAl)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [hrf3, RegFile.get_set_of_ne _ (by decide), hrf2, hrf1,
            RegFile.get_set_of_ne _ (by decide), ha1])
      (by rw [hrf3, RegFile.get_set_same _ (by decide)])
      (by rw [hdm3, BitVec.add_zero]
          change (Eq ((UInt32.ofBitVec kw).At kPtr) ⋆ (wordsAt (kPtr + 4#32) okr ⋆
            (Eq ((UInt32.ofBitVec ox).At pPtr) ⋆ wordsAt (pPtr + 4#32) oxr) ⋆
            wordsAt (pPtr + 0x20#32) (oy :: oyr) ⋆ R)) _ at hdm2
          exact sep_of_ac (by ac_rfl) hdm2)
    have hOkSw1 : EcdhPureLeakOk [.fetch 0x1a#32 2, .store (pPtr + 0#32) .W32] :=
      ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun a _ h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
            false_or, LeakEvent.store.injEq] at h; rcases h with ⟨rfl,
            _⟩; rw [BitVec.add_zero]; omega)
    have hSw1 := EcdhRun.of_pure
      (P := fun ms => ms.pc = pcAt 0#32 0x1c ∧ ms.data.regs = ks3.data.regs ∧
        (ms.data.dmem =⋆ Eq ((UInt32.ofBitVec xw).At (pPtr + 0#32)) ⋆
          (Eq ((UInt32.ofBitVec kw).At kPtr) ⋆ wordsAt (kPtr + 4#32) okr ⋆
           wordsAt (pPtr + 4#32) oxr ⋆ wordsAt (pPtr + 0x20#32) (oy :: oyr) ⋆ R)))
      hrel3 hdom3 him3
        (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x1a#32) hrel3 hpc3]; decide))
      (by rcases ks3 with ⟨d3, pc3⟩; dsimp only at hpc3; subst hpc3; exact hEvSw1)
      hOkSw1 (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
    rw [BitVec.add_zero] at hSw1
    refine hSw1.trans fun c4 sh4 ks4 hrel4 hdom4 him4 ⟨⟨hpc4, hrf4, hdm4⟩, hff4⟩ => ?_
    -- 5. 0x1c: mv a3, s2 (FIFO2 pop yw)
    have hPop2 := ecdhRun_pop_a3 (off := 0x1c) (fid := 2)
      hrel4 hdom4 him4 hpc4 (by decide) (by decide) (by decide) (by decide +kernel)
      (by rw [hff4, hff3, Vec4.get_set_of_ne _ (by decide), hff2, hff1,
            Vec4.get_set_of_ne _ (by decide), hf2])
    refine hPop2.trans fun c5 sh5 ks5 hrel5 hdom5 him5 ⟨hpc5, hdm5, hrf5, hff5⟩ => ?_
    -- 6. 0x1e..0x26: sw a3, 0x20(a1); addi a0,4; addi a1,4; addi a2,-1; bnez a2, 0x14
    let tlL : LeakTrace 32 :=
      [.fetch 0x1e#32 2, .store (pPtr + 0x20#32) .W32,
       .fetch 0x20#32 2, .fetch 0x22#32 2, .fetch 0x24#32 2, .fetch 0x26#32 2,
       .branch (decide (j ≠ 0))]
    let stepOps : List (Nat × Operation) :=
      [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
       (2, .ADDI .a2 .a2 (.int64 (-1)))]
    have hEvTl : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
        (fun st => (st.ms.pc = (if j ≠ 0 then pcAt 0#32 0x14 else pcAt 0#32 0x28) ∧
          st.ms.data.regs.get .sp = ecdhSp0 ∧
          st.ms.data.regs.get .a0 = kPtr + 4#32 ∧ st.ms.data.regs.get .a1 = pPtr + 4#32 ∧
          st.ms.data.regs.get .a2 = BitVec.ofNat 32 j ∧
          (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec yw).At (pPtr + 0x20#32)) ⋆
            (Eq ((UInt32.ofBitVec xw).At pPtr) ⋆ Eq ((UInt32.ofBitVec kw).At kPtr) ⋆
             wordsAt (kPtr + 4#32) okr ⋆ wordsAt (pPtr + 4#32) oxr ⋆
             wordsAt (pPtr + 0x20#32 + 4#32) oyr ⋆ R))) ∧
          st.leak = [] ++ tlL) ⟨ks5, []⟩ := by
      rcases ks5 with ⟨d5, pc5⟩; dsimp only at hpc5 hdm5 hrf5; subst hpc5
      have ha1_5 : d5.regs.get .a1 = pPtr := by
        rw [hrf5, RegFile.get_set_of_ne _ (by decide), hrf4, hrf3,
          RegFile.get_set_of_ne _ (by decide), hrf2, hrf1,
          RegFile.get_set_of_ne _ (by decide), ha1]
      have ha0_5 : d5.regs.get .a0 = kPtr := by
        rw [hrf5, RegFile.get_set_of_ne _ (by decide), hrf4, hrf3,
          RegFile.get_set_of_ne _ (by decide), hrf2, hrf1,
          RegFile.get_set_of_ne _ (by decide), ha0]
      have ha2_5 : d5.regs.get .a2 = BitVec.ofNat 32 (j + 1) := by
        rw [hrf5, RegFile.get_set_of_ne _ (by decide), hrf4, hrf3,
          RegFile.get_set_of_ne _ (by decide), hrf2, hrf1,
          RegFile.get_set_of_ne _ (by decide), ha2]
      have hsp_5 : d5.regs.get .sp = ecdhSp0 := by
        rw [hrf5, RegFile.get_set_of_ne _ (by decide), hrf4, hrf3,
          RegFile.get_set_of_ne _ (by decide), hrf2, hrf1,
          RegFile.get_set_of_ne _ (by decide), hsp]
      refine reloc_sw_off (sz := 2) (off := 0x20) (rs2 := .a3) (rs1 := .a1) (old := oy)
        (R := Eq ((UInt32.ofBitVec xw).At pPtr) ⋆ Eq ((UInt32.ofBitVec kw).At kPtr) ⋆
          wordsAt (kPtr + 4#32) okr ⋆ wordsAt (pPtr + 4#32) oxr ⋆
          wordsAt (pPtr + 0x20#32 + 4#32) oyr ⋆ R)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by rw [ha1_5, hdm5]
            change (Eq ((UInt32.ofBitVec xw).At pPtr) ⋆
              (Eq ((UInt32.ofBitVec kw).At kPtr) ⋆ wordsAt (kPtr + 4#32) okr ⋆
               wordsAt (pPtr + 4#32) oxr ⋆
               (Eq ((UInt32.ofBitVec oy).At (pPtr + 0x20#32)) ⋆
                wordsAt (pPtr + 0x20#32 + 4#32) oyr) ⋆ R)) _ at hdm4
            exact sep_of_ac (by ac_rfl) hdm4)
        (by rw [ha1_5]; exact isAligned32_add_const hpAl 0x20 (by decide)) fun dm6 hdm6 => ?_
      rw [ha1_5, hrf5, RegFile.get_set_same _ (by decide)] at hdm6
      refine ecdh_aluBlock_step (byteLen := 6) stepOps
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      have hpc26 : 0x1e + 2 + blockByteSize stepOps = 0x26 := rfl
      rw [hpc26]
      have ha2_6 : (evalAluOps d5.regs stepOps).get .a2 = BitVec.ofNat 32 j := by
        dsimp only [stepOps, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true, ha2_5]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hbne : ((evalAluOps d5.regs stepOps).get .a2 != (evalAluOps d5.regs stepOps).get .x0) =
          decide (j ≠ 0) := by
        rw [ha2_6, RegFile.get_x0]
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      refine reloc_bne_step (off := 0x26) (sz := 2) (rs1 := .a2) (rs2 := .x0) (delta := -18)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
      dsimp only; rw [hbne]
      refine .done _ ⟨⟨?_, ?_, ?_, ?_, ha2_6, hdm6⟩, ?_⟩
      · by_cases hj0 : j ≠ 0
        · rw [ite_eq_left hj0, show decide (j ≠ 0) = true from decide_eq_true hj0]
          simp only [↓reduceIte]; dsimp only [pcAt]; decide
        · rw [ite_eq_right hj0, show decide (j ≠ 0) = false from decide_eq_false hj0]
          simp only [Bool.false_eq_true, ↓reduceIte]
      · dsimp only [stepOps, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp_5]
      · dsimp only [stepOps, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true, ha0_5]; rfl
      · dsimp only [stepOps, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true, ha1_5]; rfl
      · rw [ha1_5]
        dsimp only [tlL, stepOps, aluBlockLeak, blockByteSize]
        simp only [List.cons_append, List.nil_append, BitVec.zero_add]
    have hOkTl : EcdhPureLeakOk tlL :=
      ecdhPureLeakOk_of_fetch_store (by dsimp only [tlL, fetchPcsOfLeak]; decide +kernel)
        (fun a _ h => by
          dsimp only [tlL] at h
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
            LeakEvent.store.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact stackOff_in_range (lim := 0x20 + 4 * (j + 1)) ⟨hpRng.1, by omega⟩ (k := 0x20)
            (by omega))
    have hTl := EcdhRun.of_pure
      (P := fun ms => ms.pc = (if j ≠ 0 then pcAt 0#32 0x14 else pcAt 0#32 0x28) ∧
        ms.data.regs.get .sp = ecdhSp0 ∧
        ms.data.regs.get .a0 = kPtr + 4#32 ∧ ms.data.regs.get .a1 = pPtr + 4#32 ∧
        ms.data.regs.get .a2 = BitVec.ofNat 32 j ∧
        (ms.data.dmem =⋆ Eq ((UInt32.ofBitVec yw).At (pPtr + 0x20#32)) ⋆
          (Eq ((UInt32.ofBitVec xw).At pPtr) ⋆ Eq ((UInt32.ofBitVec kw).At kPtr) ⋆
           wordsAt (kPtr + 4#32) okr ⋆ wordsAt (pPtr + 4#32) oxr ⋆
           wordsAt (pPtr + 0x20#32 + 4#32) oyr ⋆ R)))
      hrel5 hdom5 him5
        (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x1e#32) hrel5 hpc5]; decide))
      hEvTl hOkTl (fun ks h => isValidEcdhPc_of_fast (by
        rw [h.1]; by_cases hj0 : j ≠ 0
        · rw [ite_eq_left hj0]; decide
        · rw [ite_eq_right hj0]; decide))
    refine hTl.trans fun c6 sh6 ks6 hrel6 hdom6 him6
        ⟨⟨hpc6, hsp6, ha06, ha16, ha26, hdm6⟩, hff6⟩ => ?_
    have hf06 : (sh6.fifos.get 0).entries = kwr := by
      rw [hff6, hff5, Vec4.get_set_of_ne _ (by decide), hff4, hff3,
        Vec4.get_set_of_ne _ (by decide), hff2, hff1, Vec4.get_set_same]
    have hf16 : (sh6.fifos.get 1).entries = xwr := by
      rw [hff6, hff5, Vec4.get_set_of_ne _ (by decide), hff4, hff3, Vec4.get_set_same]
    have hf26 : (sh6.fifos.get 2).entries = ywr := by
      rw [hff6, hff5, Vec4.get_set_same]
    have hf36 : sh6.fifos.get 3 = sh₀.fifos.get 3 := by
      rw [hff6, hff5, Vec4.get_set_of_ne _ (by decide), hff4, hff3,
        Vec4.get_set_of_ne _ (by decide), hff2, hff1, Vec4.get_set_of_ne _ (by decide)]
    cases j with
    | zero =>
      dsimp only [ecdhIngestLoopPcsObs]
      simp only [show ¬((0 : Nat) ≠ 0) by decide, ↓reduceIte] at hpc6
      cases okr with | cons _ _ => cases hOK | nil =>
      cases oxr with | cons _ _ => cases hOX | nil =>
      cases oyr with | cons _ _ => cases hOY | nil =>
      cases kwr with | cons _ _ => cases hK | nil =>
      cases xwr with | cons _ _ => cases hX | nil =>
      cases ywr with | cons _ _ => cases hY | nil =>
      exact EcdhRun.refl hrel6 hdom6 him6
        ⟨hpc6, hsp6, hf06, hf16, hf26, hf36,
          by dsimp only [wordsAt] at hdm6 ⊢; exact sep_of_ac (by ac_rfl) hdm6⟩
    | succ m =>
      rw [ite_eq_left (Nat.succ_ne_zero m)] at hpc6
      have hRest := ih (R := Eq ((UInt32.ofBitVec kw).At kPtr) ⋆
          Eq ((UInt32.ofBitVec xw).At pPtr) ⋆ Eq ((UInt32.ofBitVec yw).At (pPtr + 0x20#32)) ⋆ R)
        (by omega) (by omega) (Nat.succ.inj hOK) (Nat.succ.inj hOX) (Nat.succ.inj hOY)
        (Nat.succ.inj hK) (Nat.succ.inj hX) (Nat.succ.inj hY)
        hrel6 hdom6 him6 hpc6
        (isAligned32_add_const hkAl 4 (by decide)) (isAligned32_add_const hpAl 4 (by decide))
        (by have h4 : (kPtr + 4#32).toNat = kPtr.toNat + 4 := by
              rw [BitVec.toNat_add, show (4#32 : BitVec 32).toNat = 4 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            omega)
        (by have h4 : (pPtr + 4#32).toNat = pPtr.toNat + 4 := by
              rw [BitVec.toNat_add, show (4#32 : BitVec 32).toNat = 4 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            omega)
        hsp6 ha06 ha16 ha26
        (by rw [show pPtr + 4#32 + 0x20#32 = pPtr + 0x20#32 + 4#32 by
              rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm 4#32 0x20#32]]
            ecancel)
        hf06 hf16 hf26
      refine hRest.conseq fun ks7 sh7 ⟨hp7, hsp7, hf07, hf17, hf27, hf37, hdm7⟩ =>
        ⟨hp7, hsp7, hf07, hf17, hf27, hf37.trans hf36, by
          rw [show pPtr + 4#32 + 0x20#32 = pPtr + 0x20#32 + 4#32 by
            rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm 4#32 0x20#32]] at hdm7
          dsimp only [wordsAt]; ecancel⟩

/-- Full `0x000c..0x0028` ingest spec: saves `savedT6` at `8(sp)`, drains 8 words each from
`FIFO0` (`k`), `FIFO1` (`Px`), and `FIFO2` (`Py`) into `sp + 0x2a0`, `S2`, and `S3`. -/
theorem ecdh_ingest_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {savedT6 oldT6 : BitVec 32} {oldK oldX oldY : Fe8} {ks xs ys : List (BitVec 32)}
    {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x0c)
    (hsp : ks₀.data.regs.get .sp = ecdhSp0) (ha0 : ks₀.data.regs.get .a0 = savedT6)
    (hK : ks.length = 8) (hX : xs.length = 8) (hY : ys.length = 8)
    (hmem : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec oldT6).At (ecdhSp0 + 8#32)) ⋆
      fe8At (ecdhSp0 + 0x2a0#32) oldK ⋆ fe8At (ecdhSp0 + 0x60#32) oldX ⋆
      fe8At (ecdhSp0 + 0x80#32) oldY ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = ks) (hf1 : (sh₀.fifos.get 1).entries = xs)
    (hf2 : (sh₀.fifos.get 2).entries = ys) :
    let (pcs, obs) := ecdhIngestPcsObs
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0x28 ∧ ks₁.data.regs.get .sp = ecdhSp0 ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      (sh₁.fifos.get 2).entries = [] ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ kFe xFe yFe : Fe8,
        kFe.toList = ks ∧ xFe.toList = xs ∧ yFe.toList = ys ∧
        (ks₁.data.dmem =⋆ Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
          fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ fe8At (ecdhSp0 + 0x60#32) xFe ⋆
          fe8At (ecdhSp0 + 0x80#32) yFe ⋆ R) := by
  dsimp only [ecdhIngestPcsObs]
  let preOps : List (Nat × Operation) :=
    [(2, .ADDI .a0 .sp (.int64 0x2a0)), (2, .ADDI .a1 .sp (.int64 0x60)),
     (2, .ADDI .a2 .x0 (.int64 8))]
  let preL : LeakTrace 32 :=
    [.fetch 0x0c#32 2, .store (ecdhSp0 + 8#32) .W32,
     .fetch 0x0e#32 2, .fetch 0x10#32 2, .fetch 0x12#32 2]
  have hEvPre : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x14 ∧ st.ms.data.regs.get .sp = ecdhSp0 ∧
        st.ms.data.regs.get .a0 = ecdhSp0 + 0x2a0#32 ∧
        st.ms.data.regs.get .a1 = ecdhSp0 + 0x60#32 ∧ st.ms.data.regs.get .a2 = 8#32 ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
          fe8At (ecdhSp0 + 0x2a0#32) oldK ⋆ fe8At (ecdhSp0 + 0x60#32) oldX ⋆
          fe8At (ecdhSp0 + 0x80#32) oldY ⋆ R)) ∧
        st.leak = [] ++ preL) ⟨ks₀, []⟩ := by
    rcases ks₀ with ⟨d0, pc0⟩; dsimp only at hpc hsp ha0 hmem; subst hpc
    refine reloc_sw_off (sz := 2) (off := 8) (rs2 := .a0) (rs1 := .sp) (old := oldT6)
      (R := fe8At (ecdhSp0 + 0x2a0#32) oldK ⋆ fe8At (ecdhSp0 + 0x60#32) oldX ⋆
        fe8At (ecdhSp0 + 0x80#32) oldY ⋆ R)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [hsp]; ecancel) (by rw [hsp]; exact ecdhSp0_off_aligned 8 (by decide))
      fun dm1 hdm1 => ?_
    rw [hsp, ha0] at hdm1
    refine ecdh_aluBlock_step (byteLen := 6) preOps
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    refine .done _ ⟨⟨by dsimp only [pcAt, preOps, blockByteSize], ?_, ?_, ?_, ?_,
      sep_of_ac (by ac_rfl) hdm1⟩, ?_⟩
    · dsimp only [preOps, evalAluOps, evalAluOp32]
      simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp]
    · dsimp only [preOps, evalAluOps, evalAluOp32]
      simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, hsp]; rfl
    · dsimp only [preOps, evalAluOps, evalAluOp32]
      simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, hsp]; rfl
    · dsimp only [preOps, evalAluOps, evalAluOp32]
      rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide
    · rw [hsp]; dsimp only [preL, preOps, aluBlockLeak, blockByteSize]
      simp only [List.cons_append, List.nil_append, BitVec.zero_add]
  have hOkPre : EcdhPureLeakOk preL :=
    ecdhPureLeakOk_of_fetch_store (by dsimp only [preL, fetchPcsOfLeak]; decide +kernel)
      (fun a _ h => by
        dsimp only [preL] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          LeakEvent.store.injEq] at h
        rcases h with ⟨rfl, _⟩; decide)
  have hRunPre := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 0x14 ∧ ms.data.regs.get .sp = ecdhSp0 ∧
      ms.data.regs.get .a0 = ecdhSp0 + 0x2a0#32 ∧
      ms.data.regs.get .a1 = ecdhSp0 + 0x60#32 ∧ ms.data.regs.get .a2 = 8#32 ∧
      (ms.data.dmem =⋆ Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
        fe8At (ecdhSp0 + 0x2a0#32) oldK ⋆ fe8At (ecdhSp0 + 0x60#32) oldX ⋆
        fe8At (ecdhSp0 + 0x80#32) oldY ⋆ R))
    hrel₀ hdom₀ him₀
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x0c#32) hrel₀ hpc]; decide))
    hEvPre hOkPre (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  refine hRunPre.trans fun c1 sh1 ks1 hrel1 hdom1 him1
      ⟨⟨hpc1, hsp1, ha01, ha11, ha21, hdm1⟩, hff1⟩ => ?_
  have h80 : ecdhSp0 + 0x60#32 + 0x20#32 = ecdhSp0 + 0x80#32 := by decide
  have hLp := ecdh_ingest_loop_exec 8
    (R := Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆ R)
    (by decide) (by decide) rfl rfl rfl hK hX hY hrel1 hdom1 him1 hpc1
    (by decide) (by decide) (by decide) (by decide) hsp1 ha01 ha11 ha21
    (by rw [h80, ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt]; ecancel)
    (by rw [hff1, hf0]) (by rw [hff1, hf1]) (by rw [hff1, hf2])
  obtain ⟨kFe, hkFe⟩ := fe8_ofList_toList ks hK
  obtain ⟨xFe, hxFe⟩ := fe8_ofList_toList xs hX
  obtain ⟨yFe, hyFe⟩ := fe8_ofList_toList ys hY
  refine hLp.conseq fun ks2 sh2 ⟨hp2, hsp2, hf02, hf12, hf22, hf32, hdm2⟩ =>
    ⟨hp2, hsp2, hf02, hf12, hf22, by rw [hf32, hff1], kFe, xFe, yFe, hkFe, hxFe, hyFe, by
      rw [h80, ← hkFe, ← hxFe, ← hyFe, ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt,
        ← fe8At_eq_wordsAt] at hdm2
      ecancel⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
