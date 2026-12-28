/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakHeadExec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.AuxLeakOk
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.SpongeAbsorbMath
import Kraken.OmniSemantics

/-!
# Pre-Absorb Execution: Clock Start, `readOutbuf`, Reset State,
  and Cached PRF (`KeccakPreAbsorbExec`)

Proves reusable `kcTextImg`-lifted CT helpers (`kc_evalAlu_head`, `kc_evalAuto_head`,
`kc_bne_head`, `kc_loadBiMasks_ct`, `kc_toBiXorTp_ct`, `kc_keccakF1600_ct`), complemented-BI
buffer update lemmas (`hasBiBuf_xorLane`, `hasBiBuf_xorHighPad`), and the `KeccakStreamExec`
transitions for `readOutbuf`, `postClk`, and `.Lprf_abs` (`keccak_prfCached_exec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Reusable BI Buffer, `HasBiMasks`, `BioRegs`, and `kcTextImg` Lifted CT Helpers -/

theorem hasBiMasks_set {rf : RegFile 32} {r : Reg} {v : BitVec 32} (hm : HasBiMasks rf)
    (h2 : r ≠ .a2) (h3 : r ≠ .a3) (h4 : r ≠ .a4) (hs : r ≠ .s0) :
    HasBiMasks (rf.set r v) :=
  ⟨(RegFile.get_set_of_ne rf h2 v).trans hm.1,
   (RegFile.get_set_of_ne rf h3 v).trans hm.2.1,
   (RegFile.get_set_of_ne rf h4 v).trans hm.2.2.1,
   (RegFile.get_set_of_ne rf hs v).trans hm.2.2.2⟩

theorem hasBiBuf_xorLane {stk : List (BitVec 32)} {st : KeccakState}
    (hbuf : HasBiBuf stk 8 (encodeCompState st)) (hstLen : st.length = 25)
    (lane : Fin 25) (lo hi : BitVec 32) :
    HasBiBuf
      ((stk.set (8 + lane.val)
          (stk[8 + lane.val]'(by rw [hbuf.stkLen]; omega) ^^^ toBiEven (u64OfWords lo hi))).set
        (33 + lane.val)
          (stk[33 + lane.val]'(by rw [hbuf.stkLen]; omega) ^^^ toBiOdd (u64OfWords lo hi)))
      8 (encodeCompState (xorLane st lane.val lo hi)) := by
  have hlen : stk.length = 244 := hbuf.stkLen
  have hlane : lane.val < 25 := lane.isLt
  have hxor := xorLane_encodeCompState st hstLen lane lo hi
  rw [xorLane, ← hxor]
  refine ⟨by simp [hlen], by decide, fun i => ?_, fun i => ?_⟩
  · have hiLt := i.isLt
    rw [List.getElem_set_ne (by omega)]
    by_cases he : i = lane
    · subst he
      rw [List.getElem_set_self]
      simpa using congrArg (· ^^^ toBiEven (u64OfWords lo hi)) (hbuf.evenOk i)
    · have hne : 8 + lane.val ≠ 8 + i.val := fun h => he (Fin.ext (by omega))
      rw [List.getElem_set_ne hne]
      simpa [he] using hbuf.evenOk i
  · have hiLt := i.isLt
    by_cases he : i = lane
    · subst he
      rw [List.getElem_set_self]
      simpa using congrArg (· ^^^ toBiOdd (u64OfWords lo hi)) (hbuf.oddOk i)
    · have hne1 : 33 + lane.val ≠ 8 + 25 + i.val := fun h => he (Fin.ext (by omega))
      have hne2 : 8 + lane.val ≠ 8 + 25 + i.val := by omega
      rw [List.getElem_set_ne hne1, List.getElem_set_ne hne2]
      simpa [he] using hbuf.oddOk i

theorem hasBiBuf_xorHighPad {stk : List (BitVec 32)} {st : KeccakState}
    (hbuf : HasBiBuf stk 8 (encodeCompState st)) (hstLen : st.length = 25)
    {rateLanes : Nat} (hrPos : 1 ≤ rateLanes) (hrLe : rateLanes ≤ 25) :
    HasBiBuf
      (stk.set (33 + (rateLanes - 1))
        (stk[33 + (rateLanes - 1)]'(by rw [hbuf.stkLen]; omega) ^^^ 0x80000000#32))
      8 (encodeCompState (xorHighPad st rateLanes)) := by
  have hlen : stk.length = 244 := hbuf.stkLen
  let idx : Fin 25 := ⟨rateLanes - 1, by omega⟩
  have hxor := xorHighPad_encodeCompState st hstLen idx
  rw [xorHighPad, ← hxor]
  refine ⟨by simp [hlen], by decide, fun i => ?_, fun i => ?_⟩
  · have hiLt := i.isLt
    rw [List.getElem_set_ne (by omega)]
    exact hbuf.evenOk i
  · have hiLt := i.isLt
    by_cases he : i = idx
    · subst he
      rw [List.getElem_set_self]
      simpa [idx] using congrArg (· ^^^ 0x80000000#32) (hbuf.oddOk idx)
    · have hne : 33 + (rateLanes - 1) ≠ 8 + 25 + i.val :=
        fun h => he (Fin.ext (by dsimp only [idx]; omega))
      rw [List.getElem_set_ne hne]
      simpa [he] using hbuf.oddOk i

theorem kcTextWords_getD_head {isC1 : Bool} {k : Nat}
    (hk : k < if isC1 then 95 else 130) :
    (kcTextWords isC1).getD k 0#32 =
      (if isC1 then c1HeadWords else c0HeadWords).getD k 0#32 := by
  cases isC1
  · unfold kcTextWords c0TextWords
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [c0HeadWords_len]; exact hk)]
  · unfold kcTextWords c1TextWords
    simp only [↓reduceIte, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [c1HeadWords_len]; exact hk)]

theorem bioDecode_at_kcHead {isC1 : Bool} {sh : BioSharedState} {pc : BitVec 32}
    {d? : Option DecodedBioInstr} (him : KeccakImemLoaded isC1 sh.imems)
    (hlt : pc.toNat < if isC1 then 380 else 520) (hev : pc.toNat % 2 = 0)
    (h16 : pc.toNat % 4 = 2 →
      (((if isC1 then c1HeadWords else c0HeadWords).getD (pc.toNat / 4) 0#32).extractLsb' 16
        16).extractLsb' 0 2 ≠ 3#2)
    (hdec :
      let w := (if isC1 then c1HeadWords else c0HeadWords).getD (pc.toNat / 4) 0#32
      let lo := if pc.toNat % 4 == 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16
      let full := if pc.toNat % 4 == 0 then w else 0#16 ++ lo
      bioDecode lo full = d?) :
    bioDecode (bioFetchHalf (kcCid isC1) sh (pc &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) sh (pc &&& ~~~1#32)) = d? := by
  have hk : pc.toNat / 4 < if isC1 then 95 else 130 := by
    cases isC1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢ <;> omega
  have hltT : pc.toNat < kcTextBytes isC1 := by
    cases isC1 <;> simp only [kcTextBytes, Bool.false_eq_true, ↓reduceIte] at hlt ⊢ <;> omega
  refine bioDecode_at_kcPc him hltT hev ?_ ?_
  · rw [kcTextWords_getD_head hk]; exact h16
  · dsimp only; rw [kcTextWords_getD_head hk]; exact hdec

theorem kcHeadImg_fit (isC1 : Bool) : (0#32 : BitVec 32).toNat + (kcHeadImg isC1).size ≤ 0x1000 :=
  by
  cases isC1 <;> simp [kcHeadImg, c0HeadImg_size, c1HeadImg_size]

theorem kc_evalAlu_head {isC1 : Bool} {n off off' : Nat} {rf rf' : RegFile 32} {dm : Mem 32}
    {tr Δ : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hEval : evalAluBlock (kcHeadImg isC1) 0#32 n off rf = some (off', rf', Δ))
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨{ regs := rf', dmem := dm, csrs := {} }, pcOf32 (0#32 + BitVec.ofNat 32 off')⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := {} }, pcOf32 (0#32 + BitVec.ofNat 32 off)⟩, tr⟩ := by
  have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcHeadImg isC1) 0#32)
      (· = ⟨⟨{ regs := rf', dmem := dm, csrs := {} }, pcOf32 (0#32 + BitVec.ofNat 32 off')⟩,
        tr ++ Δ⟩)
      ⟨⟨{ regs := rf, dmem := dm, csrs := {} }, pcOf32 (0#32 + BitVec.ofNat 32 off)⟩, tr⟩ :=
    evalAluBlock_sound (by decide) (kcHeadImg_fit isC1) hEval (.done _ rfl)
  exact eventually_bind (eventually_byteStepCT_subimage (kc_subImage_head isC1) h1)
    fun _ he => he ▸ hcont

theorem kc_evalAuto_head {isC1 : Bool} {hint : Nat → Operation → FlatHint}
    {n idx0 off off' : Nat} {rf rf' : RegFile 32} {stk stk' : List (BitVec 32)} {dm : Mem 32}
    {R : Mem 32 → Prop} {tr Δ : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hlen : stk.length = 244)
    (hdm : dm =⋆ Eq (words32Mem kStkBase stk) ⋆
      Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R)
    (hEval : evalAutoBlock (kcHeadImg isC1) 0#32 kStkBase (kcRoBase isC1) hint n idx0 off
      rf stk sharedRodataWords = some (off', rf', stk', Δ))
    (hcont : ∀ dm',
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := {} }, pcOf32 (0#32 + BitVec.ofNat 32 off')⟩,
         tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := {} }, pcOf32 (0#32 + BitVec.ofNat 32 off)⟩, tr⟩ := by
  have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcHeadImg isC1) 0#32)
      (fun st => ∃ dm',
        st = ⟨⟨{ regs := rf', dmem := dm', csrs := {} }, pcOf32 (0#32 + BitVec.ofNat 32 off')⟩,
          tr ++ Δ⟩ ∧
        (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
          Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R))
      ⟨⟨{ regs := rf, dmem := dm, csrs := {} }, pcOf32 (0#32 + BitVec.ofNat 32 off)⟩, tr⟩ :=
    evalAutoBlock_sound (by decide) (kcHeadImg_fit isC1) (by decide) (by rw [hlen]; decide)
      (by cases isC1 <;> decide) (by cases isC1 <;> rw [sharedRodataWords_len] <;> decide)
      hdm hEval fun dm' hdm' => .done _ ⟨dm', rfl, hdm'⟩
  exact eventually_bind (eventually_byteStepCT_subimage (kc_subImage_head isC1) h1)
    fun _ ⟨dm', he, hdm'⟩ => he ▸ hcont dm' hdm'

theorem kc_bne_head {isC1 : Bool} {off sz : Nat} {rs1 rs2 : Reg} {imm : Int64}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hoff : off < (kcHeadImg isC1).size)
    (hdec : fetchAtOff (kcHeadImg isC1) off = some (sz, ⟨.BNE rs1 rs2 (.int64 imm)⟩))
    (htgtEven : (d.regs.get rs1 != d.regs.get rs2) = true →
      (0#32 + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hcont :
      let taken := d.regs.get rs1 != d.regs.get rs2
      let nextPc := if taken then 0#32 + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32
        else 0#32 + BitVec.ofNat 32 off + BitVec.ofNat 32 sz
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
        ⟨⟨d, pcOf32 nextPc⟩, tr ++ [.fetch (0#32 + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨d, pcOf32 (0#32 + BitVec.ofNat 32 off)⟩, tr⟩ := by
  have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcHeadImg isC1) 0#32)
      (· = ⟨⟨d, pcOf32 (if d.regs.get rs1 != d.regs.get rs2
          then 0#32 + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32
          else 0#32 + BitVec.ofNat 32 off + BitVec.ofNat 32 sz)⟩,
        tr ++ [.fetch (0#32 + BitVec.ofNat 32 off) sz,
          .branch (d.regs.get rs1 != d.regs.get rs2)]⟩)
      ⟨⟨d, pcOf32 (0#32 + BitVec.ofNat 32 off)⟩, tr⟩ :=
    stepReloc_bne (by decide) (kcHeadImg_fit isC1) hoff hdec htgtEven (.done _ rfl)
  exact eventually_bind (eventually_byteStepCT_subimage (kc_subImage_head isC1) h1)
    fun _ he => he ▸ hcont

theorem kc_loadBiMasks_ct {isC1 : Bool} {rf : RegFile 32} {stk : List (BitVec 32)} {dm : Mem 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hlen : stk.length = 244) (hretEven : (rf.get .ra &&& ~~~1#32).toNat % 2 = 0)
    (hdm : dm =⋆ Eq (words32Mem kStkBase stk) ⋆
      Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R)
    (hcont : ∀ dm' rf' Δ,
      (dm' =⋆ Eq (words32Mem kStkBase stk) ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
      HasBiMasks rf' →
      (∀ r : Reg, r ≠ .a5 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .s0 → rf'.get r = rf.get r) →
      KeccakLeakSafe isC1 Δ →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := {} }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := {} }, pcOf32 (kcCoreBase isC1 + 0x000#32)⟩, tr⟩ := by
  have hroEq : kcCoreBase isC1 + 0x6e8#32 = kcRoBase isC1 := by cases isC1 <;> decide
  have hcoreEq : kcAuxBase isC1 + 0x1e8#32 = kcCoreBase isC1 := by cases isC1 <;> decide
  have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg (kcCoreBase isC1))
      (fun st => ∃ dm' rf' Δ,
        st = ⟨⟨{ regs := rf', dmem := dm', csrs := {} }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩,
          tr ++ Δ⟩ ∧
        (dm' =⋆ Eq (words32Mem kStkBase stk) ⋆
          Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) ∧
        HasBiMasks rf' ∧
        (∀ r : Reg, r ≠ .a5 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .s0 → rf'.get r = rf.get r) ∧
        KeccakLeakSafe isC1 Δ)
      ⟨⟨{ regs := rf, dmem := dm, csrs := {} }, pcOf32 (kcCoreBase isC1 + 0x000#32)⟩, tr⟩ :=
    loadBiMasks_ct (by cases isC1 <;> decide) (by cases isC1 <;> decide) hlen hretEven
      (hroEq.symm ▸ hdm) fun dm' rf' Δ hdm' ⟨hm', hpr', hΔ⟩ =>
      .done _ ⟨dm', rf', Δ, rfl, hroEq ▸ hdm', hm', hpr', by
        rw [hΔ, ← hcoreEq]
        exact keccakLeakSafe_of_auxCore
          (auxCoreLeakOk_loadBiMasks (kcAuxBase isC1) (rf.get .ra &&& ~~~1#32))⟩
  exact eventually_bind (eventually_byteStepCT_subimage (kc_subImage_core isC1) h1)
    fun _ ⟨dm', rf', Δ, he, hdm', hm', hpr', hsf⟩ => he ▸ hcont dm' rf' Δ hdm' hm' hpr' hsf

theorem kc_toBiXorTp_ct {isC1 : Bool} {rf : RegFile 32} {stk : List (BitVec 32)} {lane : Fin 25}
    {dm : Mem 32} {R : Mem 32 → Prop} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hmasks : HasBiMasks rf) (hlen : stk.length = 244)
    (htp : rf.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane.val)))
    (hretEven : (rf.get .ra &&& ~~~1#32).toNat % 2 = 0)
    (hdm : dm =⋆ Eq (words32Mem kStkBase stk) ⋆
      Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R)
    (hcont : ∀ dm' rf' Δ,
      let w := u64OfWords (rf.get .a0) (rf.get .a1)
      let stk' := (stk.set (8 + lane.val)
        (stk[8 + lane.val]'(by omega) ^^^ toBiEven w)).set
        (33 + lane.val) (stk[33 + lane.val]'(by omega) ^^^ toBiOdd w)
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
      HasBiMasks rf' →
      (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a5 → r ≠ .t0 → r ≠ .x26 → rf'.get r = rf.get r) →
      KeccakLeakSafe isC1 Δ →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := {} }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := {} }, pcOf32 (kcCoreBase isC1 + 0x0c4#32)⟩, tr⟩ := by
  have hcoreEq : kcAuxBase isC1 + 0x1e8#32 = kcCoreBase isC1 := by cases isC1 <;> decide
  let w := u64OfWords (rf.get .a0) (rf.get .a1)
  let stk' := (stk.set (8 + lane.val)
    (stk[8 + lane.val]'(by have := lane.isLt; omega) ^^^ toBiEven w)).set
    (33 + lane.val) (stk[33 + lane.val]'(by have := lane.isLt; omega) ^^^ toBiOdd w)
  have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg (kcCoreBase isC1))
      (fun st => ∃ dm' rf' Δ,
        st = ⟨⟨{ regs := rf', dmem := dm', csrs := {} }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩,
          tr ++ Δ⟩ ∧
        (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
          Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) ∧
        HasBiMasks rf' ∧
        (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a5 → r ≠ .t0 → r ≠ .x26 → rf'.get r = rf.get r) ∧
        KeccakLeakSafe isC1 Δ)
      ⟨⟨{ regs := rf, dmem := dm, csrs := {} }, pcOf32 (kcCoreBase isC1 + 0x0c4#32)⟩, tr⟩ :=
    toBiXorTp_ct (roBase := kcRoBase isC1) (by cases isC1 <;> decide) (by cases isC1 <;> decide)
      (by cases isC1 <;> decide) (by cases isC1 <;> rw [sharedRodataWords_len] <;> decide)
      hmasks hlen htp hretEven hdm fun dm' rf' Δ hdm' ⟨hm', hpr', hΔ⟩ =>
      .done _ ⟨dm', rf', Δ, rfl, hdm', hm', hpr', by
        rw [hΔ, ← hcoreEq]
        exact keccakLeakSafe_of_auxCore
          (auxCoreLeakOk_toBiXorTp (kcAuxBase isC1) (rf.get .ra &&& ~~~1#32) lane)⟩
  exact eventually_bind (eventually_byteStepCT_subimage (kc_subImage_core isC1) h1)
    fun _ ⟨dm', rf', Δ, he, hdm', hm', hpr', hsf⟩ => he ▸ hcont dm' rf' Δ hdm' hm' hpr' hsf

theorem kc_keccakF1600_ct {isC1 : Bool} {st : KeccakState} {rf : RegFile 32}
    {stk : List (BitVec 32)} {dm : Mem 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (hsp : rf.get .sp = kStkBase) (hretEven : (rf.get .ra &&& ~~~1#32).toNat % 2 = 0)
    (hbuf : HasBiBuf stk 8 (encodeCompState st))
    (hdm : dm =⋆ Eq (words32Mem kStkBase stk) ⋆
      Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R)
    (hcont : ∀ rf' stk' dm' Δ,
      (hbuf' : HasBiBuf stk' 8 (encodeCompState (keccakF1600 st))) →
      rf'.get .ra = rf.get .ra → rf'.get .sp = kStkBase →
      rf'.get .s0 = rf.get .s0 → rf'.get .s1 = rf.get .s1 →
      (∀ i (hi : i < 244), (i < 8 ∨ 115 ≤ i) →
        stk'[i]'(by rw [hbuf'.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) →
      KeccakLeakSafe isC1 Δ →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := {} }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := {} }, pcOf32 (kcCoreBase isC1 + 0x0f4#32)⟩, tr⟩ := by
  have hroEq : kcCoreBase isC1 + 0x6e8#32 = kcRoBase isC1 := by cases isC1 <;> decide
  have hcoreEq : kcAuxBase isC1 + 0x1e8#32 = kcCoreBase isC1 := by cases isC1 <;> decide
  have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg (kcCoreBase isC1))
      (fun stF => ∃ rf' stk' dm' Δ,
        stF = ⟨⟨{ regs := rf', dmem := dm', csrs := {} }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩,
          tr ++ Δ⟩ ∧
        ∃ hbuf' : HasBiBuf stk' 8 (encodeCompState (keccakF1600 st)),
          rf'.get .ra = rf.get .ra ∧ rf'.get .sp = kStkBase ∧
          rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
          (∀ i (hi : i < 244), (i < 8 ∨ 115 ≤ i) →
            stk'[i]'(by rw [hbuf'.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) ∧
          KeccakLeakSafe isC1 Δ ∧
          (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
            Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R))
      ⟨⟨{ regs := rf, dmem := dm, csrs := {} }, pcOf32 (kcCoreBase isC1 + 0x0f4#32)⟩, tr⟩ :=
    keccakF1600_ct (by cases isC1 <;> decide) (by cases isC1 <;> decide)
      (by rw [hroEq, sharedRodataWords_len]; cases isC1 <;> decide)
      hsp hretEven hbuf (hroEq.symm ▸ hdm)
      fun rf' stk' dm' hbuf' hra' hsp' hs0' hs1' hpres' hdm' =>
        .done _ ⟨rf', stk', dm',
          kF1600LeakTrace (kcCoreBase isC1) (kcCoreBase isC1 + 0x6e8#32) ++
            [.jalr (rf.get .ra &&& ~~~1#32)],
          by simp [List.append_assoc], hbuf', hra', hsp', hs0', hs1', hpres',
          keccakLeakSafe_append
            (by
              rw [← hcoreEq]
              exact keccakLeakSafe_of_auxCore
                (auxCoreLeakOk_kF1600 (kcAuxBase isC1) (kcAuxBase isC1 + 0x1e8#32 + 0x6e8#32)))
            (keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)),
          hroEq ▸ hdm'⟩
  exact eventually_bind (eventually_byteStepCT_subimage (kc_subImage_core isC1) h1)
    fun _ ⟨rf', stk', dm', Δ, he, hbuf', hra', hsp', hs0', hs1', hpres', hsf, hdm'⟩ =>
      he ▸ hcont rf' stk' dm' Δ hbuf' hra' hsp' hs0' hs1' hpres' hsf hdm'

/-! ## 2. Core 0 `readOutbuf` (`0x01f4` → `0x005c`, 8 FIFO0 Words into `stk[115..122]`) -/

private theorem keccak_readOutbuf_loop {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {k : Nat} {ms : List (BitVec 32)}
    (hlen : stk.length = 244) (hkm : k + ms.length = 8) (hpos : 1 ≤ ms.length)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = 0x01f8#32) (hsp : core₀.regs.get .sp = kStkBase)
    (hra : core₀.regs.get .ra = 0x005c#32)
    (ha0 : core₀.regs.get .a0 = kStkBase + BitVec.ofNat 32 (4 * (115 + k)))
    (ha1 : core₀.regs.get .a1 = kStkBase + 492#32)
    (him₀ : KeccakImemLoaded false sh₀.imems)
    (hempty : (sh₀.fifos.get (kcFifo false)).entries = [])
    (hstk : readBioWords (kcCid false) sh₀ kStkBase 244 = stk) :
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec false core₀ sh₀ core₁ sh₁ ms [] ops pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = 0x005c#32 ∧
      core₁.regs.get .sp = kStkBase ∧ core₁.regs.get .s1 = core₀.regs.get .s1 ∧
      (sh₁.fifos.get (kcFifo false)).entries = [] ∧
      KeccakImemLoaded false sh₁.imems ∧
      readBioWords (kcCid false) sh₁ kStkBase 244 = writeStkWords stk (115 + k) ms ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  induction ms generalizing k core₀ sh₀ stk with
  | nil => simp at hpos
  | cons w tl ih =>
    have hkLt : k < 8 := by simp at hkm; omega
    have hdec : ∃ d,
        bioDecode (bioFetchHalf (kcCid false) sh₀ (0x01f8#32 &&& ~~~1#32))
          (bioFetchWord32 (kcCid false) sh₀ (0x01f8#32 &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.size = 4 ∧ d.instr.op = .ADDI .a5 .x16 (.int64 0) :=
      ⟨_, bioDecode_at_kcHead (isC1 := false) him₀ (by decide) (by decide) (by decide) rfl,
        by decide, by decide, by decide⟩
    obtain ⟨d, hd, hwf, hsz, hop⟩ := hdec
    have ⟨hPop, hntP, hnpP, hpcP, hempP, himP, hstkP, hevP, hfevP⟩ :=
      keccakStream_hostPush_pop w hnt hnp hpc him₀ hempty hd hwf (Or.inr hop)
        (by decide) (by decide)
    let coreP : BioCoreState := { core₀ with
      pc := ((0x01f8#32 &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
      regs := core₀.regs.set .a5 w }
    let shP : BioSharedState :=
      { sh₀ with fifos :=
        sh₀.fifos.set (kcFifo false) (((sh₀.fifos.get (kcFifo false)).push w).pop.2) }
    have hpcP' : coreP.pc = 0x01fc#32 := hpcP.trans (by rw [hsz]; decide)
    have hstkP' : readBioWords (kcCid false) shP kStkBase 244 = stk := (hstkP 244).trans hstk
    let stk1 := stk.set (115 + k) w
    let rfP := coreP.toScratchRegFile
    have hspP : rfP.get .sp = kStkBase := by
      rw [coreP.toScratchRegFile_get_lt16 (by decide)]
      simpa [coreP, BioRegs.get, BioRegs.set] using hsp
    have hraP : rfP.get .ra = 0x005c#32 := by
      rw [coreP.toScratchRegFile_get_lt16 (by decide)]
      simpa [coreP, BioRegs.get, BioRegs.set] using hra
    have ha0P : rfP.get .a0 = kStkBase + BitVec.ofNat 32 (4 * (115 + k)) := by
      rw [coreP.toScratchRegFile_get_lt16 (by decide)]
      simpa [coreP, BioRegs.get, BioRegs.set] using ha0
    have ha1P : rfP.get .a1 = kStkBase + 492#32 := by
      rw [coreP.toScratchRegFile_get_lt16 (by decide)]
      simpa [coreP, BioRegs.get, BioRegs.set] using ha1
    have ha5P : rfP.get .a5 = w := by
      rw [coreP.toScratchRegFile_get_lt16 (by decide)]
      simp [coreP, BioRegs.get, BioRegs.set]
    have hs1P : rfP.get .s1 = core₀.regs.get .s1 := by
      rw [coreP.toScratchRegFile_get_lt16 (by decide)]
      simp [coreP, BioRegs.get, BioRegs.set]
    have hf160 : fetchAtOff c0HeadImg 0x1fc = some (2, ⟨.SW .a5 ⟨.a0, .int64 0⟩⟩) :=
      fetchAtOff_c0Head 160 (by decide)
    have hf161 : fetchAtOff c0HeadImg 0x1fe = some (2, ⟨.ADDI .a0 .a0 (.int64 4)⟩) :=
      fetchAtOff_c0Head 161 (by decide)
    have hf162 : fetchAtOff c0HeadImg 0x200 = some (4, ⟨.BNE .a0 .a1 (.int64 (-8))⟩) :=
      fetchAtOff_c0Head 162 (by decide)
    let rf1 := rfP.set .a0 (kStkBase + BitVec.ofNat 32 (4 * (115 + (k + 1))))
    let trBody : LeakTrace 32 :=
      [.fetch 0x1fc#32 2, .store (kStkBase + BitVec.ofNat 32 (4 * (115 + k))) .W32,
       .fetch 0x1fe#32 2]
    have hEBody : evalAutoBlock c0HeadImg 0#32 kStkBase (kcRoBase false)
        (fun i _ => if i = 0 then .stk (115 + k) else .none) 2 0 0x1fc
        rfP stk sharedRodataWords = some (0x200, rf1, stk1, trBody) := by
      have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
      have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
      have ha4 : kStkBase + BitVec.ofNat 32 (4 * (115 + k)) + 4#32 =
          kStkBase + BitVec.ofNat 32 (4 * (115 + (k + 1))) := by
        apply BitVec.eq_of_toNat_eq
        simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [evalAutoBlock, c0HeadImg_size, show (0x1fc : Nat) < 520 by decide,
        show (0x1fc + 2 : Nat) < 520 by decide, show 115 + k < 244 by omega, hf160, hf161,
        stepFlatOp, MemExpr.eval, ConstExpr.interp!, hi0, hi4, ha0P, ha5P, BitVec.add_zero,
        BitVec.zero_add, beq_self_eq_true, hlen, ↓reduceIte, ha4, List.cons_append,
        List.nil_append, rf1, stk1, trBody]
    have hsfBody : KeccakLeakSafe false trBody := by
      refine keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_store ?_ ?_ <|
        keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil false)
      · simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ha01 : rf1.get .a0 = kStkBase + BitVec.ofNat 32 (4 * (115 + (k + 1))) :=
      RegFile.get_set_same rfP (by decide) _
    have ha11 : rf1.get .a1 = kStkBase + 492#32 :=
      (RegFile.get_set_of_ne rfP (by decide) _).trans ha1P
    have hsp1 : rf1.get .sp = kStkBase := (RegFile.get_set_of_ne rfP (by decide) _).trans hspP
    have hra1 : rf1.get .ra = 0x005c#32 := (RegFile.get_set_of_ne rfP (by decide) _).trans hraP
    have hs11 : rf1.get .s1 = core₀.regs.get .s1 :=
      (RegFile.get_set_of_ne rfP (by decide) _).trans hs1P
    cases tl with
    | nil =>
      have hk7 : k = 7 := by simp at hkm; omega
      have hneF : (rf1.get .a0 != rf1.get .a1) = false := by rw [ha01, ha11, hk7]; decide
      have hf163 : fetchAtOff c0HeadImg 0x204 = some (4, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
        fetchAtOff_c0Head 163 (by decide)
      obtain ⟨c2, sh2, rf2, stk2, pcs2, hCt, hnt2, hnp2, hpc2, hregs2, _, _, him2, hstk2, _,
          ⟨hsp2, hs12, hstEq2⟩, hfif2, hev2, hfev2⟩ :=
        keccakStream_of_ct_pred (isC1 := false) (pc₁ := 0x005c#32)
          (Post := fun rf' stk' =>
            rf'.get .sp = kStkBase ∧ rf'.get .s1 = core₀.regs.get .s1 ∧ stk' = stk1)
          hlen (by decide) hntP hnpP hpcP' himP hstkP' (fun dm R hdm => by
            refine eventually_byteStepCT_subimage c0_subImage_head ?_
            rw [show (0x01fc#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x1fc by decide]
            refine evalAutoBlock_sound (by decide) (by rw [c0HeadImg_size]; decide) (by decide)
              (by rw [hlen]; decide) (by decide) (by rw [sharedRodataWords_len]; decide)
              hdm hEBody fun dm1 hdm1 => ?_
            refine stepReloc_bne (by decide) (by rw [c0HeadImg_size]; decide)
              (by rw [c0HeadImg_size]; decide) hf162 (fun _ => by decide) ?_
            dsimp only; rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
            change Eventually _ _
              (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x204)⟩, _⟩ : MachineStateCT 32)
            refine stepReloc_jalr0 (by decide) (by rw [c0HeadImg_size]; decide)
              (by rw [c0HeadImg_size]; decide) hf163 (by rw [hra1]; decide) ?_
            rw [hra1, show (0x005c#32 &&& ~~~1#32 : BitVec 32) = 0x005c#32 by decide]
            refine .done _ ⟨rf1, stk1, dm1, _, rfl, rfl, ?_, by simp [stk1, hlen],
              ⟨hsp1, hs11, rfl⟩, hdm1⟩
            refine keccakLeakSafe_append (keccakLeakSafe_append
              (keccakLeakSafe_append (keccakLeakSafe_nil false) hsfBody)
              (keccakLeakSafe_cons_off0 (by decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
              (keccakLeakSafe_cons_off0 (by decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
      have htr := hPop.trans hCt
      simp only [List.append_nil] at htr
      exact ⟨c2, sh2, _, _, htr, hnt2, hnp2, hpc2,
        (hregs2 .sp (by decide)).trans hsp2, (hregs2 .s1 (by decide)).trans hs12,
        by rw [hfif2]; exact hempP, him2, by rw [hstk2, hstEq2]; rfl,
        hev2.trans hevP, hfev2.trans hfevP⟩
    | cons w2 tl2 =>
      have hkLt7 : k < 7 := by simp at hkm; omega
      have hneT : (rf1.get .a0 != rf1.get .a1) = true := by
        rw [ha01, ha11]; simp only [bne_iff_ne]
        intro h; have hn := congrArg BitVec.toNat h
        simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
      obtain ⟨c2, sh2, rf2, stk2, pcs2, hCt, hnt2, hnp2, hpc2, hregs2, _, _, him2, hstk2, _,
          ⟨hsp2, hra2, ha02, ha12, hs12, hstEq2⟩, hfif2, hev2, hfev2⟩ :=
        keccakStream_of_ct_pred (isC1 := false) (pc₁ := 0x01f8#32)
          (Post := fun rf' stk' =>
            rf'.get .sp = kStkBase ∧ rf'.get .ra = 0x005c#32 ∧
            rf'.get .a0 = kStkBase + BitVec.ofNat 32 (4 * (115 + (k + 1))) ∧
            rf'.get .a1 = kStkBase + 492#32 ∧ rf'.get .s1 = core₀.regs.get .s1 ∧ stk' = stk1)
          hlen (by decide) hntP hnpP hpcP' himP hstkP' (fun dm R hdm => by
            refine eventually_byteStepCT_subimage c0_subImage_head ?_
            rw [show (0x01fc#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x1fc by decide]
            refine evalAutoBlock_sound (by decide) (by rw [c0HeadImg_size]; decide) (by decide)
              (by rw [hlen]; decide) (by decide) (by rw [sharedRodataWords_len]; decide)
              hdm hEBody fun dm1 hdm1 => ?_
            refine stepReloc_bne (by decide) (by rw [c0HeadImg_size]; decide)
              (by rw [c0HeadImg_size]; decide) hf162 (fun _ => by decide) ?_
            dsimp only; rw [hneT]; simp only [↓reduceIte]
            refine .done _ ⟨rf1, stk1, dm1, _, rfl, rfl, ?_, by simp [stk1, hlen],
              ⟨hsp1, hra1, ha01, ha11, hs11, rfl⟩, hdm1⟩
            exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_nil false) hsfBody)
              (keccakLeakSafe_cons_off0 (by decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
      obtain ⟨c3, sh3, ops3, pcs3, hRest, hnt3, hnp3, hpc3, hsp3, hs13, hemp3, him3, hstk3,
          hev3, hfev3⟩ :=
        ih (k := k + 1) (stk := stk1) (by simp [stk1, hlen]) (by simp at hkm ⊢; omega)
          (by simp) hnt2 hnp2 hpc2 ((hregs2 .sp (by decide)).trans hsp2)
          ((hregs2 .ra (by decide)).trans hra2) ((hregs2 .a0 (by decide)).trans ha02)
          ((hregs2 .a1 (by decide)).trans ha12) him2 (by rw [hfif2]; exact hempP)
          (by rw [hstk2, hstEq2])
      have htr := (hPop.trans hCt).trans hRest
      simp only [List.append_nil, List.nil_append, List.cons_append] at htr
      have hwr : writeStkWords stk1 (115 + (k + 1)) (w2 :: tl2) =
          writeStkWords stk (115 + k) (w :: w2 :: tl2) := by
        simp [writeStkWords, stk1, Nat.add_assoc]
      exact ⟨c3, sh3, _, _, htr, hnt3, hnp3, hpc3, hsp3,
        hs13.trans ((hregs2 .s1 (by decide)).trans hs12), hemp3, him3,
        by rw [hstk3, hwr], hev3.trans (hev2.trans hevP), hfev3.trans (hfev2.trans hfevP)⟩

/-- Core 0 `.Lread_outbuf` (`0x01f4` → `0x005c`): pops 8 words `mWords` from `FIFO0` into
`OUT_BUF[0..7]` (`stk[115..122]`). -/
theorem keccak_readOutbuf_exec {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk mWords : List (BitVec 32)} (hlen : stk.length = 244) (hmLen : mWords.length = 8)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = 0x01f4#32) (hsp : core₀.regs.get .sp = kStkBase)
    (hra : core₀.regs.get .ra = 0x005c#32) (ha1 : core₀.regs.get .a1 = 32#32)
    (him₀ : KeccakImemLoaded false sh₀.imems)
    (hempty : (sh₀.fifos.get (kcFifo false)).entries = [])
    (hstk : readBioWords (kcCid false) sh₀ kStkBase 244 = stk) :
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec false core₀ sh₀ core₁ sh₁ mWords [] ops pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = 0x005c#32 ∧
      core₁.regs.get .sp = kStkBase ∧ core₁.regs.get .s1 = core₀.regs.get .s1 ∧
      (sh₁.fifos.get (kcFifo false)).entries = [] ∧
      KeccakImemLoaded false sh₁.imems ∧
      readBioWords (kcCid false) sh₁ kStkBase 244 = writeStkWords stk 115 mWords ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  let rf0 := core₀.toScratchRegFile
  have hsp0 : rf0.get .sp = kStkBase := (core₀.toScratchRegFile_get_lt16 (by decide)).trans hsp
  have hra0 : rf0.get .ra = 0x005c#32 := (core₀.toScratchRegFile_get_lt16 (by decide)).trans hra
  have ha10 : rf0.get .a1 = 32#32 := (core₀.toScratchRegFile_get_lt16 (by decide)).trans ha1
  have hs10 : rf0.get .s1 = core₀.regs.get .s1 := core₀.toScratchRegFile_get_lt16 (by decide)
  have hf157 : fetchAtOff c0HeadImg 0x1f4 = some (2, ⟨.ADDI .a0 .sp (.int64 460)⟩) :=
    fetchAtOff_c0Head 157 (by decide)
  have hf158 : fetchAtOff c0HeadImg 0x1f6 = some (2, ⟨.ADD .a1 .a1 .a0⟩) :=
    fetchAtOff_c0Head 158 (by decide)
  let r1 := rf0.set .a0 (kStkBase + 460#32)
  let r2 := r1.set .a1 (kStkBase + 492#32)
  have hE : evalAluBlock c0HeadImg 0#32 2 0x1f4 rf0 =
      some (0x1f8, r2, [.fetch 0x1f4#32 2, .fetch 0x1f6#32 2]) := by
    have hi460 : (460 : Int64).toBitVec.setWidth 32 = 460#32 := by decide
    have ha01 : r1.get .a0 = kStkBase + 460#32 := RegFile.get_set_same rf0 (by decide) _
    have ha11 : r1.get .a1 = 32#32 := (RegFile.get_set_of_ne rf0 (by decide) _).trans ha10
    have hadd : (32#32 : BitVec 32) + (kStkBase + 460#32) = kStkBase + 492#32 := by decide
    simp only [evalAluBlock, c0HeadImg_size, show (0x1f4 : Nat) < 520 by decide,
      show (0x1f4 + 2 : Nat) < 520 by decide, ↓reduceIte, hf157, hf158, stepFlatOp,
      ConstExpr.interp!, hi460, hsp0, show rf0.set .a0 (kStkBase + 460#32) = r1 from rfl,
      ha01, ha11, hadd, BitVec.zero_add, List.cons_append, List.nil_append, r2]
  obtain ⟨c1, sh1, rf1, stk1, pcs1, hInit, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
      ⟨hsp1, hra1, ha01, ha11, hs11, hst1⟩, hfif1, hev1, hfev1⟩ :=
    keccakStream_of_ct_pred (isC1 := false) (pc₁ := 0x01f8#32)
      (Post := fun rf' stk' =>
        rf'.get .sp = kStkBase ∧ rf'.get .ra = 0x005c#32 ∧
        rf'.get .a0 = kStkBase + 460#32 ∧ rf'.get .a1 = kStkBase + 492#32 ∧
        rf'.get .s1 = core₀.regs.get .s1 ∧ stk' = stk)
      hlen (by decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        rw [show (0x01f4#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x1f4 by decide]
        refine kc_evalAlu_head (isC1 := false) hE ?_
        refine .done _ ⟨r2, stk, dm, _, rfl, rfl, ?_, hlen,
          ⟨(RegFile.get_set_of_ne r1 (by decide) _).trans
             ((RegFile.get_set_of_ne rf0 (by decide) _).trans hsp0),
           (RegFile.get_set_of_ne r1 (by decide) _).trans
             ((RegFile.get_set_of_ne rf0 (by decide) _).trans hra0),
           (RegFile.get_set_of_ne r1 (by decide) _).trans (RegFile.get_set_same rf0 (by decide) _),
           RegFile.get_set_same r1 (by decide) _,
           (RegFile.get_set_of_ne r1 (by decide) _).trans
             ((RegFile.get_set_of_ne rf0 (by decide) _).trans hs10), rfl⟩, hdm⟩
        exact keccakLeakSafe_cons_off (by decide) <|
          keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil false))
  obtain ⟨c2, sh2, ops2, pcs2, hLoop, hnt2, hnp2, hpc2, hsp2, hs12, hemp2, him2, hstk2,
      hev2, hfev2⟩ :=
    keccak_readOutbuf_loop (k := 0) (ms := mWords) hlen (by omega) (by omega) hnt1 hnp1 hpc1
      ((hregs1 .sp (by decide)).trans hsp1) ((hregs1 .ra (by decide)).trans hra1)
      ((hregs1 .a0 (by decide)).trans ha01) ((hregs1 .a1 (by decide)).trans ha11)
      him1 (by rw [hfif1]; exact hempty) (by rw [hstk1, hst1])
  have htr := hInit.trans hLoop
  simp only [List.nil_append] at htr
  exact ⟨c2, sh2, _, _, htr, hnt2, hnp2, hpc2, hsp2,
    hs12.trans ((hregs1 .s1 (by decide)).trans hs11), hemp2, him2, hstk2,
    hev2.trans hev1, hfev2.trans hfev1⟩

/-! ## 3. Post-Clock Setup, Reset State & Cached-PRF Branch (`kcClkStartPc` →
  `kcPrfAbsPc` / `0x00b4`) -/

private theorem keccak_resetAndBranch_exec {isC1 : Bool} {core₀ : BioCoreState}
    {sh₀ : BioSharedState} {stk : List (BitVec 32)} {op inLen : Nat}
    (hlen : stk.length = 244) (hop : op < 5) (hin : inLen < 16384)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = if isC1 then 0x0058#32 else 0x005c#32)
    (hsp : core₀.regs.get .sp = kStkBase)
    (hs1 : core₀.regs.get .s1 = BitVec.ofNat 32 inLen)
    (hstk2 : stk[2]'(by rw [hlen]; omega) = BitVec.ofNat 32 op)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    ∃ core₁ sh₁ pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧
      core₁.pc = (if op = 2 ∧ 8192 ≤ inLen then kcPrfAbsPc isC1 else 0x00b4#32) ∧
      core₁.regs.get .sp = kStkBase ∧ core₁.regs.get .s1 = BitVec.ofNat 32 inLen ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = applyCompZero stk ∧
      HasBiBuf (applyCompZero stk) 8 (encodeCompState keccakZeroState) ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  let rf0 := core₀.toScratchRegFile
  have hsp0 : rf0.get .sp = kStkBase := (core₀.toScratchRegFile_get_lt16 (by decide)).trans hsp
  have hs10 : rf0.get .s1 = BitVec.ofNat 32 inLen :=
    (core₀.toScratchRegFile_get_lt16 (by decide)).trans hs1
  let stkZ := applyCompZero stk
  have hlenZ : stkZ.length = 244 := by rw [applyCompZero_length, hlen]
  have hbufZ : HasBiBuf stkZ 8 (encodeCompState keccakZeroState) := applyCompZero_hasBiBuf stk hlen
  have hstkZ2 : stkZ[2]'(by rw [hlenZ]; omega) = BitVec.ofNat 32 op := by
    have h := applyCompZero_getElem_outside stk hlen 2 (by omega) (Or.inl (by omega))
    simpa only [stkZ] using h.trans hstk2
  let retPc : BitVec 32 := if isC1 then 0x005c#32 else 0x0060#32
  -- Phase 1: `jal ra, .Lreset_state` + `resetState_ct`
  obtain ⟨c1, sh1, rf1, stk1, pcs1, hRst, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
      ⟨hsp1, hs11, hst1⟩, hfif1, hev1, hfev1⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := retPc)
      (Post := fun rf' stk' =>
        rf'.get .sp = kStkBase ∧ rf'.get .s1 = BitVec.ofNat 32 inLen ∧ stk' = stkZ)
      hlen (by cases isC1 <;> decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        have hfJal : fetchAtOff (kcHeadImg isC1) (if isC1 then 0x58 else 0x5c) =
            some (4, ⟨.JAL .ra (.int64 (if isC1 then 512 else 648))⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 31 (by decide)
          · exact fetchAtOff_c1Head 29 (by decide)
        rw [show (if isC1 then (0x0058#32 : BitVec 32) else 0x005c#32) =
            0#32 + BitVec.ofNat 32 (if isC1 then 0x58 else 0x5c) by cases isC1 <;> decide]
        refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1)
          (by cases isC1 <;> simp [kcHeadImg, c0HeadImg_size, c1HeadImg_size])
          hfJal (by cases isC1 <;> decide) ?_
        rw [show (0#32 + BitVec.ofNat 32 (if isC1 then 0x58 else 0x5c) +
            (if isC1 then (512 : Int64) else 648).toBitVec.setWidth 32 : BitVec 32) =
            kcAuxBase isC1 + 0x0dc#32 by cases isC1 <;> decide]
        refine resetState_ct (kc_subImage_aux isC1) (by cases isC1 <;> decide)
          (by cases isC1 <;> decide) (by cases isC1 <;> decide)
          (by cases isC1 <;> rw [sharedRodataWords_len] <;> decide)
          ((RegFile.get_set_of_ne rf0 (by decide) _).trans hsp0) hlen
          (by rw [RegFile.get_set_same rf0 (by decide)]; cases isC1 <;> decide) hdm
          fun rf' dm' _ hpres hdm' => ?_
        rw [RegFile.get_set_same rf0 (by decide),
          show ((0#32 + BitVec.ofNat 32 (if isC1 then 0x58 else 0x5c) + 4#32) &&& ~~~1#32 :
            BitVec 32) = retPc by cases isC1 <;> decide]
        refine .done _ ⟨rf', stkZ, dm', _, rfl, rfl, ?_, hlenZ,
          ⟨(hpres .sp (by decide) (by decide)).trans
            ((RegFile.get_set_of_ne rf0 (by decide) _).trans hsp0),
           (hpres .s1 (by decide) (by decide)).trans
            ((RegFile.get_set_of_ne rf0 (by decide) _).trans hs10), rfl⟩, hdm'⟩
        exact keccakLeakSafe_append (keccakLeakSafe_append
          (keccakLeakSafe_append (keccakLeakSafe_nil isC1)
            (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
              keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
          (keccakLeakSafe_of_auxCore (auxCoreLeakOk_resetState (kcAuxBase isC1))))
          (keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
  -- Phase 2: branch to `.Lprf_abs` (`kcPrfAbsPc isC1`) or `.Labs_blk_init` (`0x00b4#32`)
  let rfA := c1.toScratchRegFile
  have hspA : rfA.get .sp = kStkBase :=
    (c1.toScratchRegFile_get_lt16 (by decide)).trans ((hregs1 .sp (by decide)).trans hsp1)
  have hs1A : rfA.get .s1 = BitVec.ofNat 32 inLen :=
    (c1.toScratchRegFile_get_lt16 (by decide)).trans ((hregs1 .s1 (by decide)).trans hs11)
  let tgtPc : BitVec 32 := if op = 2 ∧ 8192 ≤ inLen then kcPrfAbsPc isC1 else 0x00b4#32
  obtain ⟨c2, sh2, rf2, stk2, pcs2, hBr, hnt2, hnp2, hpc2, hregs2, _, _, him2, hstk2, _,
      ⟨hsp2, hs12, hst2⟩, hfif2, hev2, hfev2⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := tgtPc)
      (Post := fun rf' stk' =>
        rf'.get .sp = kStkBase ∧ rf'.get .s1 = BitVec.ofNat 32 inLen ∧ stk' = stkZ)
      hlenZ (by cases isC1 <;> decide) hnt1 hnp1 hpc1 him1 (by rw [hstk1, hst1])
      (fun dm R hdm => by
        let off0 : Nat := if isC1 then 0x5c else 0x60
        let offBne : Nat := if isC1 then 0x60 else 0x64
        let offSrli : Nat := if isC1 then 0x64 else 0x68
        let offBeq : Nat := if isC1 then 0x68 else 0x6c
        have hlt0 : off0 < (kcHeadImg isC1).size := by
          cases isC1 <;> simp [off0, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
        have hlt2 : off0 + 2 < (kcHeadImg isC1).size := by
          cases isC1 <;> simp [off0, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
        have hltBne : offBne < (kcHeadImg isC1).size := by
          cases isC1 <;> simp [offBne, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
        have hltSrli : offSrli < (kcHeadImg isC1).size := by
          cases isC1 <;> simp [offSrli, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
        have hltBeq : offBeq < (kcHeadImg isC1).size := by
          cases isC1 <;> simp [offBeq, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
        have hfLw : fetchAtOff (kcHeadImg isC1) off0 = some (2, ⟨.LW .a1 ⟨.sp, .int64 8⟩⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 32 (by decide)
          · exact fetchAtOff_c1Head 30 (by decide)
        have hfLi : fetchAtOff (kcHeadImg isC1) (off0 + 2) =
            some (2, ⟨.ADDI .a5 .x0 (.int64 2)⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 33 (by decide)
          · exact fetchAtOff_c1Head 31 (by decide)
        have hfBne : fetchAtOff (kcHeadImg isC1) offBne =
            some (4, ⟨.BNE .a1 .a5 (.int64 (if isC1 then 84 else 80))⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 34 (by decide)
          · exact fetchAtOff_c1Head 32 (by decide)
        have hfSrli : fetchAtOff (kcHeadImg isC1) offSrli = some (4, ⟨.SRLI .a5 .s1 13⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 35 (by decide)
          · exact fetchAtOff_c1Head 33 (by decide)
        have hfBeq : fetchAtOff (kcHeadImg isC1) offBeq =
            some (4, ⟨.BEQ .a5 .x0 (.int64 (if isC1 then 76 else 72))⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 36 (by decide)
          · exact fetchAtOff_c1Head 34 (by decide)
        let rB := (rfA.set .a1 (BitVec.ofNat 32 op)).set .a5 2#32
        have hEB : evalAutoBlock (kcHeadImg isC1) 0#32 kStkBase (kcRoBase isC1)
            (fun i _ => if i = 0 then .stk 2 else .none) 2 0 off0 rfA stkZ sharedRodataWords =
            some (offBne, rB, stkZ,
              [.fetch (BitVec.ofNat 32 off0) 2, .load (kStkBase + 8#32) .W32,
               .fetch (BitVec.ofNat 32 (off0 + 2)) 2]) := by
          have hi8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
          have hi2 : (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
          have ha8 : (kStkBase + 8#32 == kStkBase + BitVec.ofNat 32 (4 * 2)) = true := by decide
          have hoffEq : off0 + 2 + 2 = offBne := by cases isC1 <;> decide
          have hadd0 : (0#32 : BitVec 32) + BitVec.ofNat 32 off0 = BitVec.ofNat 32 off0 :=
            BitVec.zero_add _
          have hadd2 : (0#32 : BitVec 32) + BitVec.ofNat 32 (off0 + 2) =
              BitVec.ofNat 32 (off0 + 2) := BitVec.zero_add _
          simp only [evalAutoBlock, hlt0, hlt2, show (2 : Nat) < 244 by decide,
            hfLw, hfLi, stepFlatOp, MemExpr.eval, ConstExpr.interp!, hi8, hi2, hspA, ha8,
            hlenZ, hstkZ2, RegFile.get_x0, BitVec.zero_add, ↓reduceIte, ↓reduceDIte, hoffEq,
            hadd0, hadd2, List.cons_append, List.nil_append, rB]
        have hspB : rB.get .sp = kStkBase :=
          (RegFile.get_set_of_ne _ (by decide) _).trans
            ((RegFile.get_set_of_ne rfA (by decide) _).trans hspA)
        have hs1B : rB.get .s1 = BitVec.ofNat 32 inLen :=
          (RegFile.get_set_of_ne _ (by decide) _).trans
            ((RegFile.get_set_of_ne rfA (by decide) _).trans hs1A)
        have ha1B : rB.get .a1 = BitVec.ofNat 32 op :=
          (RegFile.get_set_of_ne _ (by decide) _).trans (RegFile.get_set_same rfA (by decide) _)
        have ha5B : rB.get .a5 = 2#32 := RegFile.get_set_same _ (by decide) _
        have hsfB : KeccakLeakSafe isC1
            [.fetch (BitVec.ofNat 32 off0) 2, .load (kStkBase + 8#32) .W32,
             .fetch (BitVec.ofNat 32 (off0 + 2)) 2] :=
          keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_other (by simp) (by simp) <|
          keccakLeakSafe_cons_off (by cases isC1 <;> decide) (keccakLeakSafe_nil isC1)
        refine eventually_byteStepCT_subimage (kc_subImage_head isC1) ?_
        rw [show retPc = 0#32 + BitVec.ofNat 32 off0 by cases isC1 <;> decide]
        refine evalAutoBlock_sound (by decide) (kcHeadImg_fit isC1) (by decide)
          (by rw [hlenZ]; decide) (by cases isC1 <;> decide)
          (by cases isC1 <;> rw [sharedRodataWords_len] <;> decide) hdm hEB fun dmB hdmB => ?_
        refine stepReloc_bne (by decide) (kcHeadImg_fit isC1) hltBne hfBne
          (fun _ => by cases isC1 <;> decide) ?_
        dsimp only
        by_cases hop2 : op = 2
        · have hneF : (rB.get .a1 != rB.get .a5) = false := by rw [ha1B, ha5B, hop2]; rfl
          rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show (0#32 + BitVec.ofNat 32 offBne + 4#32 : BitVec 32) =
              0#32 + BitVec.ofNat 32 offSrli by cases isC1 <;> decide]
          let shVal : BitVec 32 := BitVec.ofNat 32 inLen >>> 13
          let rC := rB.set .a5 shVal
          have hEC : evalAluBlock (kcHeadImg isC1) 0#32 1 offSrli rB =
              some (offBeq, rC, [.fetch (BitVec.ofNat 32 offSrli) 4]) := by
            have hoffEq2 : offSrli + 4 = offBeq := by cases isC1 <;> decide
            simp only [evalAluBlock, hltSrli, show (13 : Nat) < 32 by decide, ↓reduceIte,
              hfSrli, stepFlatOp, hs1B, BitVec.zero_add, hoffEq2, List.cons_append,
              List.nil_append, rC, shVal]
          refine evalAluBlock_sound (by decide) (kcHeadImg_fit isC1) hEC ?_
          refine stepReloc_beq (by decide) (kcHeadImg_fit isC1) hltBeq hfBeq
            (fun _ => by cases isC1 <;> decide) ?_
          dsimp only
          have hspC : rC.get .sp = kStkBase := (RegFile.get_set_of_ne rB (by decide) _).trans hspB
          have hs1C : rC.get .s1 = BitVec.ofNat 32 inLen :=
            (RegFile.get_set_of_ne rB (by decide) _).trans hs1B
          have ha5C : rC.get .a5 = shVal := RegFile.get_set_same rB (by decide) _
          by_cases hge : 8192 ≤ inLen
          · have hshNe : shVal ≠ 0#32 := by
              intro h; have hn := congrArg BitVec.toNat h
              simp only [shVal, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] at hn; omega
            have hbeqF : (rC.get .a5 == rC.get .x0) = false := by
              rw [ha5C, RegFile.get_x0, beq_eq_false_iff_ne]; exact hshNe
            rw [hbeqF]; simp only [Bool.false_eq_true, ↓reduceIte]
            have htgtEq : tgtPc = 0#32 + BitVec.ofNat 32 offBeq + 4#32 := by
              dsimp only [tgtPc]; simp only [hop2, hge, and_self, ↓reduceIte]
              cases isC1 <;> decide
            refine .done _ ⟨rC, stkZ, dmB, _, by rw [htgtEq], rfl, ?_, hlenZ,
              ⟨hspC, hs1C, rfl⟩, hdmB⟩
            exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
              (keccakLeakSafe_append (keccakLeakSafe_nil isC1) hsfB)
              (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
              (keccakLeakSafe_cons_off (by cases isC1 <;> decide) (keccakLeakSafe_nil isC1)))
              (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1))
          · have hshEq : shVal = 0#32 := by
              apply BitVec.eq_of_toNat_eq
              simp only [shVal, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega
            have hbeqT : (rC.get .a5 == rC.get .x0) = true := by
              rw [ha5C, RegFile.get_x0, hshEq]; rfl
            rw [hbeqT]; simp only [↓reduceIte]
            have htgtEq : tgtPc = 0#32 + BitVec.ofNat 32 offBeq +
                (if isC1 then (76 : Int64) else 72).toBitVec.setWidth 32 := by
              dsimp only [tgtPc]; simp only [hge, and_false, ↓reduceIte]
              cases isC1 <;> decide
            refine .done _ ⟨rC, stkZ, dmB, _, by rw [htgtEq], rfl, ?_, hlenZ,
              ⟨hspC, hs1C, rfl⟩, hdmB⟩
            exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
              (keccakLeakSafe_append (keccakLeakSafe_nil isC1) hsfB)
              (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
              (keccakLeakSafe_cons_off (by cases isC1 <;> decide) (keccakLeakSafe_nil isC1)))
              (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1))
        · have hneT : (rB.get .a1 != rB.get .a5) = true := by
            rw [ha1B, ha5B, bne_iff_ne]
            intro h; have hn := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat] at hn; omega
          rw [hneT]; simp only [↓reduceIte]
          have htgtEq : tgtPc = 0#32 + BitVec.ofNat 32 offBne +
              (if isC1 then (84 : Int64) else 80).toBitVec.setWidth 32 := by
            dsimp only [tgtPc]; simp only [hop2, false_and, ↓reduceIte]
            cases isC1 <;> decide
          refine .done _ ⟨rB, stkZ, dmB, _, by rw [htgtEq], rfl, ?_, hlenZ,
            ⟨hspB, hs1B, rfl⟩, hdmB⟩
          exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_nil isC1) hsfB)
            (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
              keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
  have htr := hRst.trans hBr
  simp only [List.append_nil] at htr
  exact ⟨c2, sh2, _, htr, hnt2, hnp2, hpc2, (hregs2 .sp (by decide)).trans hsp2,
    (hregs2 .s1 (by decide)).trans hs12, him2, by rw [hstk2, hst2], hbufZ,
    hfif2.trans hfif1, hev2.trans hev1, hfev2.trans hfev1⟩

/-- Execute `kcClkStartPc isC1` → `kcPrfAbsPc isC1` (if `op = 2 ∧ 8192 ≤ inLen`) or `0x00b4#32`:
samples `clkStart`, stores `stk[0]`, reads 8-word `mWords` if Core 0 `op = 4`, and zeroes the
Keccak state via `.Lreset_state`. -/
theorem keccak_postClk_exec {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk mWords : List (BitVec 32)} {op inLen : Nat} (clkStart : BitVec 30)
    (hlen : stk.length = 244) (hop : op < 5) (hno4 : isC1 = true → op ≠ 4) (hin : inLen < 16384)
    (hmLen : mWords.length = if isC1 = false ∧ op = 4 then 8 else 0)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = kcClkStartPc isC1) (hsp : core₀.regs.get .sp = kStkBase)
    (ha1 : core₀.regs.get .a1 = BitVec.ofNat 32 op)
    (hs1 : core₀.regs.get .s1 = BitVec.ofNat 32 inLen)
    (hstk2 : stk[2]'(by rw [hlen]; omega) = BitVec.ofNat 32 op)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hempty : (sh₀.fifos.get (kcFifo isC1)).entries = [])
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    let stkAfter := applyCompZero
      (if isC1 = false ∧ op = 4 then writeStkWords (stk.set 0 (kcCidBits isC1 ++
        clkStart)) 115 mWords
       else stk.set 0 (kcCidBits isC1 ++ clkStart))
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ mWords [] ops pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧
      core₁.pc = (if op = 2 ∧ 8192 ≤ inLen then kcPrfAbsPc isC1 else 0x00b4#32) ∧
      core₁.regs.get .sp = kStkBase ∧ core₁.regs.get .s1 = BitVec.ofNat 32 inLen ∧
      (sh₁.fifos.get (kcFifo isC1)).entries = [] ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stkAfter ∧
      HasBiBuf stkAfter 8 (encodeCompState keccakZeroState) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  intro stkAfter
  have hdec : ∃ d,
      bioDecode (bioFetchHalf (kcCid isC1) sh₀ (kcClkStartPc isC1 &&& ~~~1#32))
        (bioFetchWord32 (kcCid isC1) sh₀ (kcClkStartPc isC1 &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.size = 2 ∧ d.instr.op = .ADD .a0 .x0 .x31 := by
    cases isC1
    · exact ⟨_, bioDecode_at_kcHead (isC1 := false) him₀ (by decide) (by decide) (by decide) rfl,
        by decide, by decide, by decide⟩
    · exact ⟨_, bioDecode_at_kcHead (isC1 := true) him₀ (by decide) (by decide) (by decide) rfl,
        by decide, by decide, by decide⟩
  obtain ⟨d, hd, hwf, hsz, hopD⟩ := hdec
  have ⟨hClk, hntC, hnpC, hpcC⟩ :=
    keccakStream_clkRead clkStart hnt hnp hpc hd hwf hopD (by decide) (by decide)
  let clkVal := kcCidBits isC1 ++ clkStart
  let cC : BioCoreState := { core₀ with
    pc := ((kcClkStartPc isC1 &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
    regs := core₀.regs.set .a0 clkVal }
  have hpcC' : cC.pc = if isC1 then 0x0056#32 else 0x004c#32 := by
    rw [hpcC, hsz]; cases isC1 <;> decide
  have hspC : cC.regs.get .sp = kStkBase := by simpa [cC, BioRegs.get, BioRegs.set] using hsp
  have ha1C : cC.regs.get .a1 = BitVec.ofNat 32 op := by
    simpa [cC, BioRegs.get, BioRegs.set] using ha1
  have hs1C : cC.regs.get .s1 = BitVec.ofNat 32 inLen := by
    simpa [cC, BioRegs.get, BioRegs.set] using hs1
  have ha0C : cC.regs.get .a0 = clkVal := by simp [cC, BioRegs.get, BioRegs.set]
  let stk0 := stk.set 0 clkVal
  have hlen0 : stk0.length = 244 := by simp [stk0, hlen]
  have hstk02 : stk0[2]'(by rw [hlen0]; omega) = BitVec.ofNat 32 op := by
    dsimp only [stk0]; rw [List.getElem_set_ne (by decide)]; exact hstk2
  cases isC1
  · let rfC := cC.toScratchRegFile
    have hspCr : rfC.get .sp = kStkBase := (cC.toScratchRegFile_get_lt16 (by decide)).trans hspC
    have ha0Cr : rfC.get .a0 = clkVal := (cC.toScratchRegFile_get_lt16 (by decide)).trans ha0C
    have ha1Cr : rfC.get .a1 = BitVec.ofNat 32 op :=
      (cC.toScratchRegFile_get_lt16 (by decide)).trans ha1C
    have hs1Cr : rfC.get .s1 = BitVec.ofNat 32 inLen :=
      (cC.toScratchRegFile_get_lt16 (by decide)).trans hs1C
    have hf26 : fetchAtOff c0HeadImg 0x4c = some (2, ⟨.SW .a0 ⟨.sp, .int64 0⟩⟩) :=
      fetchAtOff_c0Head 26 (by decide)
    have hf27 : fetchAtOff c0HeadImg 0x4e = some (2, ⟨.ADDI .a5 .x0 (.int64 4)⟩) :=
      fetchAtOff_c0Head 27 (by decide)
    have hf28 : fetchAtOff c0HeadImg 0x50 = some (4, ⟨.BNE .a1 .a5 (.int64 12)⟩) :=
      fetchAtOff_c0Head 28 (by decide)
    let rSw := rfC.set .a5 4#32
    have hESw : evalAutoBlock c0HeadImg 0#32 kStkBase (kcRoBase false)
        (fun i _ => if i = 0 then .stk 0 else .none) 2 0 0x4c rfC stk sharedRodataWords =
        some (0x50, rSw, stk0, [.fetch 0x4c#32 2, .store kStkBase .W32, .fetch 0x4e#32 2]) := by
      have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
      have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
      have ha0Eq : (kStkBase == kStkBase + BitVec.ofNat 32 (4 * 0)) = true := by decide
      simp only [evalAutoBlock, c0HeadImg_size, show (0x4c : Nat) < 520 by decide,
        show (0x4c + 2 : Nat) < 520 by decide, show (0 : Nat) < 244 by decide, hf26, hf27,
        stepFlatOp, MemExpr.eval, ConstExpr.interp!, hi0, hi4, hspCr, ha0Cr, ha0Eq, hlen,
        BitVec.add_zero, BitVec.zero_add, RegFile.get_x0, ↓reduceIte,
        List.cons_append, List.nil_append, rSw, stk0]
    have hsfSw : KeccakLeakSafe false
        [.fetch 0x4c#32 2, .store kStkBase .W32, .fetch 0x4e#32 2] :=
      keccakLeakSafe_cons_off (by decide) <|
      keccakLeakSafe_cons_store (by decide) (by decide) <|
      keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil false)
    by_cases hop4 : op = 4
    · have hf29 : fetchAtOff c0HeadImg 0x54 = some (4, ⟨.ADDI .a1 .x0 (.int64 32)⟩) :=
        fetchAtOff_c0Head 29 (by decide)
      have hf30 : fetchAtOff c0HeadImg 0x58 = some (4, ⟨.JAL .ra (.int64 412)⟩) :=
        fetchAtOff_c0Head 30 (by decide)
      obtain ⟨c1, sh1, rf1, stk1, pcs1, hGo, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
          ⟨hsp1, hra1, ha11, hs11, hst1⟩, hfif1, hev1, hfev1⟩ :=
        keccakStream_of_ct_pred (isC1 := false) (pc₁ := 0x01f4#32)
          (Post := fun rf' stk' =>
            rf'.get .sp = kStkBase ∧ rf'.get .ra = 0x005c#32 ∧ rf'.get .a1 = 32#32 ∧
            rf'.get .s1 = BitVec.ofNat 32 inLen ∧ stk' = stk0)
          hlen (by decide) hntC hnpC hpcC' him₀ hstk (fun dm R hdm => by
            refine eventually_byteStepCT_subimage c0_subImage_head ?_
            rw [show (0x004c#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x4c by decide]
            refine evalAutoBlock_sound (by decide) (by rw [c0HeadImg_size]; decide) (by decide)
              (by rw [hlen]; decide) (by decide) (by rw [sharedRodataWords_len]; decide)
              hdm hESw fun dm0 hdm0 => ?_
            refine stepReloc_bne (by decide) (by rw [c0HeadImg_size]; decide)
              (by rw [c0HeadImg_size]; decide) hf28 (fun _ => by decide) ?_
            dsimp only
            have hneF : (rSw.get .a1 != rSw.get .a5) = false := by
              rw [(RegFile.get_set_of_ne rfC (by decide) _).trans ha1Cr,
                RegFile.get_set_same rfC (by decide), hop4]; rfl
            rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
            change Eventually _ _
              (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x54)⟩, _⟩ : MachineStateCT 32)
            let r32 := rSw.set .a1 32#32
            have hE32 : evalAluBlock c0HeadImg 0#32 1 0x54 rSw =
                some (0x58, r32, [.fetch 0x54#32 4]) := by
              have hi32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
              simp only [evalAluBlock, c0HeadImg_size, show (0x54 : Nat) < 520 by decide,
                ↓reduceIte, hf29, stepFlatOp, ConstExpr.interp!, hi32, RegFile.get_x0,
                BitVec.zero_add, List.cons_append, List.nil_append, r32]
            refine evalAluBlock_sound (by decide) (by rw [c0HeadImg_size]; decide) hE32 ?_
            refine stepReloc_jal (by decide) (by rw [c0HeadImg_size]; decide)
              (by rw [c0HeadImg_size]; decide) hf30 (by decide) ?_
            refine .done _ ⟨r32.set .ra (0#32 + BitVec.ofNat 32 0x58 + 4#32), stk0, dm0, _,
              rfl, rfl, ?_, hlen0,
              ⟨(RegFile.get_set_of_ne r32 (by decide) _).trans
                ((RegFile.get_set_of_ne rSw (by decide) _).trans
                  ((RegFile.get_set_of_ne rfC (by decide) _).trans hspCr)),
               RegFile.get_set_same r32 (by decide) _,
               (RegFile.get_set_of_ne r32 (by decide) _).trans (RegFile.get_set_same rSw (by decide)
                 _),
               (RegFile.get_set_of_ne r32 (by decide) _).trans
                ((RegFile.get_set_of_ne rSw (by decide) _).trans
                  ((RegFile.get_set_of_ne rfC (by decide) _).trans hs1Cr)), rfl⟩, hdm0⟩
            exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
              (keccakLeakSafe_append (keccakLeakSafe_nil false) hsfSw)
              (keccakLeakSafe_cons_off0 (by decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
              (keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil false)))
              (keccakLeakSafe_cons_off0 (by decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
      obtain ⟨c2, sh2, ops2, pcs2, hRd, hnt2, hnp2, hpc2, hsp2, hs12, hemp2, him2, hstk2,
          hev2, hfev2⟩ :=
        keccak_readOutbuf_exec hlen0 (by simpa [hop4] using hmLen) hnt1 hnp1 hpc1
          ((hregs1 .sp (by decide)).trans hsp1) ((hregs1 .ra (by decide)).trans hra1)
          ((hregs1 .a1 (by decide)).trans ha11) him1 (by rw [hfif1]; exact hempty)
          (by rw [hstk1, hst1])
      have hlenM : (writeStkWords stk0 115 mWords).length = 244 := by
        rw [writeStkWords_length, hlen0]
      have hstkM2 : (writeStkWords stk0 115 mWords)[2]'(by rw [hlenM]; omega) =
          BitVec.ofNat 32 op := by
        rw [writeStkWords_getElem_outside stk0 115 mWords 2 (by rw [hlen0]; omega)
          (Or.inl (by omega))]
        exact hstk02
      obtain ⟨c3, sh3, pcs3, hRb, hnt3, hnp3, hpc3, hsp3, hs13, him3, hstk3, hbuf3,
          hfif3, hev3, hfev3⟩ :=
        keccak_resetAndBranch_exec (isC1 := false) hlenM hop hin hnt2 hnp2 hpc2 hsp2
          (hs12.trans ((hregs1 .s1 (by decide)).trans hs11)) hstkM2 him2 hstk2
      have htr := ((hClk.trans hGo).trans hRd).trans hRb
      simp only [List.append_nil, List.nil_append] at htr
      have hEqA : applyCompZero (writeStkWords stk0 115 mWords) = stkAfter := by
        simp [stkAfter, hop4, stk0, clkVal]
      exact ⟨c3, sh3, _, _, htr, hnt3, hnp3, hpc3, hsp3, hs13, by rw [hfif3]; exact hemp2,
        him3, by rw [hstk3, hEqA], by rw [← hEqA]; exact hbuf3,
        hev3.trans (hev2.trans hev1), hfev3.trans (hfev2.trans hfev1)⟩
    · have hmNil : mWords = [] := List.eq_nil_of_length_eq_zero (by simpa [hop4] using hmLen)
      subst hmNil
      obtain ⟨c1, sh1, rf1, stk1, pcs1, hGo, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
          ⟨hsp1, hs11, hst1⟩, hfif1, hev1, hfev1⟩ :=
        keccakStream_of_ct_pred (isC1 := false) (pc₁ := 0x005c#32)
          (Post := fun rf' stk' =>
            rf'.get .sp = kStkBase ∧ rf'.get .s1 = BitVec.ofNat 32 inLen ∧ stk' = stk0)
          hlen (by decide) hntC hnpC hpcC' him₀ hstk (fun dm R hdm => by
            refine eventually_byteStepCT_subimage c0_subImage_head ?_
            rw [show (0x004c#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x4c by decide]
            refine evalAutoBlock_sound (by decide) (by rw [c0HeadImg_size]; decide) (by decide)
              (by rw [hlen]; decide) (by decide) (by rw [sharedRodataWords_len]; decide)
              hdm hESw fun dm0 hdm0 => ?_
            refine stepReloc_bne (by decide) (by rw [c0HeadImg_size]; decide)
              (by rw [c0HeadImg_size]; decide) hf28 (fun _ => by decide) ?_
            dsimp only
            have hneT : (rSw.get .a1 != rSw.get .a5) = true := by
              rw [(RegFile.get_set_of_ne rfC (by decide) _).trans ha1Cr,
                RegFile.get_set_same rfC (by decide), bne_iff_ne]
              intro h; have hn := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat] at hn; omega
            rw [hneT]; simp only [↓reduceIte]
            refine .done _ ⟨rSw, stk0, dm0, _, rfl, rfl, ?_, hlen0,
              ⟨(RegFile.get_set_of_ne rfC (by decide) _).trans hspCr,
               (RegFile.get_set_of_ne rfC (by decide) _).trans hs1Cr, rfl⟩, hdm0⟩
            exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_nil false) hsfSw)
              (keccakLeakSafe_cons_off0 (by decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
      obtain ⟨c2, sh2, pcs2, hRb, hnt2, hnp2, hpc2, hsp2, hs12, him2, hstk2, hbuf2,
          hfif2, hev2, hfev2⟩ :=
        keccak_resetAndBranch_exec (isC1 := false) hlen0 hop hin hnt1 hnp1 hpc1
          ((hregs1 .sp (by decide)).trans hsp1) ((hregs1 .s1 (by decide)).trans hs11)
          hstk02 him1 (by rw [hstk1, hst1])
      have htr := (hClk.trans hGo).trans hRb
      simp only [List.append_nil] at htr
      have hEqA : applyCompZero stk0 = stkAfter := by simp [stkAfter, hop4, stk0, clkVal]
      exact ⟨c2, sh2, _, _, htr, hnt2, hnp2, hpc2, hsp2, hs12,
        by rw [hfif2, hfif1]; exact hempty, him2, by rw [hstk2, hEqA],
        by rw [← hEqA]; exact hbuf2, hev2.trans hev1, hfev2.trans hfev1⟩
  · have hmNil : mWords = [] := List.eq_nil_of_length_eq_zero (by simpa using hmLen)
    subst hmNil
    let rfC := cC.toScratchRegFile
    have hspCr : rfC.get .sp = kStkBase := (cC.toScratchRegFile_get_lt16 (by decide)).trans hspC
    have ha0Cr : rfC.get .a0 = clkVal := (cC.toScratchRegFile_get_lt16 (by decide)).trans ha0C
    have hs1Cr : rfC.get .s1 = BitVec.ofNat 32 inLen :=
      (cC.toScratchRegFile_get_lt16 (by decide)).trans hs1C
    have hf28 : fetchAtOff c1HeadImg 0x56 = some (2, ⟨.SW .a0 ⟨.sp, .int64 0⟩⟩) :=
      fetchAtOff_c1Head 28 (by decide)
    have hESw : evalAutoBlock c1HeadImg 0#32 kStkBase (kcRoBase true)
        (fun _ _ => .stk 0) 1 0 0x56 rfC stk sharedRodataWords =
        some (0x58, rfC, stk0, [.fetch 0x56#32 2, .store kStkBase .W32]) := by
      have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
      have ha0Eq : (kStkBase == kStkBase + BitVec.ofNat 32 (4 * 0)) = true := by decide
      simp only [evalAutoBlock, c1HeadImg_size, show (0x56 : Nat) < 380 by decide,
        show (0 : Nat) < 244 by decide, hf28, stepFlatOp, MemExpr.eval, ConstExpr.interp!, hi0,
        hspCr, ha0Cr, ha0Eq, hlen, BitVec.add_zero, BitVec.zero_add, ↓reduceIte,
        List.append_nil, stk0]
    obtain ⟨c1, sh1, rf1, stk1, pcs1, hSw, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
        ⟨hsp1, hs11, hst1⟩, hfif1, hev1, hfev1⟩ :=
      keccakStream_of_ct_pred (isC1 := true) (pc₁ := 0x0058#32)
        (Post := fun rf' stk' =>
          rf'.get .sp = kStkBase ∧ rf'.get .s1 = BitVec.ofNat 32 inLen ∧ stk' = stk0)
        hlen (by decide) hntC hnpC hpcC' him₀ hstk (fun dm R hdm => by
          refine eventually_byteStepCT_subimage c1_subImage_head ?_
          rw [show (0x0056#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x56 by decide]
          refine evalAutoBlock_sound (by decide) (by rw [c1HeadImg_size]; decide) (by decide)
            (by rw [hlen]; decide) (by decide) (by rw [sharedRodataWords_len]; decide)
            hdm hESw fun dm0 hdm0 => .done _ ⟨rfC, stk0, dm0, _, rfl, rfl,
              keccakLeakSafe_cons_off (by decide) <|
                keccakLeakSafe_cons_store (by decide) (by decide) (keccakLeakSafe_nil true),
              hlen0, ⟨hspCr, hs1Cr, rfl⟩, hdm0⟩)
    obtain ⟨c2, sh2, pcs2, hRb, hnt2, hnp2, hpc2, hsp2, hs12, him2, hstk2, hbuf2,
        hfif2, hev2, hfev2⟩ :=
      keccak_resetAndBranch_exec (isC1 := true) hlen0 hop hin hnt1 hnp1 hpc1
        ((hregs1 .sp (by decide)).trans hsp1) ((hregs1 .s1 (by decide)).trans hs11)
        hstk02 him1 (by rw [hstk1, hst1])
    have htr := (hClk.trans hSw).trans hRb
    simp only [List.append_nil] at htr
    have hEqA : applyCompZero stk0 = stkAfter := by simp [stkAfter, stk0, clkVal]
    exact ⟨c2, sh2, _, _, htr, hnt2, hnp2, hpc2, hsp2, hs12,
      by rw [hfif2, hfif1]; exact hempty, him2, by rw [hstk2, hEqA],
      by rw [← hEqA]; exact hbuf2, hev2.trans hev1, hfev2.trans hfev1⟩

/-! ## 4. Cached-Seed `PRF_η2` Absorb (`.Lprf_abs`: `kcPrfAbsPc` → `kcSqzStartPc`) -/

private theorem prfCached_seedLoop_ct {isC1 : Bool} {rem : Nat} (hrem : rem ≤ 4)
    {st : KeccakState} {rf : RegFile 32} {stk : List (BitVec 32)} {dm : Mem 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hstLen : st.length = 25) (hmasks : HasBiMasks rf) (hsp : rf.get .sp = kStkBase)
    (htp : rf.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + (4 - rem))))
    (ht1 : rf.get .t1 = kStkBase + BitVec.ofNat 32 (4 * (235 + 2 * (4 - rem))))
    (ht2 : rf.get .t2 = kStkBase + 972#32)
    (hbuf : HasBiBuf stk 8 (encodeCompState st))
    (hdm : dm =⋆ Eq (words32Mem kStkBase stk) ⋆
      Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R)
    (hcont : ∀ rf' stk' dm' Δ,
      KeccakLeakSafe isC1 Δ →
      (hbuf' : HasBiBuf stk' 8 (encodeCompState
        ((List.range rem).foldl (fun acc j =>
          xorLane acc ((4 - rem) + j)
            (stk.getD (235 + 2 * ((4 - rem) + j)) 0#32)
            (stk.getD (235 + 2 * ((4 - rem) + j) + 1) 0#32)) st))) →
      HasBiMasks rf' → rf'.get .sp = kStkBase → rf'.get .s1 = rf.get .s1 →
      rf'.get .tp = kStkBase + 48#32 →
      (∀ i (hi : i < 244), (i < 8 ∨ 58 ≤ i) →
        stk'[i]'(by rw [hbuf'.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := {} }, pcOf32 0x0094#32⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := {} },
        pcOf32 (if rem = 0 then 0x0094#32 else 0x0080#32)⟩, tr⟩ := by
  induction rem generalizing st rf stk dm tr with
  | zero =>
    simpa [List.range_zero] using
      hcont rf stk dm [] (keccakLeakSafe_nil isC1) hbuf hmasks hsp rfl htp (fun _ _ _ => rfl) hdm
  | succ r ih =>
    let idx := 4 - (r + 1)
    have hidxLt : idx < 4 := by dsimp only [idx]; omega
    have hlen : stk.length = 244 := hbuf.stkLen
    have hszH : 0x94 ≤ (kcHeadImg isC1).size := by
      cases isC1 <;> simp [kcHeadImg, c0HeadImg_size, c1HeadImg_size]
    have hfLw0 : fetchAtOff (kcHeadImg isC1) 0x80 = some (4, ⟨.LW .a0 ⟨.t1, .int64 0⟩⟩) := by
      cases isC1
      · exact fetchAtOff_c0Head 41 (by decide)
      · exact fetchAtOff_c1Head 40 (by decide)
    have hfLw1 : fetchAtOff (kcHeadImg isC1) 0x84 = some (4, ⟨.LW .a1 ⟨.t1, .int64 4⟩⟩) := by
      cases isC1
      · exact fetchAtOff_c0Head 42 (by decide)
      · exact fetchAtOff_c1Head 41 (by decide)
    have hfJal : fetchAtOff (kcHeadImg isC1) 0x88 =
        some (4, ⟨.JAL .ra (.int64 (if isC1 then 928 else 1068))⟩) := by
      cases isC1
      · exact fetchAtOff_c0Head 43 (by decide)
      · exact fetchAtOff_c1Head 42 (by decide)
    have hfTp : fetchAtOff (kcHeadImg isC1) 0x8c = some (2, ⟨.ADDI .tp .tp (.int64 4)⟩) := by
      cases isC1
      · exact fetchAtOff_c0Head 44 (by decide)
      · exact fetchAtOff_c1Head 43 (by decide)
    have hfT1 : fetchAtOff (kcHeadImg isC1) 0x8e = some (2, ⟨.ADDI .t1 .t1 (.int64 8)⟩) := by
      cases isC1
      · exact fetchAtOff_c0Head 45 (by decide)
      · exact fetchAtOff_c1Head 44 (by decide)
    have hfBne : fetchAtOff (kcHeadImg isC1) 0x90 =
        some (4, ⟨.BNE .t1 .t2 (.int64 (-16))⟩) := by
      cases isC1
      · exact fetchAtOff_c0Head 46 (by decide)
      · exact fetchAtOff_c1Head 45 (by decide)
    let w0 := stk[235 + 2 * idx]'(by rw [hlen]; omega)
    let w1 := stk[235 + 2 * idx + 1]'(by rw [hlen]; omega)
    let rfL1 := rf.set .a0 w0
    let rfL := rfL1.set .a1 w1
    let trL : LeakTrace 32 :=
      [.fetch 0x80#32 4, .load (kStkBase + BitVec.ofNat 32 (4 * (235 + 2 * idx))) .W32,
       .fetch 0x84#32 4, .load (kStkBase + BitVec.ofNat 32 (4 * (235 + 2 * idx + 1))) .W32]
    have hEL : evalAutoBlock (kcHeadImg isC1) 0#32 kStkBase (kcRoBase isC1)
        (fun i _ => match i with | 0 => .stk (235 + 2 * idx) | _ => .stk (235 + 2 * idx + 1))
        2 0 0x80 rf stk sharedRodataWords = some (0x88, rfL, stk, trL) := by
      have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
      have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
      have ht1' : rf.get .t1 = kStkBase + BitVec.ofNat 32 (4 * (235 + 2 * idx)) := ht1
      have ht1L1 : rfL1.get .t1 = kStkBase + BitVec.ofNat 32 (4 * (235 + 2 * idx)) :=
        (RegFile.get_set_of_ne rf (by decide) _).trans ht1'
      have ha1 : kStkBase + BitVec.ofNat 32 (4 * (235 + 2 * idx)) + 4#32 =
          kStkBase + BitVec.ofNat 32 (4 * (235 + 2 * idx + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [evalAutoBlock, show (0x80 : Nat) < (kcHeadImg isC1).size by omega,
        show (0x80 + 4 : Nat) < (kcHeadImg isC1).size by omega,
        show 235 + 2 * idx < 244 by omega, show 235 + 2 * idx + 1 < 244 by omega,
        hfLw0, hfLw1, stepFlatOp, MemExpr.eval, ConstExpr.interp!, hi0, hi4, ht1',
        show rf.set .a0 w0 = rfL1 from rfl, ht1L1, ha1, BitVec.add_zero, BitVec.zero_add,
        beq_self_eq_true, hlen, ↓reduceIte, ↓reduceDIte, List.cons_append, List.nil_append,
        rfL, w0, w1, trL]
    have hsfL : KeccakLeakSafe isC1 trL :=
      keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
      keccakLeakSafe_cons_other (by simp) (by simp) <|
      keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
      keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [show (0x0080#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x80 by decide]
    refine kc_evalAuto_head hlen hdm hEL fun dmL hdmL => ?_
    refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1) (by omega)
      hfJal (by cases isC1 <;> decide) ?_
    let rfJ := rfL.set .ra (0#32 + BitVec.ofNat 32 0x88 + 4#32)
    rw [show (0#32 + BitVec.ofNat 32 0x88 +
        (if isC1 then (928 : Int64) else 1068).toBitVec.setWidth 32 : BitVec 32) =
        kcCoreBase isC1 + 0x0c4#32 by cases isC1 <;> decide]
    have hmJ : HasBiMasks rfJ :=
      hasBiMasks_set (hasBiMasks_set (hasBiMasks_set hmasks (by decide) (by decide) (by decide)
        (by decide)) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    have htpJ : rfJ.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + idx)) :=
      (RegFile.get_set_of_ne rfL (by decide) _).trans
        ((RegFile.get_set_of_ne rfL1 (by decide) _).trans
          ((RegFile.get_set_of_ne rf (by decide) _).trans htp))
    have hraJ : rfJ.get .ra &&& ~~~1#32 = 0x008c#32 := by
      rw [RegFile.get_set_same rfL (by decide)]; decide
    have ha0J : rfJ.get .a0 = w0 :=
      (RegFile.get_set_of_ne rfL (by decide) _).trans
        ((RegFile.get_set_of_ne rfL1 (by decide) _).trans (RegFile.get_set_same rf (by decide) _))
    have ha1J : rfJ.get .a1 = w1 :=
      (RegFile.get_set_of_ne rfL (by decide) _).trans (RegFile.get_set_same rfL1 (by decide) _)
    refine kc_toBiXorTp_ct (lane := ⟨idx, by omega⟩) hmJ hlen htpJ (by rw [hraJ]; decide) hdmL
      fun dmX rfX ΔX hdmX hmX hpresX hsfX => ?_
    rw [hraJ]
    let stkX := (stk.set (8 + idx)
      (stk[8 + idx]'(by rw [hlen]; omega) ^^^ toBiEven (u64OfWords w0 w1))).set
      (33 + idx) (stk[33 + idx]'(by rw [hlen]; omega) ^^^ toBiOdd (u64OfWords w0 w1))
    have hdmX' : (dmX =⋆ Eq (words32Mem kStkBase stkX) ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) := by
      dsimp only [rfJ] at ha0J ha1J
      simpa only [ha0J, ha1J, stkX] using hdmX
    have hbufX : HasBiBuf stkX 8 (encodeCompState (xorLane st idx w0 w1)) :=
      hasBiBuf_xorLane hbuf hstLen ⟨idx, by omega⟩ w0 w1
    have htpX : rfX.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + idx)) :=
      (hpresX .tp (by decide) (by decide) (by decide) (by decide) (by decide)).trans htpJ
    have ht1X : rfX.get .t1 = kStkBase + BitVec.ofNat 32 (4 * (235 + 2 * idx)) :=
      (hpresX .t1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((RegFile.get_set_of_ne rfL (by decide) _).trans
          ((RegFile.get_set_of_ne rfL1 (by decide) _).trans
            ((RegFile.get_set_of_ne rf (by decide) _).trans ht1)))
    have ht2X : rfX.get .t2 = kStkBase + 972#32 :=
      (hpresX .t2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((RegFile.get_set_of_ne rfL (by decide) _).trans
          ((RegFile.get_set_of_ne rfL1 (by decide) _).trans
            ((RegFile.get_set_of_ne rf (by decide) _).trans ht2)))
    have hspX : rfX.get .sp = kStkBase :=
      (hpresX .sp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((RegFile.get_set_of_ne rfL (by decide) _).trans
          ((RegFile.get_set_of_ne rfL1 (by decide) _).trans
            ((RegFile.get_set_of_ne rf (by decide) _).trans hsp)))
    have hs1X : rfX.get .s1 = rf.get .s1 :=
      (hpresX .s1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((RegFile.get_set_of_ne rfL (by decide) _).trans
          ((RegFile.get_set_of_ne rfL1 (by decide) _).trans
            (RegFile.get_set_of_ne rf (by decide) _)))
    let rfN1 := rfX.set .tp (kStkBase + BitVec.ofNat 32 (4 * (8 + (4 - r))))
    let rfN := rfN1.set .t1 (kStkBase + BitVec.ofNat 32 (4 * (235 + 2 * (4 - r))))
    have hEN : evalAluBlock (kcHeadImg isC1) 0#32 2 0x8c rfX =
        some (0x90, rfN, [.fetch 0x8c#32 2, .fetch 0x8e#32 2]) := by
      have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
      have hi8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
      have haddTp : kStkBase + BitVec.ofNat 32 (4 * (8 + idx)) + 4#32 =
          kStkBase + BitVec.ofNat 32 (4 * (8 + (4 - r))) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have haddT1 : kStkBase + BitVec.ofNat 32 (4 * (235 + 2 * idx)) + 8#32 =
          kStkBase + BitVec.ofNat 32 (4 * (235 + 2 * (4 - r))) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have ht1N1 : rfN1.get .t1 = kStkBase + BitVec.ofNat 32 (4 * (235 + 2 * idx)) :=
        (RegFile.get_set_of_ne rfX (by decide) _).trans ht1X
      simp only [evalAluBlock, show (0x8c : Nat) < (kcHeadImg isC1).size by omega,
        show (0x8c + 2 : Nat) < (kcHeadImg isC1).size by omega, ↓reduceIte, hfTp, hfT1,
        stepFlatOp, ConstExpr.interp!, hi4, hi8, htpX, haddTp,
        show rfX.set .tp (kStkBase + BitVec.ofNat 32 (4 * (8 + (4 - r)))) = rfN1 from rfl,
        ht1N1, haddT1, BitVec.zero_add, List.cons_append, List.nil_append, rfN]
    rw [show (0x008c#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x8c by decide]
    refine kc_evalAlu_head hEN ?_
    refine kc_bne_head (by omega) hfBne (fun _ => by decide) ?_
    dsimp only
    have hcond : (rfN.get .t1 != rfN.get .t2) = !(r == 0) := by
      rw [RegFile.get_set_same rfN1 (by decide),
        (RegFile.get_set_of_ne rfN1 (by decide) _).trans
          ((RegFile.get_set_of_ne rfX (by decide) _).trans ht2X)]
      cases r with
      | zero => decide
      | succ r' =>
        rw [show (r' + 1 == 0) = false from rfl, Bool.not_false, bne_iff_ne]
        intro h; have hn := congrArg BitVec.toNat h
        simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
    have hpcR : (if (!(r == 0)) = true then
        0#32 + BitVec.ofNat 32 0x90 + (-16 : Int64).toBitVec.setWidth 32
        else 0#32 + BitVec.ofNat 32 0x90 + 4#32) =
        if r = 0 then 0x0094#32 else 0x0080#32 := by
      cases r <;> simp <;> decide
    rw [hcond, hpcR]
    have hmN : HasBiMasks rfN :=
      hasBiMasks_set (hasBiMasks_set hmX (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    have hpresStkX : ∀ i (hi : i < 244), (i < 8 ∨ 58 ≤ i) →
        stkX[i]'(by rw [hbufX.stkLen]; exact hi) = stk[i]'(by rw [hlen]; exact hi) := by
      intro i hi hout; dsimp only [stkX]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    have hsafeStep : KeccakLeakSafe isC1
        (trL ++ [.fetch (0#32 + BitVec.ofNat 32 0x88) 4, .jump] ++ ΔX ++
          [.fetch 0x8c#32 2, .fetch 0x8e#32 2] ++
          [.fetch (0#32 + BitVec.ofNat 32 0x90) 4, .branch (!(r == 0))]) :=
      keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
        (keccakLeakSafe_append hsfL
          (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
            keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
        hsfX)
        (keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_off (by cases isC1 <;> decide) (keccakLeakSafe_nil isC1)))
        (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1))
    refine ih (by omega) (by rw [xorLane_length, hstLen]) hmN
      ((RegFile.get_set_of_ne rfN1 (by decide) _).trans
        ((RegFile.get_set_of_ne rfX (by decide) _).trans hspX))
      ((RegFile.get_set_of_ne rfN1 (by decide) _).trans (RegFile.get_set_same rfX (by decide) _))
      (RegFile.get_set_same rfN1 (by decide) _)
      ((RegFile.get_set_of_ne rfN1 (by decide) _).trans
        ((RegFile.get_set_of_ne rfX (by decide) _).trans ht2X))
      hbufX hdmX' fun rf' stk' dm' Δ' hsf' hbuf' hm' hsp' hs1' htp' hpres' hdm' => ?_
    have hfold :
        (List.range r).foldl (fun acc j =>
          xorLane acc (4 - r + j) (stkX.getD (235 + 2 * (4 - r + j)) 0#32)
            (stkX.getD (235 + 2 * (4 - r + j) + 1) 0#32)) (xorLane st idx w0 w1) =
        (List.range (r + 1)).foldl (fun acc j =>
          xorLane acc (idx + j) (stk.getD (235 + 2 * (idx + j)) 0#32)
            (stk.getD (235 + 2 * (idx + j) + 1) 0#32)) st := by
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      simp only [Nat.add_zero]
      have hw0D : stk.getD (235 + 2 * idx) 0#32 = w0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; omega),
          Option.getD_some]
      have hw1D : stk.getD (235 + 2 * idx + 1) 0#32 = w1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; omega),
          Option.getD_some]
      rw [hw0D, hw1D]
      have hgD : ∀ m (hm : 58 ≤ m) (hmlt : m < 244), stkX.getD m 0#32 = stk.getD m 0#32 := by
        intro m hm hmlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hbufX.stkLen]; exact hmlt),
          Option.getD_some, hpresStkX m hmlt (Or.inr hm), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hlen]; exact hmlt), Option.getD_some]
      have hfoldEq : ∀ (xs : List Nat) (acc : KeccakState), (∀ j ∈ xs, j < r) →
          xs.foldl (fun a j => xorLane a (4 - r + j) (stkX.getD (235 + 2 * (4 - r + j)) 0#32)
            (stkX.getD (235 + 2 * (4 - r + j) + 1) 0#32)) acc =
          xs.foldl (fun a j => xorLane a (idx + (j + 1)) (stk.getD (235 + 2 * (idx + (j + 1))) 0#32)
            (stk.getD (235 + 2 * (idx + (j + 1)) + 1) 0#32)) acc := by
        intro xs
        induction xs with
        | nil => intro _ _; rfl
        | cons j tl iht =>
          intro acc hall
          have hjLt : j < r := hall j (List.mem_cons_self ..)
          have he1 : 4 - r + j = idx + (j + 1) := by dsimp only [idx]; omega
          have hm1 : 235 + 2 * (idx + (j + 1)) < 244 := by dsimp only [idx]; omega
          have hm2 : 235 + 2 * (idx + (j + 1)) + 1 < 244 := by dsimp only [idx]; omega
          simp only [List.foldl_cons, he1, hgD _ (by omega) hm1, hgD _ (by omega) hm2]
          exact iht _ fun x hx => hall x (List.mem_cons_of_mem _ hx)
      exact hfoldEq (List.range r) _ fun j hj => List.mem_range.mp hj
    rw [hfold] at hbuf'
    have hhs1 : rf'.get .s1 = rf.get .s1 :=
      hs1'.trans ((RegFile.get_set_of_ne rfN1 (by decide) _).trans
        ((RegFile.get_set_of_ne rfX (by decide) _).trans hs1X))
    have htrEq : tr ++ trL ++ [.fetch (0#32 + BitVec.ofNat 32 0x88) 4, .jump] ++ ΔX ++
        [.fetch 0x8c#32 2, .fetch 0x8e#32 2] ++
        [.fetch (0#32 + BitVec.ofNat 32 0x90) 4, .branch (!(r == 0))] ++ Δ' =
        tr ++ (trL ++ [.fetch (0#32 + BitVec.ofNat 32 0x88) 4, .jump] ++ ΔX ++
          [.fetch 0x8c#32 2, .fetch 0x8e#32 2] ++
          [.fetch (0#32 + BitVec.ofNat 32 0x90) 4, .branch (!(r == 0))] ++ Δ') := by
      simp [List.append_assoc]
    rw [htrEq]
    exact hcont rf' stk' dm' _ (keccakLeakSafe_append hsafeStep hsf') hbuf' hm' hsp' hhs1 htp'
      (fun i hi hout => (hpres' i hi hout).trans (hpresStkX i hi hout)) hdm'

private theorem prfCached_tail_ct {isC1 : Bool} {st4 : KeccakState} {rf4 : RegFile 32}
    {stk4 : List (BitVec 32)} {dm4 : Mem 32} {R : Mem 32 → Prop} {tr4 : LeakTrace 32}
    {inLen : Nat} {post : MachineStateCT 32 → Prop}
    (hst4 : st4.length = 25) (hm4 : HasBiMasks rf4) (hsp4 : rf4.get .sp = kStkBase)
    (hs14 : rf4.get .s1 = BitVec.ofNat 32 inLen) (htp4 : rf4.get .tp = kStkBase + 48#32)
    (hbuf4 : HasBiBuf stk4 8 (encodeCompState st4))
    (hdm4 : dm4 =⋆ Eq (words32Mem kStkBase stk4) ⋆
      Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R)
    (hcont : ∀ rfF stkF dmF ΔF,
      KeccakLeakSafe isC1 ΔF →
      (hbufF : HasBiBuf stkF 8 (encodeCompState
        (xorHighPad (xorLane st4 4 (BitVec.ofNat 32 (UInt8.ofNat (inLen % 256)).toNat ||| 0x1f00#32)
          0#32) 17))) →
      rfF.get .sp = kStkBase →
      (∀ i (hi : i < 244), (i < 8 ∨ 58 ≤ i) →
        stkF[i]'(by rw [hbufF.stkLen]; exact hi) = stk4[i]'(by rw [hbuf4.stkLen]; exact hi)) →
      (dmF =⋆ Eq (words32Mem kStkBase stkF) ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
        ⟨⟨{ regs := rfF, dmem := dmF, csrs := {} }, pcOf32 (kcSqzStartPc isC1)⟩, tr4 ++ ΔF⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨{ regs := rf4, dmem := dm4, csrs := {} }, pcOf32 0x0094#32⟩, tr4⟩ := by
  let nonce := UInt8.ofNat (inLen % 256)
  have hszH : 0xb4 ≤ (kcHeadImg isC1).size := by
    cases isC1 <;> simp [kcHeadImg, c0HeadImg_size, c1HeadImg_size]
  have hf47 : fetchAtOff (kcHeadImg isC1) 0x94 = some (4, ⟨.ANDI .a0 .s1 (.int64 255)⟩) := by
    cases isC1
    · exact fetchAtOff_c0Head 47 (by decide)
    · exact fetchAtOff_c1Head 46 (by decide)
  have hf48 : fetchAtOff (kcHeadImg isC1) 0x98 = some (4, ⟨.LUI .a5 (.int64 2)⟩) := by
    cases isC1
    · exact fetchAtOff_c0Head 48 (by decide)
    · exact fetchAtOff_c1Head 47 (by decide)
  have hf49 : fetchAtOff (kcHeadImg isC1) 0x9c = some (4, ⟨.ADDI .a5 .a5 (.int64 (-256))⟩) := by
    cases isC1
    · exact fetchAtOff_c0Head 49 (by decide)
    · exact fetchAtOff_c1Head 48 (by decide)
  have hf50 : fetchAtOff (kcHeadImg isC1) 0xa0 = some (2, ⟨.ADDI .a1 .x0 (.int64 0)⟩) := by
    cases isC1
    · exact fetchAtOff_c0Head 50 (by decide)
    · exact fetchAtOff_c1Head 49 (by decide)
  have hf51 : fetchAtOff (kcHeadImg isC1) 0xa2 = some (2, ⟨.OR .a0 .a0 .a5⟩) := by
    cases isC1
    · exact fetchAtOff_c0Head 51 (by decide)
    · exact fetchAtOff_c1Head 50 (by decide)
  have hf52 : fetchAtOff (kcHeadImg isC1) 0xa4 =
      some (2, ⟨.JAL .ra (.int64 (if isC1 then 900 else 1040))⟩) := by
    cases isC1
    · exact fetchAtOff_c0Head 52 (by decide)
    · exact fetchAtOff_c1Head 51 (by decide)
  have hnonceAnd : BitVec.ofNat 32 inLen &&& 255#32 = BitVec.ofNat 32 nonce.toNat := by
    apply BitVec.eq_of_toNat_eq
    have h255 : (255#32 : BitVec 32).toNat = 2 ^ 8 - 1 := by decide
    simp only [nonce, UInt8.toNat_ofNat', BitVec.toNat_and, h255, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat]
    have hmod : (inLen % 2 ^ 32) % 2 ^ 8 = inLen % 256 := by
      have hdiv : 2 ^ 8 ∣ 2 ^ 32 := ⟨2 ^ 24, by decide⟩
      rw [Nat.mod_mod_of_dvd _ hdiv]
    rw [hmod]; omega
  let rfP1 := rf4.set .a0 (BitVec.ofNat 32 nonce.toNat)
  let rfP2 := rfP1.set .a5 (2#32 <<< 12)
  let rfP3 := rfP2.set .a5 0x1f00#32
  let rfP4 := rfP3.set .a1 0#32
  let rfP5 := rfP4.set .a0 (BitVec.ofNat 32 nonce.toNat ||| 0x1f00#32)
  let trP : LeakTrace 32 :=
    [.fetch 0x94#32 4, .fetch 0x98#32 4, .fetch 0x9c#32 4, .fetch 0xa0#32 2, .fetch 0xa2#32 2]
  have hEP : evalAluBlock (kcHeadImg isC1) 0#32 5 0x94 rf4 = some (0xa4, rfP5, trP) := by
    have hi255 : (255 : Int64).toBitVec.setWidth 32 = 255#32 := by decide
    have hi2 : (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
    have him256 : (-256 : Int64).toBitVec.setWidth 32 = (-256#32 : BitVec 32) := by decide
    have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h1f00 : (2#32 <<< 12) + (-256#32 : BitVec 32) = 0x1f00#32 := by decide
    have ha5P2 : rfP2.get .a5 = 2#32 <<< 12 := RegFile.get_set_same rfP1 (by decide) _
    have ha0P4 : rfP4.get .a0 = BitVec.ofNat 32 nonce.toNat :=
      (RegFile.get_set_of_ne rfP3 (by decide) _).trans
        ((RegFile.get_set_of_ne rfP2 (by decide) _).trans
          ((RegFile.get_set_of_ne rfP1 (by decide) _).trans (RegFile.get_set_same rf4 (by decide)
            _)))
    have ha5P4 : rfP4.get .a5 = 0x1f00#32 :=
      (RegFile.get_set_of_ne rfP3 (by decide) _).trans (RegFile.get_set_same rfP2 (by decide) _)
    simp only [evalAluBlock, show (0x94 : Nat) < (kcHeadImg isC1).size by omega,
      show (0x94 + 4 : Nat) < (kcHeadImg isC1).size by omega,
      show (0x94 + 4 + 4 : Nat) < (kcHeadImg isC1).size by omega,
      show (0x94 + 4 + 4 + 4 : Nat) < (kcHeadImg isC1).size by omega,
      show (0x94 + 4 + 4 + 4 + 2 : Nat) < (kcHeadImg isC1).size by omega, ↓reduceIte,
      hf47, hf48, hf49, hf50, hf51, stepFlatOp, ConstExpr.interp!, hi255, hi2, him256, hi0,
      hs14, hnonceAnd, show rf4.set .a0 (BitVec.ofNat 32 nonce.toNat) = rfP1 from rfl,
      show rfP1.set .a5 (2#32 <<< 12) = rfP2 from rfl, ha5P2, h1f00,
      show rfP2.set .a5 0x1f00#32 = rfP3 from rfl, RegFile.get_x0, BitVec.zero_add,
      show rfP3.set .a1 0#32 = rfP4 from rfl, ha0P4, ha5P4, List.cons_append, List.nil_append,
      rfP5, trP]
  rw [show (0x0094#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x94 by decide]
  refine kc_evalAlu_head hEP ?_
  refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1) (by omega)
    hf52 (by cases isC1 <;> decide) ?_
  let rfJ4 := rfP5.set .ra (0#32 + BitVec.ofNat 32 0xa4 + 2#32)
  rw [show (0#32 + BitVec.ofNat 32 0xa4 +
      (if isC1 then (900 : Int64) else 1040).toBitVec.setWidth 32 : BitVec 32) =
      kcCoreBase isC1 + 0x0c4#32 by cases isC1 <;> decide]
  have hmJ4 : HasBiMasks rfJ4 :=
    hasBiMasks_set (hasBiMasks_set (hasBiMasks_set (hasBiMasks_set (hasBiMasks_set (hasBiMasks_set
      hm4 (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  have htpJ4 : rfJ4.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + 4)) := by
    dsimp only [rfJ4, rfP5, rfP4, rfP3, rfP2, rfP1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]
    exact htp4
  have hspJ4 : rfJ4.get .sp = kStkBase := by
    dsimp only [rfJ4, rfP5, rfP4, rfP3, rfP2, rfP1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]
    exact hsp4
  have hraJ4 : rfJ4.get .ra &&& ~~~1#32 = 0x00a6#32 := by
    rw [RegFile.get_set_same rfP5 (by decide)]; decide
  have ha0J4 : rfJ4.get .a0 = BitVec.ofNat 32 nonce.toNat ||| 0x1f00#32 :=
    (RegFile.get_set_of_ne rfP5 (by decide) _).trans (RegFile.get_set_same rfP4 (by decide) _)
  have ha1J4 : rfJ4.get .a1 = 0#32 :=
    (RegFile.get_set_of_ne rfP5 (by decide) _).trans
      ((RegFile.get_set_of_ne rfP4 (by decide) _).trans (RegFile.get_set_same rfP3 (by decide) _))
  refine kc_toBiXorTp_ct (lane := ⟨4, by decide⟩) hmJ4 hbuf4.stkLen htpJ4 (by rw [hraJ4]; decide)
    hdm4 fun dm5 rf5 Δ5 hdm5 _ hpres5 hsf5 => ?_
  rw [hraJ4]
  let stk5 := (stk4.set 12
    (stk4[12]'(by rw [hbuf4.stkLen]; decide) ^^^
      toBiEven (u64OfWords (BitVec.ofNat 32 nonce.toNat ||| 0x1f00#32) 0#32))).set
    37 (stk4[37]'(by rw [hbuf4.stkLen]; decide) ^^^
      toBiOdd (u64OfWords (BitVec.ofNat 32 nonce.toNat ||| 0x1f00#32) 0#32))
  have hdm5' : (dm5 =⋆ Eq (words32Mem kStkBase stk5) ⋆
      Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) := by
    dsimp only [rfJ4] at ha0J4 ha1J4
    simpa only [ha0J4, ha1J4, stk5] using hdm5
  have hbuf5 : HasBiBuf stk5 8
      (encodeCompState (xorLane st4 4 (BitVec.ofNat 32 nonce.toNat ||| 0x1f00#32) 0#32)) :=
    hasBiBuf_xorLane hbuf4 hst4 ⟨4, by decide⟩ _ 0#32
  have hsp5 : rf5.get .sp = kStkBase :=
    (hpres5 .sp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hspJ4
  have hf53 : fetchAtOff (kcHeadImg isC1) 0xa6 = some (2, ⟨.LW .a5 ⟨.sp, .int64 196⟩⟩) := by
    cases isC1
    · exact fetchAtOff_c0Head 53 (by decide)
    · exact fetchAtOff_c1Head 52 (by decide)
  have hf54 : fetchAtOff (kcHeadImg isC1) 0xa8 = some (4, ⟨.LUI .t0 (.int64 524288)⟩) := by
    cases isC1
    · exact fetchAtOff_c0Head 54 (by decide)
    · exact fetchAtOff_c1Head 53 (by decide)
  have hf55 : fetchAtOff (kcHeadImg isC1) 0xac = some (4, ⟨.XOR .a5 .a5 .t0⟩) := by
    cases isC1
    · exact fetchAtOff_c0Head 55 (by decide)
    · exact fetchAtOff_c1Head 54 (by decide)
  have hf56 : fetchAtOff (kcHeadImg isC1) 0xb0 = some (2, ⟨.SW .a5 ⟨.sp, .int64 196⟩⟩) := by
    cases isC1
    · exact fetchAtOff_c0Head 56 (by decide)
    · exact fetchAtOff_c1Head 55 (by decide)
  have hf57 : fetchAtOff (kcHeadImg isC1) 0xb2 =
      some (2, ⟨.JAL .x0 (.int64 (if isC1 then 138 else 154))⟩) := by
    cases isC1
    · exact fetchAtOff_c0Head 57 (by decide)
    · exact fetchAtOff_c1Head 56 (by decide)
  let w49 := stk5[49]'(by rw [hbuf5.stkLen]; decide)
  let rfF1 := rf5.set .a5 w49
  let rfF2 := rfF1.set .t0 0x80000000#32
  let rfF := rfF2.set .a5 (w49 ^^^ 0x80000000#32)
  let stkF := stk5.set 49 (w49 ^^^ 0x80000000#32)
  let trF : LeakTrace 32 :=
    [.fetch 0xa6#32 2, .load (kStkBase + 196#32) .W32, .fetch 0xa8#32 4,
     .fetch 0xac#32 4, .fetch 0xb0#32 2, .store (kStkBase + 196#32) .W32]
  have hEF : evalAutoBlock (kcHeadImg isC1) 0#32 kStkBase (kcRoBase isC1)
      (fun i _ => match i with | 0 => .stk 49 | 3 => .stk 49 | _ => .none) 4 0 0xa6
      rf5 stk5 sharedRodataWords = some (0xb2, rfF, stkF, trF) := by
    have hi196 : (196 : Int64).toBitVec.setWidth 32 = 196#32 := by decide
    have hiLui : (524288 : Int64).toBitVec.setWidth 32 <<< 12 = 0x80000000#32 := by decide
    have ha196 : (kStkBase + 196#32 == kStkBase + BitVec.ofNat 32 (4 * 49)) = true := by decide
    have ha5F2 : rfF2.get .a5 = w49 :=
      (RegFile.get_set_of_ne rfF1 (by decide) _).trans (RegFile.get_set_same rf5 (by decide) _)
    have ht0F2 : rfF2.get .t0 = 0x80000000#32 := RegFile.get_set_same rfF1 (by decide) _
    have hspF : rfF.get .sp = kStkBase :=
      (RegFile.get_set_of_ne rfF2 (by decide) _).trans
        ((RegFile.get_set_of_ne rfF1 (by decide) _).trans
          ((RegFile.get_set_of_ne rf5 (by decide) _).trans hsp5))
    have ha5F : rfF.get .a5 = w49 ^^^ 0x80000000#32 := RegFile.get_set_same rfF2 (by decide) _
    simp only [evalAutoBlock, show (0xa6 : Nat) < (kcHeadImg isC1).size by omega,
      show (0xa6 + 2 : Nat) < (kcHeadImg isC1).size by omega,
      show (0xa6 + 2 + 4 : Nat) < (kcHeadImg isC1).size by omega,
      show (0xa6 + 2 + 4 + 4 : Nat) < (kcHeadImg isC1).size by omega,
      show (49 : Nat) < 244 by decide, hf53, hf54, hf55, hf56, stepFlatOp, MemExpr.eval,
      ConstExpr.interp!, hi196, hiLui, hsp5, ha196, hbuf5.stkLen,
      show rf5.set .a5 w49 = rfF1 from rfl, show rfF1.set .t0 0x80000000#32 = rfF2 from rfl,
      ha5F2, ht0F2, show rfF2.set .a5 (w49 ^^^ 0x80000000#32) = rfF from rfl, hspF, ha5F,
      BitVec.zero_add, ↓reduceIte, ↓reduceDIte, List.cons_append, List.nil_append, w49, stkF, trF]
  rw [show (0x00a6#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0xa6 by decide]
  refine kc_evalAuto_head hbuf5.stkLen hdm5' hEF fun dmF hdmF => ?_
  refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1) (by omega)
    hf57 (by cases isC1 <;> decide) ?_
  rw [RegFile.set_x0, show (0#32 + BitVec.ofNat 32 0xb2 +
      (if isC1 then (138 : Int64) else 154).toBitVec.setWidth 32 : BitVec 32) =
      kcSqzStartPc isC1 by cases isC1 <;> decide]
  have hbufF : HasBiBuf stkF 8 (encodeCompState
      (xorHighPad (xorLane st4 4 (BitVec.ofNat 32 nonce.toNat ||| 0x1f00#32) 0#32) 17)) :=
    hasBiBuf_xorHighPad (rateLanes := 17) hbuf5 (by rw [xorLane_length, hst4]) (by decide)
      (by decide)
  have hsfAll : KeccakLeakSafe isC1
      (trP ++ [.fetch (0#32 + BitVec.ofNat 32 0xa4) 2, .jump] ++ Δ5 ++ trF ++
        [.fetch (0#32 + BitVec.ofNat 32 0xb2) 2, .jump]) :=
    keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
      (keccakLeakSafe_append
        (keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
         keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
         keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
         keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
         keccakLeakSafe_cons_off (by cases isC1 <;> decide) (keccakLeakSafe_nil isC1))
        (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
      hsf5)
      (keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
       keccakLeakSafe_cons_other (by simp) (by simp) <|
       keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
       keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
       keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
       keccakLeakSafe_cons_store (by decide) (by decide) (keccakLeakSafe_nil isC1)))
      (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
        keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1))
  have htrEq : tr4 ++ trP ++ [.fetch (0#32 + BitVec.ofNat 32 0xa4) 2, .jump] ++ Δ5 ++ trF ++
      [.fetch (0#32 + BitVec.ofNat 32 0xb2) 2, .jump] =
      tr4 ++ (trP ++ [.fetch (0#32 + BitVec.ofNat 32 0xa4) 2, .jump] ++ Δ5 ++ trF ++
        [.fetch (0#32 + BitVec.ofNat 32 0xb2) 2, .jump]) := by simp [List.append_assoc]
  rw [htrEq]
  exact hcont rfF stkF dmF _ hsfAll hbufF
    ((RegFile.get_set_of_ne rfF2 (by decide) _).trans
      ((RegFile.get_set_of_ne rfF1 (by decide) _).trans
        ((RegFile.get_set_of_ne rf5 (by decide) _).trans hsp5)))
    (fun i hi hout => by
      dsimp only [stkF, stk5]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega)])
    hdmF

/-- Execute `.Lprf_abs` (`kcPrfAbsPc isC1` → `kcSqzStartPc isC1`) on Core 0 or Core 1:
absorbs cached `K_SEED_BUF` (`stk[235..242]`) + `nonce = inLen % 256` + `0x1f` + high pad `0x80`
into `keccakZeroState`, producing exact `encodeCompState (bioPrfCachedState seedWords nonce)`. -/
theorem keccak_prfCached_exec {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk seedWords : List (BitVec 32)} {inLen : Nat}
    (hseedLen : seedWords.length = 8) (hnt : core₀.trapped = false)
    (hnp : core₀.pendingWb = none) (hpc : core₀.pc = kcPrfAbsPc isC1)
    (hsp : core₀.regs.get .sp = kStkBase)
    (hs1 : core₀.regs.get .s1 = BitVec.ofNat 32 inLen)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk)
    (hbuf : HasBiBuf stk 8 (encodeCompState keccakZeroState))
    (hseed : ∀ j (hj : j < 8), stk[235 + j]'(by rw [hbuf.stkLen]; omega) =
      seedWords[j]'(by rw [hseedLen]; exact hj)) :
    let nonce := UInt8.ofNat (inLen % 256)
    ∃ core₁ sh₁ stk' pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = kcSqzStartPc isC1 ∧
      core₁.regs.get .sp = kStkBase ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
      ∃ hbuf' : HasBiBuf stk' 8 (encodeCompState (bioPrfCachedState seedWords nonce)),
        (∀ i (hi : i < 244), (i < 8 ∨ 58 ≤ i) →
          stk'[i]'(by rw [hbuf'.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  intro nonce
  have hlen : stk.length = 244 := hbuf.stkLen
  let rf0 := core₀.toScratchRegFile
  have hsp0 : rf0.get .sp = kStkBase := (core₀.toScratchRegFile_get_lt16 (by decide)).trans hsp
  have hs10 : rf0.get .s1 = BitVec.ofNat 32 inLen :=
    (core₀.toScratchRegFile_get_lt16 (by decide)).trans hs1
  have hszH : 0xb4 ≤ (kcHeadImg isC1).size := by
    cases isC1 <;> simp [kcHeadImg, c0HeadImg_size, c1HeadImg_size]
  obtain ⟨c1, sh1, rf1, stk1, pcs, hStr, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
      ⟨hsp1, hbuf1, hpres1⟩, hfif1, hev1, hfev1⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := kcSqzStartPc isC1)
      (Post := fun rf' stk' =>
        rf'.get .sp = kStkBase ∧
        HasBiBuf stk' 8 (encodeCompState (bioPrfCachedState seedWords nonce)) ∧
        ∀ i (hi : i < 244), (i < 8 ∨ 58 ≤ i) →
          stk'.getD i 0#32 = stk[i]'(by rw [hlen]; exact hi))
      hlen (by cases isC1 <;> decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        have hfJal0 : fetchAtOff (kcHeadImg isC1) (if isC1 then 0x6c else 0x70) =
            some (4, ⟨.JAL .ra (.int64 (if isC1 then 760 else 896))⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 37 (by decide)
          · exact fetchAtOff_c1Head 35 (by decide)
        rw [show kcPrfAbsPc isC1 = 0#32 + BitVec.ofNat 32 (if isC1 then 0x6c else 0x70) by
          cases isC1 <;> decide]
        refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1)
          (by cases isC1 <;> simp [kcHeadImg, c0HeadImg_size, c1HeadImg_size]) hfJal0
          (by cases isC1 <;> decide) ?_
        let rfJ0 := rf0.set .ra (0#32 + BitVec.ofNat 32 (if isC1 then 0x6c else 0x70) + 4#32)
        rw [show (0#32 + BitVec.ofNat 32 (if isC1 then 0x6c else 0x70) +
            (if isC1 then (760 : Int64) else 896).toBitVec.setWidth 32 : BitVec 32) =
            kcCoreBase isC1 + 0x000#32 by cases isC1 <;> decide]
        refine kc_loadBiMasks_ct hlen
          (by rw [RegFile.get_set_same rf0 (by decide)]; cases isC1 <;> decide) hdm
          fun dmM rfM ΔM hdmM hmM hpresM hsfM => ?_
        have hretM : rfJ0.get .ra &&& ~~~1#32 = if isC1 then 0x0070#32 else 0x0074#32 := by
          rw [RegFile.get_set_same rf0 (by decide)]; cases isC1 <;> decide
        rw [hretM]
        have hspM : rfM.get .sp = kStkBase :=
          (hpresM .sp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((RegFile.get_set_of_ne rf0 (by decide) _).trans hsp0)
        have hs1M : rfM.get .s1 = BitVec.ofNat 32 inLen :=
          (hpresM .s1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((RegFile.get_set_of_ne rf0 (by decide) _).trans hs10)
        have hfTp0 : fetchAtOff (kcHeadImg isC1) 0x74 = some (4, ⟨.ADDI .tp .sp (.int64 32)⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 38 (by decide)
          · exact fetchAtOff_c1Head 37 (by decide)
        have hfT10 : fetchAtOff (kcHeadImg isC1) 0x78 = some (4, ⟨.ADDI .t1 .sp (.int64 940)⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 39 (by decide)
          · exact fetchAtOff_c1Head 38 (by decide)
        have hfT20 : fetchAtOff (kcHeadImg isC1) 0x7c = some (4, ⟨.ADDI .t2 .sp (.int64 972)⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 40 (by decide)
          · exact fetchAtOff_c1Head 39 (by decide)
        let rfS1 := rfM.set .tp (kStkBase + 32#32)
        let rfS2 := rfS1.set .t1 (kStkBase + 940#32)
        let rfS := rfS2.set .t2 (kStkBase + 972#32)
        have hES : evalAluBlock (kcHeadImg isC1) 0#32 3 0x74 rfM =
            some (0x80, rfS, [.fetch 0x74#32 4, .fetch 0x78#32 4, .fetch 0x7c#32 4]) := by
          have hi32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
          have hi940 : (940 : Int64).toBitVec.setWidth 32 = 940#32 := by decide
          have hi972 : (972 : Int64).toBitVec.setWidth 32 = 972#32 := by decide
          have hspS1 : rfS1.get .sp = kStkBase :=
            (RegFile.get_set_of_ne rfM (by decide) _).trans hspM
          have hspS2 : rfS2.get .sp = kStkBase :=
            (RegFile.get_set_of_ne rfS1 (by decide) _).trans hspS1
          simp only [evalAluBlock, show (0x74 : Nat) < (kcHeadImg isC1).size by omega,
            show (0x74 + 4 : Nat) < (kcHeadImg isC1).size by omega,
            show (0x74 + 4 + 4 : Nat) < (kcHeadImg isC1).size by omega, ↓reduceIte,
            hfTp0, hfT10, hfT20, stepFlatOp, ConstExpr.interp!, hi32, hi940, hi972, hspM,
            show rfM.set .tp (kStkBase + 32#32) = rfS1 from rfl, hspS1,
            show rfS1.set .t1 (kStkBase + 940#32) = rfS2 from rfl, hspS2,
            BitVec.zero_add, List.cons_append, List.nil_append, rfS]
        have hAfterSetup : ∀ trS, KeccakLeakSafe isC1 trS →
            Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32)
              (fun st => ∃ regs' stk' dm' Δ,
                st.ms = ⟨{ regs := regs', dmem := dm', csrs := {} }, pcOf32 (kcSqzStartPc isC1)⟩ ∧
                st.leak = Δ ∧ KeccakLeakSafe isC1 Δ ∧ stk'.length = 244 ∧
                (regs'.get .sp = kStkBase ∧
                  HasBiBuf stk' 8 (encodeCompState (bioPrfCachedState seedWords nonce)) ∧
                  ∀ i (hi : i < 244), (i < 8 ∨ 58 ≤ i) →
                    stk'.getD i 0#32 = stk[i]'(by rw [hlen]; exact hi)) ∧
                (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
                  Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R))
              ⟨⟨{ regs := rfS, dmem := dmM, csrs := {} }, pcOf32 0x0080#32⟩, trS⟩ := by
          intro trS hsfS
          have hmS : HasBiMasks rfS :=
            hasBiMasks_set (hasBiMasks_set (hasBiMasks_set hmM (by decide) (by decide) (by decide)
              (by decide)) (by decide) (by decide) (by decide) (by decide))
              (by decide) (by decide) (by decide) (by decide)
          refine prfCached_seedLoop_ct (isC1 := isC1) (rem := 4) (by decide) rfl hmS
            ((RegFile.get_set_of_ne rfS2 (by decide) _).trans
              ((RegFile.get_set_of_ne rfS1 (by decide) _).trans
                ((RegFile.get_set_of_ne rfM (by decide) _).trans hspM)))
            ((RegFile.get_set_of_ne rfS2 (by decide) _).trans
              ((RegFile.get_set_of_ne rfS1 (by decide) _).trans
                (RegFile.get_set_same rfM (by decide) _)))
            ((RegFile.get_set_of_ne rfS2 (by decide) _).trans
              (RegFile.get_set_same rfS1 (by decide) _))
            (RegFile.get_set_same rfS2 (by decide) _)
            hbuf hdmM fun rf4 stk4 dm4 Δ4 hsf4 hbuf4 hm4 hsp4 hs14 htp4 hpres4 hdm4 => ?_
          have hst4Eq : (List.range 4).foldl (fun acc j =>
              xorLane acc (0 + j) (stk.getD (235 + 2 * (0 + j)) 0#32)
                (stk.getD (235 + 2 * (0 + j) + 1) 0#32)) keccakZeroState =
              let s0 := xorLane keccakZeroState 0 (seedWords.getD 0 0#32) (seedWords.getD 1 0#32)
              let s1 := xorLane s0 1 (seedWords.getD 2 0#32) (seedWords.getD 3 0#32)
              let s2 := xorLane s1 2 (seedWords.getD 4 0#32) (seedWords.getD 5 0#32)
              xorLane s2 3 (seedWords.getD 6 0#32) (seedWords.getD 7 0#32) := by
            have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
            rw [hr4]; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
            have hg : ∀ j (hj : j < 8), stk.getD (235 + j) 0#32 = seedWords.getD j 0#32 := by
              intro j hj
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; omega),
                Option.getD_some, hseed j hj, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [hseedLen]; exact hj), Option.getD_some]
            simp only [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
              hg 4 (by decide), hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]
          have hbuf4' : HasBiBuf stk4 8 (encodeCompState
              (let s0 := xorLane keccakZeroState 0 (seedWords.getD 0 0#32) (seedWords.getD 1 0#32)
               let s1 := xorLane s0 1 (seedWords.getD 2 0#32) (seedWords.getD 3 0#32)
               let s2 := xorLane s1 2 (seedWords.getD 4 0#32) (seedWords.getD 5 0#32)
               xorLane s2 3 (seedWords.getD 6 0#32) (seedWords.getD 7 0#32))) := by
            simpa only [Nat.sub_self, hst4Eq] using hbuf4
          have hs14' : rf4.get .s1 = BitVec.ofNat 32 inLen :=
            hs14.trans ((RegFile.get_set_of_ne rfS2 (by decide) _).trans
              ((RegFile.get_set_of_ne rfS1 (by decide) _).trans
                ((RegFile.get_set_of_ne rfM (by decide) _).trans hs1M)))
          refine prfCached_tail_ct (by simp only [xorLane_length]; rfl) hm4 hsp4 hs14' htp4
            hbuf4' hdm4 fun rfF stkF dmF ΔF hsfF hbufF hspF hpresF hdmF =>
            .done _ ⟨rfF, stkF, dmF, _, rfl, rfl,
              keccakLeakSafe_append (keccakLeakSafe_append hsfS hsf4) hsfF, hbufF.stkLen,
              ⟨hspF, hbufF, fun i hi hout => by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by rw [hbufF.stkLen]; exact hi), Option.getD_some]
                exact (hpresF i hi hout).trans (hpres4 i hi hout)⟩, hdmF⟩
        have hsfPreM : KeccakLeakSafe isC1
            ([] ++ [.fetch (0#32 + BitVec.ofNat 32 (if isC1 then 0x6c else 0x70)) 4, .jump] ++
              ΔM) :=
          keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_nil isC1)
            (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
              keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1))) hsfM
        have hsf3 : KeccakLeakSafe isC1 [.fetch 0x74#32 4, .fetch 0x78#32 4, .fetch 0x7c#32 4] :=
          keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_off (by cases isC1 <;> decide) (keccakLeakSafe_nil isC1)
        cases isC1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show (0x0074#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x74 by decide]
          refine kc_evalAlu_head (isC1 := false) hES ?_
          exact hAfterSetup _ (keccakLeakSafe_append hsfPreM hsf3)
        · simp only [↓reduceIte]
          have hfNop : fetchAtOff c1HeadImg 0x70 = some (4, ⟨.ADDI .x0 .x0 (.int64 0)⟩) :=
            fetchAtOff_c1Head 36 (by decide)
          have hENop : evalAluBlock c1HeadImg 0#32 1 0x70 rfM =
              some (0x74, rfM, [.fetch 0x70#32 4]) := by
            have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
            simp only [evalAluBlock, c1HeadImg_size, show (0x70 : Nat) < 380 by decide,
              ↓reduceIte, hfNop, stepFlatOp, ConstExpr.interp!, hi0, RegFile.get_x0,
              BitVec.zero_add, RegFile.set_x0, List.cons_append, List.nil_append]
          rw [show (0x0070#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x70 by decide]
          refine kc_evalAlu_head (isC1 := true) hENop ?_
          refine kc_evalAlu_head (isC1 := true) hES ?_
          exact hAfterSetup _ (keccakLeakSafe_append (keccakLeakSafe_append hsfPreM
            (keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil true))) hsf3))
  refine ⟨c1, sh1, stk1, pcs, hStr, hnt1, hnp1, hpc1, (hregs1 .sp (by decide)).trans hsp1, him1,
    hstk1, hbuf1, fun i hi hout => ?_, hfif1, hev1, hfev1⟩
  have hp := hpres1 i hi hout
  rwa [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hbuf1.stkLen]; exact hi), Option.getD_some] at hp

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
