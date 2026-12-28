/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakPreAbsorbExec
import Kraken.OmniSemantics

/-!
# Keccak Sponge Absorb & Padding Execution (`KeccakAbsorbExec`)

Proves `keccak_absorb_exec` (`0x00b4#32` → `kcPostAbsPc isC1`) for both Core 0 and Core 1 across
all rates (`rateLanes ∈ {9, 17, 21}`), all domains (`0x06`, `0x1f`), and all message lengths
`inLen < 16384`, matching `SpongeAbsorbMath.bioAbsorbPad` word-for-word.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit


local macro "sw32 " n:term "," m:term : term =>
  `(show ($n : Int64).toBitVec.setWidth 32 = $m by decide)

local macro "r_get " hr:term "," r:term "," h:term : term =>
  `(($hr $r (by decide)).trans $h)

local macro "kc_safe" : term =>
  `(by
    repeat (first
      | assumption
      | exact keccakLeakSafe_nil _
      | refine keccakLeakSafe_append ?_ ?_
      | refine keccakLeakSafe_cons_off (by decide) ?_
      | refine keccakLeakSafe_cons_off0 (by decide) ?_
      | refine keccakLeakSafe_cons_store (by decide) (by decide) ?_
      | refine keccakLeakSafe_cons_store (by assumption) (by assumption) ?_
      | refine keccakLeakSafe_cons_store
          (by simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (by simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ?_
      | refine keccakLeakSafe_cons_other (by simp) (by simp) ?_))

local macro "rg_get " h:term : term =>
  `(by
    repeat (first
      | rw [RegFile.get_set_same _ (by decide)]
      | rw [RegFile.get_set_of_ne _ (by decide)]
      | rw [RegFile.get_x0])
    first | done | exact $h)

local macro "rg_same" : term =>
  `(by
    repeat (first
      | rw [RegFile.get_set_same _ (by decide)]
      | rw [RegFile.get_set_of_ne _ (by decide)]
      | rw [RegFile.get_x0]))

local macro "bi_masks" : term =>
  `(by
    repeat (first
      | assumption
      | refine hasBiMasks_set ?_ (by decide) (by decide) (by decide) (by decide)))

local macro "hf_head " c:ident "," i0:term "," i1:term : term =>
  `(by
    revert $c
    rintro (_ | _)
    · intros
      exact fetchAtOff_c0Head $i0 (by decide)
    · intros
      exact fetchAtOff_c1Head $i1 (by decide))

local macro "rf_bio " c:term "," h:term : term =>
  `((BioCoreState.toScratchRegFile_get_lt16 $c (by decide)).trans $h)

local macro "pres5 " h:term "," r:term : term =>
  `($h $r (by decide) (by decide) (by decide) (by decide) (by decide))

local macro "kc_safe_c " c:ident : term =>
  `(by
    repeat (first
      | assumption
      | exact keccakLeakSafe_nil _
      | refine keccakLeakSafe_append ?_ ?_
      | refine keccakLeakSafe_cons_off (by revert $c; rintro (_ | _) <;> (intros; decide)) ?_
      | refine keccakLeakSafe_cons_off0 (by revert $c; rintro (_ | _) <;> (intros; decide)) ?_
      | refine keccakLeakSafe_cons_store (by decide) (by decide) ?_
      | refine keccakLeakSafe_cons_store (by assumption) (by assumption) ?_
      | refine keccakLeakSafe_cons_store
          (by simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (by simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ?_
      | refine keccakLeakSafe_cons_other (by simp) (by simp) ?_))

@[expose] public section

/-! ## 1. Domain Byte, Branch Helpers, and `HasBiMasks` on `BioRegs` -/

def kcDomByte (op : Nat) : UInt8 :=
  if op = 0 ∨ op = 1 ∨ op = 4 then 0x06 else 0x1f

def HasBiMasksBio (r : BioRegs) : Prop :=
  r.get .a2 = 0x22222222#32 ∧ r.get .a3 = 0x0c0c0c0c#32 ∧
  r.get .a4 = 0x00f000f0#32 ∧ r.get .s0 = 0x0000ff00#32

theorem hasBiMasks_of_bio {c : BioCoreState} (h : HasBiMasksBio c.regs) :
    HasBiMasks c.toScratchRegFile :=
  ⟨rf_bio c, h.1,
   rf_bio c, h.2.1,
   rf_bio c, h.2.2.1,
   rf_bio c, h.2.2.2⟩

theorem hasBiMasksBio_of_regsEq {c : BioCoreState} {rf : RegFile 32}
    (hregs : ∀ r : Reg, r.toNat < 16 → c.regs.get r = rf.get r) (hm : HasBiMasks rf) :
    HasBiMasksBio c.regs :=
  ⟨(r_get hregs, .a2, hm.1), (r_get hregs, .a3, hm.2.1),
   (r_get hregs, .a4, hm.2.2.1), (r_get hregs, .s0, hm.2.2.2)⟩

theorem kc_blt_head {isC1 : Bool} {off sz : Nat} {rs1 rs2 : Reg} {imm : Int64}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hoff : off < (kcHeadImg isC1).size)
    (hdec : fetchAtOff (kcHeadImg isC1) off = some (sz, ⟨.BLT rs1 rs2 (.int64 imm)⟩))
    (htgtEven : (d.regs.get rs1).slt (d.regs.get rs2) = true →
      (0#32 + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hcont :
      let taken := (d.regs.get rs1).slt (d.regs.get rs2)
      let nextPc := if taken then 0#32 + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32
        else 0#32 + BitVec.ofNat 32 off + BitVec.ofNat 32 sz
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
        ⟨⟨d, pcOf32 nextPc⟩, tr ++ [.fetch (0#32 + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨d, pcOf32 (0#32 + BitVec.ofNat 32 off)⟩, tr⟩ := by
  have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcHeadImg isC1) 0#32)
      (· = ⟨⟨d, pcOf32 (if (d.regs.get rs1).slt (d.regs.get rs2)
          then 0#32 + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32
          else 0#32 + BitVec.ofNat 32 off + BitVec.ofNat 32 sz)⟩,
        tr ++ [.fetch (0#32 + BitVec.ofNat 32 off) sz,
          .branch ((d.regs.get rs1).slt (d.regs.get rs2))]⟩)
      ⟨⟨d, pcOf32 (0#32 + BitVec.ofNat 32 off)⟩, tr⟩ :=
    stepReloc_blt (by decide) (kcHeadImg_fit isC1) hoff hdec htgtEven (.done _ rfl)
  exact eventually_bind (eventually_byteStepCT_subimage (kc_subImage_head isC1) h1)
    fun _ he => he ▸ hcont

theorem kc_beq_head {isC1 : Bool} {off sz : Nat} {rs1 rs2 : Reg} {imm : Int64}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hoff : off < (kcHeadImg isC1).size)
    (hdec : fetchAtOff (kcHeadImg isC1) off = some (sz, ⟨.BEQ rs1 rs2 (.int64 imm)⟩))
    (htgtEven : (d.regs.get rs1 == d.regs.get rs2) = true →
      (0#32 + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hcont :
      let taken := d.regs.get rs1 == d.regs.get rs2
      let nextPc := if taken then 0#32 + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32
        else 0#32 + BitVec.ofNat 32 off + BitVec.ofNat 32 sz
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
        ⟨⟨d, pcOf32 nextPc⟩, tr ++ [.fetch (0#32 + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨d, pcOf32 (0#32 + BitVec.ofNat 32 off)⟩, tr⟩ := by
  have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcHeadImg isC1) 0#32)
      (· = ⟨⟨d, pcOf32 (if d.regs.get rs1 == d.regs.get rs2
          then 0#32 + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32
          else 0#32 + BitVec.ofNat 32 off + BitVec.ofNat 32 sz)⟩,
        tr ++ [.fetch (0#32 + BitVec.ofNat 32 off) sz,
          .branch (d.regs.get rs1 == d.regs.get rs2)]⟩)
      ⟨⟨d, pcOf32 (0#32 + BitVec.ofNat 32 off)⟩, tr⟩ :=
    stepReloc_beq (by decide) (kcHeadImg_fit isC1) hoff hdec htgtEven (.done _ rfl)
  exact eventually_bind (eventually_byteStepCT_subimage (kc_subImage_head isC1) h1)
    fun _ he => he ▸ hcont

private theorem slt_ofNat_lt {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b) = decide (a < b) := by
  rw [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  have h1 : (BitVec.ofNat 32 a).toNat = a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : (BitVec.ofNat 32 b).toNat = b := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  simp [show 2 * a < 4294967296 by omega, show 2 * b < 4294967296 by omega]

/-! ## 2. Block Initialization (`.Labs_blk_init`: `0x00b4` → `0x00c0`) -/

private theorem keccak_absorb_blkInit {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {rateLanes remLen : Nat}
    (hlen : stk.length = 244) (hrPos : 1 ≤ rateLanes) (hrLe : rateLanes ≤ 25)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0x00b4#32)
    (hsp : core₀.regs.get .sp = kStkBase)
    (hs1 : core₀.regs.get .s1 = BitVec.ofNat 32 remLen)
    (hstk1 : stk[1]'(by rw [hlen]; omega) = BitVec.ofNat 32 rateLanes)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    ∃ core₁ sh₁ pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = 0x00c0#32 ∧
      HasBiMasksBio core₁.regs ∧ core₁.regs.get .sp = kStkBase ∧
      core₁.regs.get .s1 = BitVec.ofNat 32 remLen ∧
      core₁.regs.get .tp = kStkBase + 32#32 ∧
      core₁.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  let rf0 := core₀.toScratchRegFile
  have hsp0 : rf0.get .sp = kStkBase := rf_bio core₀, hsp
  have hs10 : rf0.get .s1 = BitVec.ofNat 32 remLen :=
    rf_bio core₀, hs1
  have hszH : 0xc0 ≤ (kcHeadImg isC1).size := by
    cases isC1 <;> simp [kcHeadImg, c0HeadImg_size, c1HeadImg_size]
  obtain ⟨c1, sh1, rf1, stk1, pcs, hStr, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1', _,
      ⟨hm1, hsp1, hs11, htp1, ht21, hst1⟩, hfif1, hev1, hfev1⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := 0x00c0#32)
      (Post := fun rf' stk' =>
        HasBiMasks rf' ∧ rf'.get .sp = kStkBase ∧ rf'.get .s1 = BitVec.ofNat 32 remLen ∧
        rf'.get .tp = kStkBase + 32#32 ∧
        rf'.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧ stk' = stk)
      hlen (by decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        have hfJal : fetchAtOff (kcHeadImg isC1) 0xb4 =
            some (2, ⟨.JAL .ra (.int64 (if isC1 then 688 else 828))⟩) := hf_head isC1, 58, 57
        rw [show (0x00b4#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0xb4 by decide]
        refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1) (by omega)
          hfJal (by cases isC1 <;> decide) ?_
        let rfJ := rf0.set .ra (0#32 + BitVec.ofNat 32 0xb4 + 2#32)
        rw [show (0#32 + BitVec.ofNat 32 0xb4 +
            (if isC1 then (688 : Int64) else 828).toBitVec.setWidth 32 : BitVec 32) =
            kcCoreBase isC1 + 0x000#32 by cases isC1 <;> decide]
        refine kc_loadBiMasks_ct hlen (by rw [RegFile.get_set_same rf0 (by decide)]; decide) hdm
          fun dmM rfM ΔM hdmM hmM hpresM hsfM => ?_
        have hraM : rfJ.get .ra &&& ~~~1#32 = 0x00b6#32 := by
          rw [RegFile.get_set_same rf0 (by decide)]; decide
        rw [hraM]
        have hspM : rfM.get .sp = kStkBase :=
          (pres5 hpresM, .sp).trans
            (rg_get hsp0)
        have hs1M : rfM.get .s1 = BitVec.ofNat 32 remLen :=
          (pres5 hpresM, .s1).trans
            (rg_get hs10)
        have hfLw : fetchAtOff (kcHeadImg isC1) 0xb6 = some (2, ⟨.LW .t2 ⟨.sp, .int64 4⟩⟩) :=
          hf_head isC1, 59, 58
        have hfTp : fetchAtOff (kcHeadImg isC1) 0xb8 = some (4, ⟨.ADDI .tp .sp (.int64 32)⟩) :=
          hf_head isC1, 60, 59
        have hfSh : fetchAtOff (kcHeadImg isC1) 0xbc = some (2, ⟨.SLLI .t2 .t2 2⟩) :=
          hf_head isC1, 61, 60
        have hfAd : fetchAtOff (kcHeadImg isC1) 0xbe = some (2, ⟨.ADD .t2 .t2 .tp⟩) :=
          hf_head isC1, 62, 61
        let r1 := rfM.set .t2 (BitVec.ofNat 32 rateLanes)
        let r2 := r1.set .tp (kStkBase + 32#32)
        let r3 := r2.set .t2 (BitVec.ofNat 32 (4 * rateLanes))
        let r4 := r3.set .t2 (kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)))
        let tr4 : LeakTrace 32 :=
          [.fetch 0xb6#32 2, .load (kStkBase + 4#32) .W32,
           .fetch 0xb8#32 4, .fetch 0xbc#32 2, .fetch 0xbe#32 2]
        have hE4 : evalAutoBlock (kcHeadImg isC1) 0#32 kStkBase (kcRoBase isC1)
            (fun i _ => if i = 0 then .stk 1 else .none) 4 0 0xb6 rfM stk sharedRodataWords =
            some (0xc0, r4, stk, tr4) := by
          have hi4 := sw32 4, 4#32
          have hi32 := sw32 32, 32#32
          have ha4 : (kStkBase + 4#32 == kStkBase + BitVec.ofNat 32 (4 * 1)) = true := by decide
          have hsp1' : r1.get .sp = kStkBase := rg_get hspM
          have ht22 : r2.get .t2 = BitVec.ofNat 32 rateLanes :=
            rg_same
          have hshEq : BitVec.ofNat 32 rateLanes <<< 2 = BitVec.ofNat 32 (4 * rateLanes) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
            have : rateLanes < 2 ^ 30 := by omega
            omega
          have ht23 : r3.get .t2 = BitVec.ofNat 32 (4 * rateLanes) :=
            rg_same
          have htp3 : r3.get .tp = kStkBase + 32#32 :=
            rg_same
          have haddEq : BitVec.ofNat 32 (4 * rateLanes) + (kStkBase + 32#32) =
              kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) := by
            apply BitVec.eq_of_toNat_eq
            simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          simp only [evalAutoBlock, show (0xb6 : Nat) < (kcHeadImg isC1).size by omega,
            show (0xb6 + 2 : Nat) < (kcHeadImg isC1).size by omega,
            show (0xb6 + 2 + 4 : Nat) < (kcHeadImg isC1).size by omega,
            show (0xb6 + 2 + 4 + 2 : Nat) < (kcHeadImg isC1).size by omega,
            show (1 : Nat) < 244 by decide, show (2 : Nat) < 32 by decide, hfLw, hfTp, hfSh, hfAd,
            stepFlatOp, MemExpr.eval, ConstExpr.interp!, hi4, hi32, hspM, ha4, hlen, hstk1,
            show rfM.set .t2 (BitVec.ofNat 32 rateLanes) = r1 from rfl, hsp1',
            show r1.set .tp (kStkBase + 32#32) = r2 from rfl, ht22, hshEq,
            show r2.set .t2 (BitVec.ofNat 32 (4 * rateLanes)) = r3 from rfl, ht23, htp3, haddEq,
            BitVec.zero_add, ↓reduceIte, ↓reduceDIte, List.cons_append, List.nil_append, r4, tr4]
        rw [show (0x00b6#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0xb6 by decide]
        refine kc_evalAuto_head hlen hdmM hE4 fun dm4 hdm4 => ?_
        have hm4 : HasBiMasks r4 :=
          bi_masks
        refine .done _ ⟨r4, stk, dm4, _, rfl, rfl, ?_, hlen,
          ⟨hm4,
           rg_get hspM,
           rg_get hs1M,
           rg_same,
           rg_same, rfl⟩, hdm4⟩
        exact kc_safe_c isC1)
  exact ⟨c1, sh1, pcs, hStr, hnt1, hnp1, hpc1, hasBiMasksBio_of_regsEq hregs1 hm1,
    (r_get hregs1, .sp, hsp1), (r_get hregs1, .s1, hs11),
    (r_get hregs1, .tp, htp1), (r_get hregs1, .t2, ht21),
    him1, by rw [hstk1', hst1], hfif1, hev1, hfev1⟩

/-! ## 3. Single Full-Lane Absorb Step (`0x00c0` → `0x00c0` when `8 ≤ remLen`) -/

private theorem absorb_lane_xor_step_ct {isC1 : Bool} {stk : List (BitVec 32)} {st : KeccakState}
    {rateLanes lane remLen : Nat} {w0 w1 : BitVec 32} {rfP : RegFile 32} {dm : Mem 32}
    {R : Mem 32 → Prop} {post : MachineStateCT 32 → Prop}
    (hrLe : rateLanes ≤ 25) (hlane : lane < rateLanes)
    (hmP : HasBiMasks rfP) (hspP : rfP.get .sp = kStkBase)
    (hs1P : rfP.get .s1 = BitVec.ofNat 32 remLen)
    (htpP : rfP.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)))
    (ht2P : rfP.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)))
    (ha0P : rfP.get .a0 = w0) (ha1P : rfP.get .a1 = w1)
    (hbuf : HasBiBuf stk 8 (encodeCompState st))
    (hdm : dm =⋆ Eq (words32Mem kStkBase stk) ⋆
      Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R)
    (hcont :
      let stkX := (stk.set (8 + lane) (stk[8 + lane]'(by rw [hbuf.stkLen]; omega) ^^^
          toBiEven (u64OfWords w0 w1))).set
        (33 + lane) (stk[33 + lane]'(by rw [hbuf.stkLen]; omega) ^^^ toBiOdd (u64OfWords w0 w1))
      ∀ (rfN : RegFile 32) (dmX : Mem 32) (Δ : LeakTrace 32),
        KeccakLeakSafe isC1 Δ → HasBiMasks rfN →
        rfN.get .sp = kStkBase → rfN.get .s1 = BitVec.ofNat 32 remLen →
        rfN.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + (lane + 1))) →
        rfN.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) →
        (dmX =⋆ Eq (words32Mem kStkBase stkX) ⋆
          Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
          ⟨⟨{ regs := rfN, dmem := dmX, csrs := {} },
            pcOf32 (if lane + 1 = rateLanes then 0#32 + BitVec.ofNat 32 0xd8 else 0x00c0#32)⟩,
           Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨{ regs := rfP, dmem := dm, csrs := {} }, pcOf32 0x00d0#32⟩, []⟩ := by
  have hlen : stk.length = 244 := hbuf.stkLen
  have hszH : 0xdc ≤ (kcHeadImg isC1).size := by
    cases isC1 <;> simp [kcHeadImg, c0HeadImg_size, c1HeadImg_size]
  let stkX := (stk.set (8 + lane) (stk[8 + lane]'(by rw [hlen]; omega) ^^^
      toBiEven (u64OfWords w0 w1))).set
    (33 + lane) (stk[33 + lane]'(by rw [hlen]; omega) ^^^ toBiOdd (u64OfWords w0 w1))
  have hfJalX : fetchAtOff (kcHeadImg isC1) 0xd0 =
      some (2, ⟨.JAL .ra (.int64 (if isC1 then 856 else 996))⟩) := hf_head isC1, 68, 67
  have hfTpX : fetchAtOff (kcHeadImg isC1) 0xd2 = some (2, ⟨.ADDI .tp .tp (.int64 4)⟩) :=
    hf_head isC1, 69, 68
  have hfBneX : fetchAtOff (kcHeadImg isC1) 0xd4 = some (4, ⟨.BNE .tp .t2 (.int64 (-20))⟩) :=
    hf_head isC1, 70, 69
  rw [show (0x00d0#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0xd0 by decide]
  refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1) (by omega)
    hfJalX (by cases isC1 <;> decide) ?_
  let rfJ := rfP.set .ra (0#32 + BitVec.ofNat 32 0xd0 + 2#32)
  rw [show (0#32 + BitVec.ofNat 32 0xd0 +
      (if isC1 then (856 : Int64) else 996).toBitVec.setWidth 32 : BitVec 32) =
      kcCoreBase isC1 + 0x0c4#32 by cases isC1 <;> decide]
  have hraJ : rfJ.get .ra &&& ~~~1#32 = 0x00d2#32 := by
    rw [RegFile.get_set_same rfP (by decide)]; decide
  have ha0J : rfJ.get .a0 = w0 := rg_get ha0P
  have ha1J : rfJ.get .a1 = w1 := rg_get ha1P
  refine kc_toBiXorTp_ct (lane := ⟨lane, by omega⟩) bi_masks hlen (rg_get htpP)
    (by rw [hraJ]; decide) hdm fun dmX rfX ΔX hdmX hmX hpresX' hsfX => ?_
  rw [hraJ]
  have hdmX' : (dmX =⋆ Eq (words32Mem kStkBase stkX) ⋆
      Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) := by
    dsimp only [rfJ] at ha0J ha1J; simpa only [ha0J, ha1J, stkX] using hdmX
  have htpX : rfX.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) :=
    (pres5 hpresX', .tp).trans (rg_get htpP)
  have ht2X : rfX.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) :=
    (pres5 hpresX', .t2).trans (rg_get ht2P)
  have hspX : rfX.get .sp = kStkBase := (pres5 hpresX', .sp).trans (rg_get hspP)
  have hs1X : rfX.get .s1 = BitVec.ofNat 32 remLen := (pres5 hpresX', .s1).trans (rg_get hs1P)
  let rfN := rfX.set .tp (kStkBase + BitVec.ofNat 32 (4 * (8 + (lane + 1))))
  have hEN : evalAluBlock (kcHeadImg isC1) 0#32 1 0xd2 rfX =
      some (0xd4, rfN, [.fetch 0xd2#32 2]) := by
    have hi4 := sw32 4, 4#32
    have hadd : kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) + 4#32 =
        kStkBase + BitVec.ofNat 32 (4 * (8 + (lane + 1))) := by
      apply BitVec.eq_of_toNat_eq; simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    simp only [evalAluBlock, show (0xd2 : Nat) < (kcHeadImg isC1).size by omega,
      ↓reduceIte, hfTpX, stepFlatOp, ConstExpr.interp!, hi4, htpX, hadd, BitVec.zero_add,
      List.cons_append, List.nil_append, rfN]
  rw [show (0x00d2#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0xd2 by decide]
  refine kc_evalAlu_head hEN ?_
  refine kc_bne_head (by omega) hfBneX (fun _ => by decide) ?_
  dsimp only
  have hpcNext :
      (if (rfN.get .tp != rfN.get .t2) = true then
        0#32 + BitVec.ofNat 32 0xd4 + (-20 : Int64).toBitVec.setWidth 32
       else 0#32 + BitVec.ofNat 32 0xd4 + 4#32) =
      (if lane + 1 = rateLanes then 0#32 + BitVec.ofNat 32 0xd8 else 0x00c0#32) := by
    rw [RegFile.get_set_same rfX (by decide), RegFile.get_set_of_ne rfX (by decide), ht2X]
    by_cases hf : lane + 1 = rateLanes
    · simp only [hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : (kStkBase + BitVec.ofNat 32 (4 * (8 + (lane + 1))) !=
          kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes))) = true := by
        rw [bne_iff_ne]; intro h; have hn := congrArg BitVec.toNat h
        simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
      simp only [hf, hne, ↓reduceIte]; decide
  rw [hpcNext]
  exact hcont rfN dmX _ (kc_safe_c isC1) bi_masks (rg_get hspX) (rg_get hs1X) rg_same
    (rg_get ht2X) hdmX'

private theorem keccak_absorb_lane_full {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {st : KeccakState} {rateLanes lane remLen : Nat} (w0 w1 : BitVec 32)
    (hstLen : st.length = 25) (hrLe : rateLanes ≤ 25) (hlane : lane < rateLanes)
    (hfull : lane + 1 = rateLanes) (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = 0x00d0#32) (hm : HasBiMasksBio core₀.regs) (hsp : core₀.regs.get .sp =
      kStkBase)
    (hs1 : core₀.regs.get .s1 = BitVec.ofNat 32 remLen)
    (htp : core₀.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)))
    (ht2 : core₀.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)))
    (ha0 : core₀.regs.get .a0 = w0) (ha1 : core₀.regs.get .a1 = w1)
    (hbuf : HasBiBuf stk 8 (encodeCompState st)) (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    let st1 := xorLane st lane w0 w1
    ∃ core₁ sh₁ stk' pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = 0x00b4#32 ∧
      core₁.regs.get .sp = kStkBase ∧ core₁.regs.get .s1 = BitVec.ofNat 32 remLen ∧
      KeccakImemLoaded isC1 sh₁.imems ∧ readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
      ∃ hbuf' : HasBiBuf stk' 8 (encodeCompState (keccakF1600 st1)),
        (∀ i (hi : i < 244), (i < 8 ∨ 115 ≤ i) →
          stk'[i]'(by rw [hbuf'.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  intro st1
  have hlen : stk.length = 244 := hbuf.stkLen
  have hszH : 0xdc ≤ (kcHeadImg isC1).size := by
    cases isC1 <;> simp [kcHeadImg, c0HeadImg_size, c1HeadImg_size]
  let stkX := (stk.set (8 + lane) (stk[8 + lane]'(by rw [hlen]; omega) ^^^
      toBiEven (u64OfWords w0 w1))).set
    (33 + lane) (stk[33 + lane]'(by rw [hlen]; omega) ^^^ toBiOdd (u64OfWords w0 w1))
  have hbufX : HasBiBuf stkX 8 (encodeCompState st1) :=
    hasBiBuf_xorLane hbuf hstLen ⟨lane, by omega⟩ w0 w1
  have hpresX : ∀ i (hi : i < 244), (i < 8 ∨ 115 ≤ i) →
      stkX[i]'(by rw [hbufX.stkLen]; exact hi) = stk[i]'(by rw [hlen]; exact hi) := fun i hi hout =>
    by dsimp only [stkX]; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  have hfJalK : fetchAtOff (kcHeadImg isC1) 0xd8 =
      some (2, ⟨.JAL .ra (.int64 (if isC1 then 896 else 1036))⟩) := hf_head isC1, 71, 70
  have hfJBack : fetchAtOff (kcHeadImg isC1) 0xda = some (2, ⟨.JAL .x0 (.int64 (-38))⟩) :=
    hf_head isC1, 72, 71
  obtain ⟨cK, shK, rfK, stkK, pcsK, hK, hntK, hnpK, hpcK, hregsK, _, _, himK, hstkK, _,
      ⟨hspK, hs1K, hbufK, hpresK⟩, hfifK, hevK, hfevK⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := 0x00b4#32)
      (Post := fun rf' stk' =>
        rf'.get .sp = kStkBase ∧ rf'.get .s1 = BitVec.ofNat 32 remLen ∧
        HasBiBuf stk' 8 (encodeCompState (keccakF1600 st1)) ∧
        ∀ i (hi : i < 244), (i < 8 ∨ 115 ≤ i) →
          stk'.getD i 0#32 = stk[i]'(by rw [hlen]; exact hi))
      hlen (by decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        refine absorb_lane_xor_step_ct hrLe hlane (hasBiMasks_of_bio hm)
          (rf_bio core₀, hsp) (rf_bio core₀, hs1) (rf_bio core₀, htp) (rf_bio core₀, ht2)
          (rf_bio core₀, ha0) (rf_bio core₀, ha1) hbuf hdm
          fun rfN dmX ΔN hsfN _ hspN hs1N _ _ hdmX' => ?_
        simp only [hfull, ↓reduceIte]
        refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1) (by omega)
          hfJalK (by cases isC1 <;> decide) ?_
        let rfJK := rfN.set .ra (0#32 + BitVec.ofNat 32 0xd8 + 2#32)
        rw [show (0#32 + BitVec.ofNat 32 0xd8 +
            (if isC1 then (896 : Int64) else 1036).toBitVec.setWidth 32 : BitVec 32) =
            kcCoreBase isC1 + 0x0f4#32 by cases isC1 <;> decide]
        have hraJK : rfJK.get .ra &&& ~~~1#32 = 0x00da#32 := by
          rw [RegFile.get_set_same rfN (by decide)]; decide
        refine kc_keccakF1600_ct (rg_get hspN) (by rw [hraJK]; decide) hbufX hdmX'
          fun rfF stkF dmF ΔF hbufF _ hspF _ hs1F hpresF hsfF hdmF => ?_
        rw [hraJK, show (0x00da#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0xda by decide]
        refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1) (by omega)
          hfJBack (by decide) ?_
        rw [RegFile.set_x0]
        refine .done _ ⟨rfF, stkF, dmF, _, rfl, rfl, kc_safe_c isC1, hbufF.stkLen,
          ⟨hspF, hs1F.trans (rg_get hs1N), hbufF, fun i hi hout => by
             rw [List.getD_eq_getElem?_getD,
               List.getElem?_eq_getElem (by rw [hbufF.stkLen]; exact hi), Option.getD_some]
             exact (hpresF i hi hout).trans (hpresX i hi hout)⟩, hdmF⟩)
  refine ⟨cK, shK, stkK, pcsK, hK, hntK, hnpK, hpcK, (r_get hregsK, .sp, hspK),
    (r_get hregsK, .s1, hs1K), himK, hstkK, hbufK, fun i hi hout => ?_,
    hfifK, hevK, hfevK⟩
  have hp := hpresK i hi hout
  rwa [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hbufK.stkLen]; exact hi), Option.getD_some] at hp

private theorem keccak_absorb_lane_mid {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {st : KeccakState} {rateLanes lane remLen : Nat} (w0 w1 : BitVec 32)
    (hstLen : st.length = 25) (hrLe : rateLanes ≤ 25) (hlane : lane < rateLanes)
    (hnfull : lane + 1 ≠ rateLanes) (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = 0x00d0#32) (hm : HasBiMasksBio core₀.regs) (hsp : core₀.regs.get .sp =
      kStkBase)
    (hs1 : core₀.regs.get .s1 = BitVec.ofNat 32 remLen)
    (htp : core₀.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)))
    (ht2 : core₀.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)))
    (ha0 : core₀.regs.get .a0 = w0) (ha1 : core₀.regs.get .a1 = w1)
    (hbuf : HasBiBuf stk 8 (encodeCompState st)) (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    let st1 := xorLane st lane w0 w1
    ∃ core₁ sh₁ stk' pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = 0x00c0#32 ∧
      HasBiMasksBio core₁.regs ∧ core₁.regs.get .sp = kStkBase ∧
      core₁.regs.get .s1 = BitVec.ofNat 32 remLen ∧
      core₁.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + (lane + 1))) ∧
      core₁.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
      KeccakImemLoaded isC1 sh₁.imems ∧ readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
      ∃ hbuf' : HasBiBuf stk' 8 (encodeCompState st1),
        (∀ i (hi : i < 244), (i < 8 ∨ 115 ≤ i) →
          stk'[i]'(by rw [hbuf'.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  intro st1
  have hlen : stk.length = 244 := hbuf.stkLen
  let stkX := (stk.set (8 + lane) (stk[8 + lane]'(by rw [hlen]; omega) ^^^
      toBiEven (u64OfWords w0 w1))).set
    (33 + lane) (stk[33 + lane]'(by rw [hlen]; omega) ^^^ toBiOdd (u64OfWords w0 w1))
  have hbufX : HasBiBuf stkX 8 (encodeCompState st1) :=
    hasBiBuf_xorLane hbuf hstLen ⟨lane, by omega⟩ w0 w1
  have hpresX : ∀ i (hi : i < 244), (i < 8 ∨ 115 ≤ i) →
      stkX[i]'(by rw [hbufX.stkLen]; exact hi) = stk[i]'(by rw [hlen]; exact hi) := fun i hi hout =>
    by dsimp only [stkX]; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  obtain ⟨cK, shK, rfK, stkK, pcsK, hK, hntK, hnpK, hpcK, hregsK, _, _, himK, hstkK, _,
      ⟨hmK, hspK, hs1K, htpK, ht2K, hstEqK⟩, hfifK, hevK, hfevK⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := 0x00c0#32)
      (Post := fun rf' stk' =>
        HasBiMasks rf' ∧ rf'.get .sp = kStkBase ∧ rf'.get .s1 = BitVec.ofNat 32 remLen ∧
        rf'.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + (lane + 1))) ∧
        rf'.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧ stk' = stkX)
      hlen (by decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        refine absorb_lane_xor_step_ct hrLe hlane (hasBiMasks_of_bio hm)
          (rf_bio core₀, hsp) (rf_bio core₀, hs1) (rf_bio core₀, htp) (rf_bio core₀, ht2)
          (rf_bio core₀, ha0) (rf_bio core₀, ha1) hbuf hdm
          fun rfN dmX ΔN hsfN hmN hspN hs1N htpN ht2N hdmX' => ?_
        simp only [hnfull, ↓reduceIte]
        exact .done _ ⟨rfN, stkX, dmX, _, rfl, rfl, hsfN, hbufX.stkLen,
          ⟨hmN, hspN, hs1N, htpN, ht2N, rfl⟩, hdmX'⟩)
  exact ⟨cK, shK, stkX, pcsK, hK, hntK, hnpK, hpcK, hasBiMasksBio_of_regsEq hregsK hmK,
    (r_get hregsK, .sp, hspK), (r_get hregsK, .s1, hs1K),
    (r_get hregsK, .tp, htpK), (r_get hregsK, .t2, ht2K), himK,
    by rw [hstkK, hstEqK], hbufX, hpresX, hfifK, hevK, hfevK⟩

private theorem checkKcPureOff_both {off : Nat}
    (h0 : checkKcPureOff false off = true) (h1 : checkKcPureOff true off = true) (isC1 : Bool) :
    checkKcPureOff isC1 off = true := by
  cases isC1 <;> assumption

private theorem kcHeadImg_size_ge_0xdc (isC1 : Bool) : 0xdc ≤ (kcHeadImg isC1).size := by
  cases isC1 <;> simp [kcHeadImg, c0HeadImg_size, c1HeadImg_size]

private theorem fetch_kcHead_0xc0 (isC1 : Bool) :
    fetchAtOff (kcHeadImg isC1) 0xc0 = some (4, ⟨.ADDI .a5 .x0 (.int64 8)⟩) := hf_head isC1, 63, 62

private theorem fetch_kcHead_0xc4 (isC1 : Bool) :
    fetchAtOff (kcHeadImg isC1) 0xc4 = some (4, ⟨.BLT .s1 .a5 (.int64 24)⟩) := hf_head isC1, 64, 63

private theorem fetch_kcHead_0xc8 (isC1 : Bool) :
    fetchAtOff (kcHeadImg isC1) 0xc8 = some (4, ⟨.ADDI .s1 .s1 (.int64 (-8))⟩) :=
      hf_head isC1, 65, 64

private theorem keccak_absorb_lane_pre {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {rateLanes lane remLen : Nat}
    (hlen : stk.length = 244) (hge8 : 8 ≤ remLen) (hremLt : remLen < 16384)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0x00c0#32)
    (hm : HasBiMasksBio core₀.regs) (hsp : core₀.regs.get .sp = kStkBase)
    (hs1 : core₀.regs.get .s1 = BitVec.ofNat 32 remLen)
    (htp : core₀.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)))
    (ht2 : core₀.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)))
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    ∃ core₁ sh₁ pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = 0x00cc#32 ∧
      HasBiMasksBio core₁.regs ∧ core₁.regs.get .sp = kStkBase ∧
      core₁.regs.get .s1 = BitVec.ofNat 32 (remLen - 8) ∧
      core₁.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) ∧
      core₁.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  have hszH : 0xdc ≤ (kcHeadImg isC1).size := kcHeadImg_size_ge_0xdc isC1
  let rf0 := core₀.toScratchRegFile
  have hm0 : HasBiMasks rf0 := hasBiMasks_of_bio hm
  have hsp0 : rf0.get .sp = kStkBase := rf_bio core₀, hsp
  have hs10 : rf0.get .s1 = BitVec.ofNat 32 remLen :=
    rf_bio core₀, hs1
  have htp0 : rf0.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) :=
    rf_bio core₀, htp
  have ht20 : rf0.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) :=
    rf_bio core₀, ht2
  obtain ⟨cA, shA, rfA, stkA, pcsA, hA, hntA, hnpA, hpcA, hregsA, _, _, himA, hstkA, _,
      ⟨hmA, hspA, hs1A, htpA, ht2A, hstA⟩, hfifA, hevA, hfevA⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := 0x00cc#32)
      (Post := fun rf' stk' =>
        HasBiMasks rf' ∧ rf'.get .sp = kStkBase ∧ rf'.get .s1 = BitVec.ofNat 32 (remLen - 8) ∧
        rf'.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) ∧
        rf'.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧ stk' = stk)
      hlen (by decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        let r1 := rf0.set .a5 8#32
        have hE1 : evalAluBlock (kcHeadImg isC1) 0#32 1 0xc0 rf0 =
            some (0xc4, r1, [.fetch 0xc0#32 4]) := by
          have hi8 := sw32 8, 8#32
          simp only [evalAluBlock, show (0xc0 : Nat) < (kcHeadImg isC1).size by omega, ↓reduceIte,
            fetch_kcHead_0xc0 isC1, stepFlatOp, ConstExpr.interp!, hi8, RegFile.get_x0,
            BitVec.zero_add, List.cons_append, List.nil_append, r1]
        rw [show (0x00c0#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0xc0 by decide]
        refine kc_evalAlu_head hE1 ?_
        refine kc_blt_head (by omega) (fetch_kcHead_0xc4 isC1) (fun _ => by decide) ?_
        dsimp only
        have hs1r1 : r1.get .s1 = BitVec.ofNat 32 remLen :=
          rg_get hs10
        have ha5r1 : r1.get .a5 = 8#32 := rg_same
        have hsltF : (r1.get .s1).slt (r1.get .a5) = false := by
          rw [hs1r1, ha5r1, slt_ofNat_lt (by omega) (by decide)]
          simp [show ¬ (remLen < 8) by omega]
        rw [hsltF]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (0#32 + BitVec.ofNat 32 0xc4 + 4#32 : BitVec 32) =
            0#32 + BitVec.ofNat 32 0xc8 by decide]
        let r2 := r1.set .s1 (BitVec.ofNat 32 (remLen - 8))
        have hE2 : evalAluBlock (kcHeadImg isC1) 0#32 1 0xc8 r1 =
            some (0xcc, r2, [.fetch 0xc8#32 4]) := by
          have him8 : (-8 : Int64).toBitVec.setWidth 32 = (-8#32 : BitVec 32) := by decide
          have hsub : BitVec.ofNat 32 remLen + (-8#32 : BitVec 32) = BitVec.ofNat 32 (remLen - 8) :=
            by
            have h : BitVec.ofNat 32 remLen = BitVec.ofNat 32 (remLen - 8) + 8#32 := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega
            rw [h, BitVec.add_assoc, show (8#32 : BitVec 32) + (-8#32) = 0#32 by decide,
              BitVec.add_zero]
          simp only [evalAluBlock, show (0xc8 : Nat) < (kcHeadImg isC1).size by omega, ↓reduceIte,
            fetch_kcHead_0xc8 isC1, stepFlatOp, ConstExpr.interp!, him8, hs1r1, hsub,
            BitVec.zero_add, List.cons_append, List.nil_append, r2]
        refine kc_evalAlu_head hE2 ?_
        refine .done _ ⟨r2, stk, dm, _, rfl, rfl, ?_, hlen,
          ⟨bi_masks,
           rg_get hsp0,
           rg_same,
           rg_get htp0,
           rg_get ht20, rfl⟩, hdm⟩
        exact kc_safe_c isC1)
  exact ⟨cA, shA, pcsA, hA, hntA, hnpA, hpcA, hasBiMasksBio_of_regsEq hregsA hmA,
    (r_get hregsA, .sp, hspA), (r_get hregsA, .s1, hs1A),
    (r_get hregsA, .tp, htpA), (r_get hregsA, .t2, ht2A),
    himA, by rw [hstkA, hstA], hfifA, hevA, hfevA⟩

private theorem keccak_absorb_lane {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {st : KeccakState} {rateLanes lane remLen : Nat}
    (w0 w1 : BitVec 32) (hstLen : st.length = 25)
    (hrPos : 1 ≤ rateLanes) (hrLe : rateLanes ≤ 25) (hlane : lane < rateLanes)
    (hge8 : 8 ≤ remLen) (hremLt : remLen < 16384)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0x00c0#32)
    (hm : HasBiMasksBio core₀.regs) (hsp : core₀.regs.get .sp = kStkBase)
    (hs1 : core₀.regs.get .s1 = BitVec.ofNat 32 remLen)
    (htp : core₀.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)))
    (ht2 : core₀.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)))
    (hbuf : HasBiBuf stk 8 (encodeCompState st))
    (hstk1 : stk[1]'(by rw [hbuf.stkLen]; omega) = BitVec.ofNat 32 rateLanes)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hempty : (sh₀.fifos.get (kcFifo isC1)).entries = [])
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    let st1 := xorLane st lane w0 w1
    let full := lane + 1 = rateLanes
    let stNext := if full then keccakF1600 st1 else st1
    let laneNext := if full then 0 else lane + 1
    ∃ core₁ sh₁ stk' ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [w0, w1] [] ops pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = 0x00c0#32 ∧
      HasBiMasksBio core₁.regs ∧ core₁.regs.get .sp = kStkBase ∧
      core₁.regs.get .s1 = BitVec.ofNat 32 (remLen - 8) ∧
      core₁.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + laneNext)) ∧
      core₁.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
      (sh₁.fifos.get (kcFifo isC1)).entries = [] ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
      ∃ hbuf' : HasBiBuf stk' 8 (encodeCompState stNext),
        (∀ i (hi : i < 244), (i < 8 ∨ 115 ≤ i) →
          stk'[i]'(by rw [hbuf'.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  intro st1 full stNext laneNext
  obtain ⟨cA, shA, _, hA, hntA, hnpA, hpcA, hmA, hspA, hs1A, htpA, ht2A, himA, hstkA,
      hfifA, hevA, hfevA⟩ :=
    keccak_absorb_lane_pre hbuf.stkLen hge8 hremLt hnt hnp hpc hm hsp hs1 htp ht2 him₀ hstk
  have hdec0 : ∃ d,
      bioDecode (bioFetchHalf (kcCid isC1) shA (0x00cc#32 &&& ~~~1#32))
        (bioFetchWord32 (kcCid isC1) shA (0x00cc#32 &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.size = 2 ∧ d.instr.op = .ADD .a0 .x0 (kcFifoReg isC1) := by
    cases isC1
    · exact ⟨_, bioDecode_at_kcHead (isC1 := false) himA (by decide) (by decide) (by decide) rfl,
        by decide, by decide, by decide⟩
    · exact ⟨_, bioDecode_at_kcHead (isC1 := true) himA (by decide) (by decide) (by decide) rfl,
        by decide, by decide, by decide⟩
  obtain ⟨d0, hd0, hwf0, hsz0, hop0⟩ := hdec0
  have ⟨hP0, hntP0, hnpP0, hpcP0, hempP0, himP0, hstkP0, hevP0, hfevP0⟩ :=
    keccakStream_hostPush_pop w0 hntA hnpA hpcA himA (by rw [hfifA]; exact hempty) hd0 hwf0
      (Or.inl hop0) (by decide) (by decide)
  let cP0 : BioCoreState := { cA with
    pc := ((0x00cc#32 &&& ~~~1#32) + BitVec.ofNat 32 d0.size) &&& ~~~1#32,
    regs := cA.regs.set .a0 w0 }
  let fP0 := shA.fifos.set (kcFifo isC1) (((shA.fifos.get (kcFifo isC1)).push w0).pop.2)
  let shP0 : BioSharedState := { shA with fifos := fP0 }
  have hpcP0' : cP0.pc = 0x00ce#32 := hpcP0.trans (by rw [hsz0]; decide)
  have hdec1 : ∃ d,
      bioDecode (bioFetchHalf (kcCid isC1) shP0 (0x00ce#32 &&& ~~~1#32))
        (bioFetchWord32 (kcCid isC1) shP0 (0x00ce#32 &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.size = 2 ∧ d.instr.op = .ADD .a1 .x0 (kcFifoReg isC1) := by
    cases isC1
    · exact ⟨_, bioDecode_at_kcHead (isC1 := false) himP0 (by decide) (by decide) (by decide) rfl,
        by decide, by decide, by decide⟩
    · exact ⟨_, bioDecode_at_kcHead (isC1 := true) himP0 (by decide) (by decide) (by decide) rfl,
        by decide, by decide, by decide⟩
  obtain ⟨d1, hd1, hwf1, hsz1, hop1⟩ := hdec1
  have ⟨hP1, hntP1, hnpP1, hpcP1, hempP1, himP1, hstkP1, hevP1, hfevP1⟩ :=
    keccakStream_hostPush_pop w1 hntP0 hnpP0 hpcP0' himP0 hempP0 hd1 hwf1
      (Or.inl hop1) (by decide) (by decide)
  let cP1 : BioCoreState := { cP0 with
    pc := ((0x00ce#32 &&& ~~~1#32) + BitVec.ofNat 32 d1.size) &&& ~~~1#32,
    regs := cP0.regs.set .a1 w1 }
  let fP1 := shP0.fifos.set (kcFifo isC1) (((shP0.fifos.get (kcFifo isC1)).push w1).pop.2)
  let shP1 : BioSharedState := { shP0 with fifos := fP1 }
  have hpcP1' : cP1.pc = 0x00d0#32 := hpcP1.trans (by rw [hsz1]; decide)
  have hstkP1' : readBioWords (kcCid isC1) shP1 kStkBase 244 = stk :=
    (hstkP1 244).trans ((hstkP0 244).trans hstkA)
  have hmBio : HasBiMasksBio cP1.regs :=
    ⟨by simpa [cP1, cP0, BioRegs.get, BioRegs.set] using hmA.1,
     by simpa [cP1, cP0, BioRegs.get, BioRegs.set] using hmA.2.1,
     by simpa [cP1, cP0, BioRegs.get, BioRegs.set] using hmA.2.2.1,
     by simpa [cP1, cP0, BioRegs.get, BioRegs.set] using hmA.2.2.2⟩
  have hspBio : cP1.regs.get .sp = kStkBase := by
    simpa [cP1, cP0, BioRegs.get, BioRegs.set] using hspA
  have hs1Bio : cP1.regs.get .s1 = BitVec.ofNat 32 (remLen - 8) := by
    simpa [cP1, cP0, BioRegs.get, BioRegs.set] using hs1A
  have htpBio : cP1.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) := by
    simpa [cP1, cP0, BioRegs.get, BioRegs.set] using htpA
  have ht2Bio : cP1.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) := by
    simpa [cP1, cP0, BioRegs.get, BioRegs.set] using ht2A
  have ha0Bio : cP1.regs.get .a0 = w0 := by simp [cP1, cP0, BioRegs.get, BioRegs.set]
  have ha1Bio : cP1.regs.get .a1 = w1 := by simp [cP1, cP0, BioRegs.get, BioRegs.set]
  by_cases hfull : lane + 1 = rateLanes
  · obtain ⟨cK, shK, stkK, _, hK, hntK, hnpK, hpcK, hspK, hs1K, himK, hstkK, hbufK, hpresK,
        hfifK, hevK, hfevK⟩ :=
      keccak_absorb_lane_full w0 w1 hstLen hrLe hlane hfull hntP1 hnpP1 hpcP1' hmBio hspBio
        hs1Bio htpBio ht2Bio ha0Bio ha1Bio hbuf himP1 hstkP1'
    obtain ⟨cB, shB, _, hB, hntB, hnpB, hpcB, hmB, hspB, hs1B, htpB, ht2B, himB, hstkB,
        hfifB, hevB, hfevB⟩ :=
      keccak_absorb_blkInit hbufK.stkLen hrPos hrLe hntK hnpK hpcK hspK hs1K
        ((hpresK 1 (by decide) (Or.inl (by decide))).trans hstk1) himK hstkK
    have htr := (((hA.trans hP0).trans hP1).trans hK).trans hB
    simp only [List.append_nil, List.nil_append, List.cons_append] at htr
    have hstEq : stNext = keccakF1600 st1 := by simp [stNext, full, hfull]
    have hlEq : laneNext = 0 := by simp [laneNext, full, hfull]
    rw [hstEq, hlEq]
    exact ⟨cB, shB, stkK, _, _, htr, hntB, hnpB, hpcB, hmB, hspB, hs1B, htpB, ht2B,
      by rw [hfifB, hfifK]; exact hempP1, himB, hstkB, hbufK, hpresK,
      hevB.trans (hevK.trans (hevP1.trans (hevP0.trans hevA))),
      hfevB.trans (hfevK.trans (hfevP1.trans (hfevP0.trans hfevA)))⟩
  · obtain ⟨cK, shK, stkK, _, hK, hntK, hnpK, hpcK, hmK, hspK, hs1K, htpK, ht2K, himK, hstkK,
        hbufK, hpresK, hfifK, hevK, hfevK⟩ :=
      keccak_absorb_lane_mid w0 w1 hstLen hrLe hlane hfull hntP1 hnpP1 hpcP1' hmBio hspBio
        hs1Bio htpBio ht2Bio ha0Bio ha1Bio hbuf himP1 hstkP1'
    have htr := ((hA.trans hP0).trans hP1).trans hK
    simp only [List.append_nil, List.nil_append, List.cons_append] at htr
    have hstEq : stNext = st1 := by simp [stNext, full, hfull]
    have hlEq : laneNext = lane + 1 := by simp [laneNext, full, hfull]
    rw [hstEq, hlEq]
    exact ⟨cK, shK, stkK, _, _, htr, hntK, hnpK, hpcK, hmK, hspK, hs1K, htpK, ht2K,
      by rw [hfifK]; exact hempP1, himK, hstkK, hbufK, hpresK,
      hevK.trans (hevP1.trans (hevP0.trans hevA)),
      hfevK.trans (hfevP1.trans (hfevP0.trans hfevA))⟩

/-! ## 4. Padded Tail Absorb (`0x00c0` → `kcPostAbsPc isC1` when `remLen < 8`) -/

private theorem absorb_tail_dom_select_ct {isC1 : Bool} {op rateLanes lane remLen : Nat}
    {r6 : RegFile 32} {dm : Mem 32} {trPre : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (hopLt : op < 5) (hno4 : isC1 = true → op ≠ 4)
    (hsfPre6 : KeccakLeakSafe isC1 trPre)
    (hm6 : HasBiMasks r6) (hsp6 : r6.get .sp = kStkBase)
    (hs16 : r6.get .s1 = BitVec.ofNat 32 remLen)
    (htp6 : r6.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)))
    (ht26 : r6.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)))
    (ha06 : r6.get .a0 = 0#32) (ha16 : r6.get .a1 = 0#32)
    (ht16 : r6.get .t1 = BitVec.ofNat 32 remLen <<< 3)
    (hgp6 : r6.get .gp = BitVec.ofNat 32 op) (ha56 : r6.get .a5 = 6#32)
    (hAfterDom : ∀ (rfD : RegFile 32) (trD : LeakTrace 32),
      KeccakLeakSafe isC1 trD → HasBiMasks rfD → rfD.get .sp = kStkBase →
      rfD.get .s1 = BitVec.ofNat 32 remLen →
      rfD.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) →
      rfD.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) →
      rfD.get .a0 = 0#32 → rfD.get .a1 = 0#32 →
      rfD.get .t1 = BitVec.ofNat 32 remLen <<< 3 →
      rfD.get .a5 = BitVec.ofNat 32 (kcDomByte op).toNat →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
        ⟨⟨{ regs := rfD, dmem := dm, csrs := {} },
          pcOf32 (0#32 + BitVec.ofNat 32 (if isC1 then 0xf4 else 0xfc))⟩, trD⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨{ regs := r6, dmem := dm, csrs := {} }, pcOf32 (0#32 + BitVec.ofNat 32 0xea)⟩, trPre⟩ := by
  let offSll : Nat := if isC1 then 0xf4 else 0xfc
  cases isC1
  · -- Core 0 (`0x00ea..0x00fc`): check `op == 4`, then `op < 2`, else `a5 := 31`
    have hf78 : fetchAtOff c0HeadImg 0xea = some (2, ⟨.ADDI .x27 .x0 (.int64 4)⟩) :=
      fetchAtOff_c0Head 78 (by decide)
    have hf79 : fetchAtOff c0HeadImg 0xec = some (4, ⟨.BEQ .gp .x27 (.int64 16)⟩) :=
      fetchAtOff_c0Head 79 (by decide)
    let r7 := r6.set .x27 4#32
    have hE7 : evalAluBlock c0HeadImg 0#32 1 0xea r6 = some (0xec, r7, [.fetch 0xea#32 2]) := by
      have hi4 := sw32 4, 4#32
      simp only [evalAluBlock, c0HeadImg_size, show (0xea : Nat) < 520 by decide, ↓reduceIte,
        hf78, stepFlatOp, ConstExpr.interp!, hi4, RegFile.get_x0, BitVec.zero_add,
        List.cons_append, List.nil_append, r7]
    refine kc_evalAlu_head (isC1 := false) hE7 ?_
    refine kc_beq_head (isC1 := false) (by simp [kcHeadImg, c0HeadImg_size]) hf79
      (fun _ => by decide) ?_
    dsimp only
    have hgp7 : r7.get .gp = BitVec.ofNat 32 op :=
      rg_get hgp6
    by_cases hop4 : op = 4
    · have hbeqT : (r7.get .gp == r7.get .x27) = true := by
        rw [hgp7, RegFile.get_set_same r6 (by decide), hop4]; rfl
      rw [hbeqT]; simp only [↓reduceIte]
      rw [show (0#32 + BitVec.ofNat 32 0xec + (16 : Int64).toBitVec.setWidth 32 : BitVec 32) =
          0#32 + BitVec.ofNat 32 offSll by decide]
      exact hAfterDom r7 _
        kc_safe
        bi_masks
        (rg_get hsp6)
        (rg_get hs16)
        (rg_get htp6)
        (rg_get ht26)
        (rg_get ha06)
        (rg_get ha16)
        (rg_get ht16)
        (by rw [RegFile.get_set_of_ne _ (by decide), ha56]; simp [kcDomByte, hop4])
    · have hbeqF : (r7.get .gp == r7.get .x27) = false := by
        rw [hgp7, RegFile.get_set_same r6 (by decide), beq_eq_false_iff_ne]
        intro h; have hn := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at hn; omega
      rw [hbeqF]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (0#32 + BitVec.ofNat 32 0xec + 4#32 : BitVec 32) =
          0#32 + BitVec.ofNat 32 0xf0 by decide]
      have hf80 : fetchAtOff c0HeadImg 0xf0 = some (4, ⟨.ADDI .x27 .x0 (.int64 2)⟩) :=
        fetchAtOff_c0Head 80 (by decide)
      have hf81 : fetchAtOff c0HeadImg 0xf4 = some (4, ⟨.BLT .gp .x27 (.int64 8)⟩) :=
        fetchAtOff_c0Head 81 (by decide)
      let r8 := r7.set .x27 2#32
      have hE8 : evalAluBlock c0HeadImg 0#32 1 0xf0 r7 = some (0xf4, r8, [.fetch 0xf0#32 4]) := by
        have hi2 := sw32 2, 2#32
        simp only [evalAluBlock, c0HeadImg_size, show (0xf0 : Nat) < 520 by decide, ↓reduceIte,
          hf80, stepFlatOp, ConstExpr.interp!, hi2, RegFile.get_x0, BitVec.zero_add,
          List.cons_append, List.nil_append, r8]
      refine kc_evalAlu_head (isC1 := false) hE8 ?_
      refine kc_blt_head (isC1 := false) (by simp [kcHeadImg, c0HeadImg_size]) hf81
        (fun _ => by decide) ?_
      dsimp only
      have hgp8 : r8.get .gp = BitVec.ofNat 32 op :=
        rg_get hgp7
      have hltEq : (r8.get .gp).slt (r8.get .x27) = decide (op < 2) := by
        rw [hgp8, RegFile.get_set_same r7 (by decide), slt_ofNat_lt (by omega) (by decide)]
      have hm8 : HasBiMasks r8 :=
        bi_masks
      have hsp8 : r8.get .sp = kStkBase :=
        rg_get hsp6
      have hs18 : r8.get .s1 = BitVec.ofNat 32 remLen :=
        rg_get hs16
      have htp8 : r8.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) :=
        rg_get htp6
      have ht28 : r8.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) :=
        rg_get ht26
      have ha08 : r8.get .a0 = 0#32 :=
        rg_get ha06
      have ha18 : r8.get .a1 = 0#32 :=
        rg_get ha16
      have ht18 : r8.get .t1 = BitVec.ofNat 32 remLen <<< 3 :=
        rg_get ht16
      by_cases hlt2 : op < 2
      · rw [hltEq, show decide (op < 2) = true by simp [hlt2]]; simp only [↓reduceIte]
        rw [show (0#32 + BitVec.ofNat 32 0xf4 + (8 : Int64).toBitVec.setWidth 32 : BitVec 32) =
            0#32 + BitVec.ofNat 32 offSll by decide]
        exact hAfterDom r8 _
          kc_safe
          hm8 hsp8 hs18 htp8 ht28 ha08 ha18 ht18
          (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha56]
              have h01 : op = 0 ∨ op = 1 := by omega
              rcases h01 with rfl | rfl <;> decide)
      · rw [hltEq, show decide (op < 2) = false by simp [hlt2]]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (0#32 + BitVec.ofNat 32 0xf4 + 4#32 : BitVec 32) =
            0#32 + BitVec.ofNat 32 0xf8 by decide]
        have hf82 : fetchAtOff c0HeadImg 0xf8 = some (4, ⟨.ADDI .a5 .x0 (.int64 31)⟩) :=
          fetchAtOff_c0Head 82 (by decide)
        let r9 := r8.set .a5 31#32
        have hE9 : evalAluBlock c0HeadImg 0#32 1 0xf8 r8 =
            some (0xfc, r9, [.fetch 0xf8#32 4]) := by
          have hi31 := sw32 31, 31#32
          simp only [evalAluBlock, c0HeadImg_size, show (0xf8 : Nat) < 520 by decide,
            ↓reduceIte, hf82, stepFlatOp, ConstExpr.interp!, hi31, RegFile.get_x0,
            BitVec.zero_add, List.cons_append, List.nil_append, r9]
        refine kc_evalAlu_head (isC1 := false) hE9 ?_
        exact hAfterDom r9 _
          kc_safe
          bi_masks
          (rg_get hsp8)
          (rg_get hs18)
          (rg_get htp8)
          (rg_get ht28)
          (rg_get ha08)
          (rg_get ha18)
          (rg_get ht18)
          (by rw [RegFile.get_set_same r8 (by decide)]
              have hne : ¬ (op = 0 ∨ op = 1 ∨ op = 4) := by omega
              simp [kcDomByte, hne])
  · -- Core 1 (`0x00ea..0x00f4`): check `op < 2`, else `a5 := 31`
    have hopNe4 : op ≠ 4 := hno4 rfl
    have hf77 : fetchAtOff c1HeadImg 0xea = some (2, ⟨.ADDI .x27 .x0 (.int64 2)⟩) :=
      fetchAtOff_c1Head 77 (by decide)
    have hf78 : fetchAtOff c1HeadImg 0xec = some (4, ⟨.BLT .gp .x27 (.int64 8)⟩) :=
      fetchAtOff_c1Head 78 (by decide)
    let r7 := r6.set .x27 2#32
    have hE7 : evalAluBlock c1HeadImg 0#32 1 0xea r6 = some (0xec, r7, [.fetch 0xea#32 2]) := by
      have hi2 := sw32 2, 2#32
      simp only [evalAluBlock, c1HeadImg_size, show (0xea : Nat) < 380 by decide, ↓reduceIte,
        hf77, stepFlatOp, ConstExpr.interp!, hi2, RegFile.get_x0, BitVec.zero_add,
        List.cons_append, List.nil_append, r7]
    refine kc_evalAlu_head (isC1 := true) hE7 ?_
    refine kc_blt_head (isC1 := true) (by simp [kcHeadImg, c1HeadImg_size]) hf78
      (fun _ => by decide) ?_
    dsimp only
    have hgp7 : r7.get .gp = BitVec.ofNat 32 op :=
      rg_get hgp6
    have hltEq : (r7.get .gp).slt (r7.get .x27) = decide (op < 2) := by
      rw [hgp7, RegFile.get_set_same r6 (by decide), slt_ofNat_lt (by omega) (by decide)]
    have hm7 : HasBiMasks r7 := bi_masks
    have hsp7 : r7.get .sp = kStkBase := rg_get hsp6
    have hs17 : r7.get .s1 = BitVec.ofNat 32 remLen :=
      rg_get hs16
    have htp7 : r7.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) :=
      rg_get htp6
    have ht27 : r7.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) :=
      rg_get ht26
    have ha07 : r7.get .a0 = 0#32 := rg_get ha06
    have ha17 : r7.get .a1 = 0#32 := rg_get ha16
    have ht17 : r7.get .t1 = BitVec.ofNat 32 remLen <<< 3 :=
      rg_get ht16
    by_cases hlt2 : op < 2
    · rw [hltEq, show decide (op < 2) = true by simp [hlt2]]; simp only [↓reduceIte]
      rw [show (0#32 + BitVec.ofNat 32 0xec + (8 : Int64).toBitVec.setWidth 32 : BitVec 32) =
          0#32 + BitVec.ofNat 32 offSll by decide]
      exact hAfterDom r7 _
        kc_safe
        hm7 hsp7 hs17 htp7 ht27 ha07 ha17 ht17
        (by rw [RegFile.get_set_of_ne _ (by decide), ha56]
            have h01 : op = 0 ∨ op = 1 := by omega
            rcases h01 with rfl | rfl <;> decide)
    · rw [hltEq, show decide (op < 2) = false by simp [hlt2]]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (0#32 + BitVec.ofNat 32 0xec + 4#32 : BitVec 32) =
          0#32 + BitVec.ofNat 32 0xf0 by decide]
      have hf79 : fetchAtOff c1HeadImg 0xf0 = some (4, ⟨.ADDI .a5 .x0 (.int64 31)⟩) :=
        fetchAtOff_c1Head 79 (by decide)
      let r8 := r7.set .a5 31#32
      have hE8 : evalAluBlock c1HeadImg 0#32 1 0xf0 r7 = some (0xf4, r8, [.fetch 0xf0#32 4]) := by
        have hi31 := sw32 31, 31#32
        simp only [evalAluBlock, c1HeadImg_size, show (0xf0 : Nat) < 380 by decide, ↓reduceIte,
          hf79, stepFlatOp, ConstExpr.interp!, hi31, RegFile.get_x0, BitVec.zero_add,
          List.cons_append, List.nil_append, r8]
      refine kc_evalAlu_head (isC1 := true) hE8 ?_
      exact hAfterDom r8 _
        kc_safe
        bi_masks
        (rg_get hsp7)
        (rg_get hs17)
        (rg_get htp7)
        (rg_get ht27)
        (rg_get ha07)
        (rg_get ha17)
        (rg_get ht17)
        (by rw [RegFile.get_set_same r7 (by decide)]
            have hne : ¬ (op = 0 ∨ op = 1 ∨ op = 4) := by omega
            simp [kcDomByte, hne])

private theorem keccak_absorb_tail_dom {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {op rateLanes lane remLen : Nat}
    (hlen : stk.length = 244) (hop : op < 5) (hno4 : isC1 = true → op ≠ 4) (hrem : remLen < 8)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0x00c0#32)
    (hm : HasBiMasksBio core₀.regs) (hsp : core₀.regs.get .sp = kStkBase)
    (hs1 : core₀.regs.get .s1 = BitVec.ofNat 32 remLen)
    (htp : core₀.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)))
    (ht2 : core₀.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)))
    (hstk2 : stk[2]'(by rw [hlen]; omega) = BitVec.ofNat 32 op)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    let domShift : BitVec 32 := BitVec.ofNat 32 (kcDomByte op).toNat <<< (8 * (remLen % 4))
    let tgtPc : BitVec 32 :=
      if 4 ≤ remLen then (if isC1 then 0x0100#32 else 0x0108#32)
      else (if isC1 then 0x0114#32 else 0x011c#32)
    ∃ core₁ sh₁ pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = tgtPc ∧
      HasBiMasksBio core₁.regs ∧ core₁.regs.get .sp = kStkBase ∧
      core₁.regs.get .s1 = BitVec.ofNat 32 remLen ∧
      core₁.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) ∧
      core₁.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
      core₁.regs.get .a0 = 0#32 ∧ core₁.regs.get .a1 = 0#32 ∧
      core₁.regs.get .t1 = domShift ∧ core₁.regs.get .a5 = 4#32 ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  intro domShift tgtPc
  let rf0 := core₀.toScratchRegFile
  have hm0 : HasBiMasks rf0 := hasBiMasks_of_bio hm
  have hsp0 : rf0.get .sp = kStkBase := rf_bio core₀, hsp
  have hs10 : rf0.get .s1 = BitVec.ofNat 32 remLen :=
    rf_bio core₀, hs1
  have htp0 : rf0.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) :=
    rf_bio core₀, htp
  have ht20 : rf0.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) :=
    rf_bio core₀, ht2
  have hszH : 0x108 ≤ (kcHeadImg isC1).size := by
    cases isC1 <;> simp [kcHeadImg, c0HeadImg_size, c1HeadImg_size]
  have htgtEv : tgtPc.toNat % 2 = 0 := by
    dsimp only [tgtPc]; by_cases h4 : 4 ≤ remLen <;> simp only [h4, ↓reduceIte] <;>
      cases isC1 <;> decide
  obtain ⟨c1, sh1, rf1, stk1, pcs, hStr, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
      ⟨hm1, hsp1, hs11, htp1, ht21, ha01, ha11, ht11, ha51, hst1⟩, hfif1, hev1, hfev1⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := tgtPc)
      (Post := fun rf' stk' =>
        HasBiMasks rf' ∧ rf'.get .sp = kStkBase ∧ rf'.get .s1 = BitVec.ofNat 32 remLen ∧
        rf'.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) ∧
        rf'.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
        rf'.get .a0 = 0#32 ∧ rf'.get .a1 = 0#32 ∧ rf'.get .t1 = domShift ∧
        rf'.get .a5 = 4#32 ∧ stk' = stk)
      hlen (by decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        have hfLi8 : fetchAtOff (kcHeadImg isC1) 0xc0 = some (4, ⟨.ADDI .a5 .x0 (.int64 8)⟩) :=
          hf_head isC1, 63, 62
        have hfBlt8 : fetchAtOff (kcHeadImg isC1) 0xc4 = some (4, ⟨.BLT .s1 .a5 (.int64 24)⟩) :=
          hf_head isC1, 64, 63
        let r1 := rf0.set .a5 8#32
        have hE1 : evalAluBlock (kcHeadImg isC1) 0#32 1 0xc0 rf0 =
            some (0xc4, r1, [.fetch 0xc0#32 4]) := by
          have hi8 := sw32 8, 8#32
          simp only [evalAluBlock, show (0xc0 : Nat) < (kcHeadImg isC1).size by omega, ↓reduceIte,
            hfLi8, stepFlatOp, ConstExpr.interp!, hi8, RegFile.get_x0, BitVec.zero_add,
            List.cons_append, List.nil_append, r1]
        rw [show (0x00c0#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0xc0 by decide]
        refine kc_evalAlu_head hE1 ?_
        refine kc_blt_head (by omega) hfBlt8 (fun _ => by decide) ?_
        dsimp only
        have hs1r1 : r1.get .s1 = BitVec.ofNat 32 remLen :=
          rg_get hs10
        have hsltT : (r1.get .s1).slt (r1.get .a5) = true := by
          rw [hs1r1, RegFile.get_set_same rf0 (by decide), slt_ofNat_lt (by omega) (by decide)]
          simp [hrem]
        rw [hsltT]; simp only [↓reduceIte]
        rw [show (0#32 + BitVec.ofNat 32 0xc4 + (24 : Int64).toBitVec.setWidth 32 : BitVec 32) =
            0#32 + BitVec.ofNat 32 0xdc by decide]
        -- `0x00dc..0x00e8`: `a0:=0; a1:=0; t1:=s1<<<3; gp:=stk[2]; a5:=6`
        have hfA0 : fetchAtOff (kcHeadImg isC1) 0xdc = some (2, ⟨.ADDI .a0 .x0 (.int64 0)⟩) :=
          hf_head isC1, 73, 72
        have hfA1 : fetchAtOff (kcHeadImg isC1) 0xde = some (2, ⟨.ADDI .a1 .x0 (.int64 0)⟩) :=
          hf_head isC1, 74, 73
        have hfSh3 : fetchAtOff (kcHeadImg isC1) 0xe0 = some (4, ⟨.SLLI .t1 .s1 3⟩) :=
          hf_head isC1, 75, 74
        have hfLwOp : fetchAtOff (kcHeadImg isC1) 0xe4 = some (4, ⟨.LW .gp ⟨.sp, .int64 8⟩⟩) :=
          hf_head isC1, 76, 75
        have hfLi6 : fetchAtOff (kcHeadImg isC1) 0xe8 = some (2, ⟨.ADDI .a5 .x0 (.int64 6)⟩) :=
          hf_head isC1, 77, 76
        let r2 := r1.set .a0 0#32
        let r3 := r2.set .a1 0#32
        let r4 := r3.set .t1 (BitVec.ofNat 32 remLen <<< 3)
        let r5 := r4.set .gp (BitVec.ofNat 32 op)
        let r6 := r5.set .a5 6#32
        let tr6 : LeakTrace 32 :=
          [.fetch 0xdc#32 2, .fetch 0xde#32 2, .fetch 0xe0#32 4, .fetch 0xe4#32 4,
           .load (kStkBase + 8#32) .W32, .fetch 0xe8#32 2]
        have hE6 : evalAutoBlock (kcHeadImg isC1) 0#32 kStkBase (kcRoBase isC1)
            (fun i _ => if i = 3 then .stk 2 else .none) 5 0 0xdc r1 stk sharedRodataWords =
            some (0xea, r6, stk, tr6) := by
          have hi0 := sw32 0, 0#32
          have hi8 := sw32 8, 8#32
          have hi6 := sw32 6, 6#32
          have ha8 : (kStkBase + 8#32 == kStkBase + BitVec.ofNat 32 (4 * 2)) = true := by decide
          have hs13 : r3.get .s1 = BitVec.ofNat 32 remLen :=
            rg_get hs1r1
          have hsp4 : r4.get .sp = kStkBase :=
            rg_get hsp0
          simp only [evalAutoBlock, show (0xdc : Nat) < (kcHeadImg isC1).size by omega,
            show (0xdc + 2 : Nat) < (kcHeadImg isC1).size by omega,
            show (0xdc + 2 + 2 : Nat) < (kcHeadImg isC1).size by omega,
            show (0xdc + 2 + 2 + 4 : Nat) < (kcHeadImg isC1).size by omega,
            show (0xdc + 2 + 2 + 4 + 4 : Nat) < (kcHeadImg isC1).size by omega,
            show (2 : Nat) < 244 by decide, show (3 : Nat) < 32 by decide, hfA0, hfA1, hfSh3,
            hfLwOp, hfLi6, stepFlatOp, MemExpr.eval, ConstExpr.interp!, hi0, hi8, hi6, ha8, hlen,
            hstk2, RegFile.get_x0, BitVec.zero_add, show r1.set .a0 0#32 = r2 from rfl,
            show r2.set .a1 0#32 = r3 from rfl, hs13,
            show r3.set .t1 (BitVec.ofNat 32 remLen <<< 3) = r4 from rfl, hsp4,
            show r4.set .gp (BitVec.ofNat 32 op) = r5 from rfl, ↓reduceIte, ↓reduceDIte,
            List.cons_append, List.nil_append, r6, tr6]
        refine kc_evalAuto_head hlen hdm hE6 fun dm6 hdm6 => ?_
        -- Common continuation from `offSll = if isC1 then 0xf4 else 0xfc`: `sll t1, a5, t1; li a5,
        -- 4; blt s1, a5, +24`
        let offSll : Nat := if isC1 then 0xf4 else 0xfc
        have hAfterDom : ∀ (rfD : RegFile 32) (trD : LeakTrace 32),
            KeccakLeakSafe isC1 trD → HasBiMasks rfD → rfD.get .sp = kStkBase →
            rfD.get .s1 = BitVec.ofNat 32 remLen →
            rfD.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) →
            rfD.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) →
            rfD.get .a0 = 0#32 → rfD.get .a1 = 0#32 →
            rfD.get .t1 = BitVec.ofNat 32 remLen <<< 3 →
            rfD.get .a5 = BitVec.ofNat 32 (kcDomByte op).toNat →
            Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32)
              (fun st => ∃ regs' stk' dm' Δ,
                st.ms = ⟨{ regs := regs', dmem := dm', csrs := {} }, pcOf32 tgtPc⟩ ∧
                st.leak = Δ ∧ KeccakLeakSafe isC1 Δ ∧ stk'.length = 244 ∧
                (HasBiMasks regs' ∧ regs'.get .sp = kStkBase ∧
                  regs'.get .s1 = BitVec.ofNat 32 remLen ∧
                  regs'.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) ∧
                  regs'.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
                  regs'.get .a0 = 0#32 ∧ regs'.get .a1 = 0#32 ∧
                  regs'.get .t1 = domShift ∧ regs'.get .a5 = 4#32 ∧ stk' = stk) ∧
                (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
                  Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R))
              ⟨⟨{ regs := rfD, dmem := dm6, csrs := {} }, pcOf32 (0#32 + BitVec.ofNat 32 offSll)⟩,
                trD⟩ := by
          intro rfD trD hsfD hmD hspD hs1D htpD ht2D ha0D ha1D ht1D ha5D
          have hfSll : fetchAtOff (kcHeadImg isC1) offSll = some (4, ⟨.SLL .t1 .a5 .t1⟩) :=
            hf_head isC1, 83, 80
          have hfLi4 : fetchAtOff (kcHeadImg isC1) (offSll + 4) =
              some (4, ⟨.ADDI .a5 .x0 (.int64 4)⟩) := hf_head isC1, 84, 81
          have hfBlt4 : fetchAtOff (kcHeadImg isC1) (offSll + 8) =
              some (4, ⟨.BLT .s1 .a5 (.int64 24)⟩) := hf_head isC1, 85, 82
          have hshMod : (BitVec.ofNat 32 remLen <<< 3).toNat % 32 = 8 * (remLen % 4) := by
            simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
          let rfS1 := rfD.set .t1 domShift
          let rfS2 := rfS1.set .a5 4#32
          have hES : evalAluBlock (kcHeadImg isC1) 0#32 2 offSll rfD =
              some (offSll + 8, rfS2,
                [.fetch (BitVec.ofNat 32 offSll) 4, .fetch (BitVec.ofNat 32 (offSll + 4)) 4]) := by
            have hi4 := sw32 4, 4#32
            have hlt1 : offSll < (kcHeadImg isC1).size := by
              cases isC1 <;> simp [offSll, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
            have hlt2 : offSll + 4 < (kcHeadImg isC1).size := by
              cases isC1 <;> simp [offSll, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
            have hadd0 : (0#32 : BitVec 32) + BitVec.ofNat 32 offSll = BitVec.ofNat 32 offSll :=
              BitVec.zero_add _
            have hadd4 : (0#32 : BitVec 32) + BitVec.ofNat 32 (offSll + 4) =
                BitVec.ofNat 32 (offSll + 4) := BitVec.zero_add _
            simp only [evalAluBlock, hlt1, hlt2, ↓reduceIte, hfSll, hfLi4, stepFlatOp,
              ConstExpr.interp!, hi4, ha5D, ht1D, hshMod, RegFile.get_x0, BitVec.zero_add,
              hadd0, hadd4, List.cons_append, List.nil_append, rfS1, rfS2, domShift]
          refine kc_evalAlu_head hES ?_
          refine kc_blt_head (by
            cases isC1 <;> simp [offSll, kcHeadImg, c0HeadImg_size, c1HeadImg_size])
            hfBlt4 (fun _ => by cases isC1 <;> decide) ?_
          dsimp only
          have hs1S2 : rfS2.get .s1 = BitVec.ofNat 32 remLen :=
            rg_get hs1D
          have ha5S2 : rfS2.get .a5 = 4#32 := rg_same
          have hpcOut : (if (rfS2.get .s1).slt (rfS2.get .a5) = true then
              0#32 + BitVec.ofNat 32 (offSll + 8) + (24 : Int64).toBitVec.setWidth 32
              else 0#32 + BitVec.ofNat 32 (offSll + 8) + 4#32) = tgtPc := by
            rw [hs1S2, ha5S2, slt_ofNat_lt (by omega) (by decide)]
            dsimp only [tgtPc, offSll]
            by_cases h4 : 4 ≤ remLen
            · simp only [h4, show ¬ (remLen < 4) by omega, decide_false, Bool.false_eq_true,
                ↓reduceIte]; cases isC1 <;> decide
            · simp only [h4, show remLen < 4 by omega, decide_true, ↓reduceIte]
              cases isC1 <;> decide
          rw [hpcOut]
          refine .done _ ⟨rfS2, stk, dm6, _, rfl, rfl, ?_, hlen,
            ⟨bi_masks,
             rg_get hspD,
             hs1S2,
             rg_get htpD,
             rg_get ht2D,
             rg_get ha0D,
             rg_get ha1D,
             rg_same,
             ha5S2, rfl⟩, hdm6⟩
          exact kc_safe_c isC1
        -- Domain selection at `0x00ea` → `offSll`
        have hm6 : HasBiMasks r6 :=
          bi_masks
        have hsp6 : r6.get .sp = kStkBase := rg_get hsp0
        have hs16 : r6.get .s1 = BitVec.ofNat 32 remLen := rg_get hs10
        have htp6 : r6.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) := rg_get htp0
        have ht26 : r6.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) := rg_get ht20
        have ha06 : r6.get .a0 = 0#32 := rg_same
        have ha16 : r6.get .a1 = 0#32 := rg_same
        have ht16 : r6.get .t1 = BitVec.ofNat 32 remLen <<< 3 := rg_same
        have hgp6 : r6.get .gp = BitVec.ofNat 32 op :=
          rg_same
        have ha56 : r6.get .a5 = 6#32 := rg_same
        have hsfPre6 : KeccakLeakSafe isC1
            ([] ++ [.fetch 0xc0#32 4] ++ [.fetch (0#32 + BitVec.ofNat 32 0xc4) 4, .branch true] ++
              tr6) :=
          kc_safe_c isC1
        exact absorb_tail_dom_select_ct hop hno4 hsfPre6 hm6 hsp6 hs16 htp6 ht26 ha06 ha16 ht16
          hgp6 ha56 hAfterDom)
  exact ⟨c1, sh1, pcs, hStr, hnt1, hnp1, hpc1, hasBiMasksBio_of_regsEq hregs1 hm1,
    (r_get hregs1, .sp, hsp1), (r_get hregs1, .s1, hs11),
    (r_get hregs1, .tp, htp1), (r_get hregs1, .t2, ht21),
    (r_get hregs1, .a0, ha01), (r_get hregs1, .a1, ha11),
    (r_get hregs1, .t1, ht11), (r_get hregs1, .a5, ha51),
    him1, by rw [hstk1, hst1], hfif1, hev1, hfev1⟩

private theorem absorb_tail_xor1j {isC1 : Bool} {stk : List (BitVec 32)}
    {rateLanes lane : Nat} {t1Val : BitVec 32} (hlen : stk.length = 244)
    (cX : BioCoreState) (shX : BioSharedState) (a0v a1v : BitVec 32)
    (hntX : cX.trapped = false) (hnpX : cX.pendingWb = none)
    (hpcX : cX.pc = (if isC1 then 0x010c#32 else 0x0114#32))
    (hmX : HasBiMasksBio cX.regs) (hspX : cX.regs.get .sp = kStkBase)
    (htpX : cX.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)))
    (ht2X : cX.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)))
    (ha0X : cX.regs.get .a0 = a0v) (ha1X : cX.regs.get .a1 = a1v)
    (ht1X : cX.regs.get .t1 = t1Val)
    (himX : KeccakImemLoaded isC1 shX.imems)
    (hstkX : readBioWords (kcCid isC1) shX kStkBase 244 = stk) :
    ∃ cF shF pcsF,
      KeccakStreamExec isC1 cX shX cF shF [] [] [] pcsF ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = (if isC1 then 0x0120#32 else 0x0128#32) ∧
      HasBiMasksBio cF.regs ∧ cF.regs.get .sp = kStkBase ∧
      cF.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) ∧
      cF.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
      cF.regs.get .a0 = a0v ∧ cF.regs.get .a1 = a1v ^^^ t1Val ∧
      KeccakImemLoaded isC1 shF.imems ∧ readBioWords (kcCid isC1) shF kStkBase 244 = stk ∧
      shF.fifos = shX.fifos ∧ shF.eventBits = shX.eventBits ∧
      shF.fifoEvents = shX.fifoEvents := by
  let offPad : BitVec 32 := if isC1 then 0x0120#32 else 0x0128#32
  let rfX := cX.toScratchRegFile
  have hmXr : HasBiMasks rfX := hasBiMasks_of_bio hmX
  have ha1Xr : rfX.get .a1 = a1v := rf_bio cX, ha1X
  have ht1Xr : rfX.get .t1 = t1Val := rf_bio cX, ht1X
  let offX : Nat := if isC1 then 0x10c else 0x114
  obtain ⟨cF, shF, rfF, stkF, pcsF, hF, hntF, hnpF, hpcF, hregsF, _, _, himF, hstkF, _,
      ⟨hmF, hspF, htpF, ht2F, ha0F, ha1F, hstF⟩, hfifF, hevF, hfevF⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := offPad)
      (Post := fun rf' stk' =>
        HasBiMasks rf' ∧ rf'.get .sp = kStkBase ∧
        rf'.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) ∧
        rf'.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
        rf'.get .a0 = a0v ∧ rf'.get .a1 = a1v ^^^ t1Val ∧ stk' = stk)
      hlen (by cases isC1 <;> decide) hntX hnpX hpcX himX hstkX (fun dm R hdm => by
        have hfXor : fetchAtOff (kcHeadImg isC1) offX = some (4, ⟨.XOR .a1 .a1 .t1⟩) :=
          hf_head isC1, 89, 86
        have hfJ : fetchAtOff (kcHeadImg isC1) (offX + 4) =
            some (4, ⟨.JAL .x0 (.int64 16)⟩) := hf_head isC1, 90, 87
        let r1 := rfX.set .a1 (a1v ^^^ t1Val)
        have hE : evalAluBlock (kcHeadImg isC1) 0#32 1 offX rfX =
            some (offX + 4, r1, [.fetch (BitVec.ofNat 32 offX) 4]) := by
          have hlt : offX < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [offX, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          simp only [evalAluBlock, hlt, ↓reduceIte, hfXor, stepFlatOp, ha1Xr, ht1Xr,
            BitVec.zero_add, List.cons_append, List.nil_append, r1]
        rw [show (if isC1 then (0x010c#32 : BitVec 32) else 0x0114#32) =
            0#32 + BitVec.ofNat 32 offX by cases isC1 <;> decide]
        refine kc_evalAlu_head hE ?_
        refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1)
          (by cases isC1 <;> simp [offX, kcHeadImg, c0HeadImg_size, c1HeadImg_size])
          hfJ (by cases isC1 <;> decide) ?_
        rw [RegFile.set_x0, show (0#32 + BitVec.ofNat 32 (offX + 4) +
            (16 : Int64).toBitVec.setWidth 32 : BitVec 32) = offPad by cases isC1 <;> decide]
        refine .done _ ⟨r1, stk, dm, _, rfl, rfl, ?_, hlen,
          ⟨bi_masks,
           rg_get (rf_bio cX, hspX),
           rg_get (rf_bio cX, htpX),
           rg_get (rf_bio cX, ht2X),
           rg_get (rf_bio cX, ha0X),
           rg_same, rfl⟩, hdm⟩
        exact kc_safe_c isC1)
  exact ⟨cF, shF, pcsF, hF, hntF, hnpF, hpcF, hasBiMasksBio_of_regsEq hregsF hmF,
    (r_get hregsF, .sp, hspF), (r_get hregsF, .tp, htpF),
    (r_get hregsF, .t2, ht2F), (r_get hregsF, .a0, ha0F),
    (r_get hregsF, .a1, ha1F), himF, by rw [hstkF, hstF], hfifF, hevF, hfevF⟩

private theorem absorb_tail_xor0 {isC1 : Bool} {stk : List (BitVec 32)}
    {rateLanes lane : Nat} {t1Val : BitVec 32} (hlen : stk.length = 244)
    (cX : BioCoreState) (shX : BioSharedState) (a0v : BitVec 32)
    (hntX : cX.trapped = false) (hnpX : cX.pendingWb = none)
    (hpcX : cX.pc = (if isC1 then 0x011c#32 else 0x0124#32))
    (hmX : HasBiMasksBio cX.regs) (hspX : cX.regs.get .sp = kStkBase)
    (htpX : cX.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)))
    (ht2X : cX.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)))
    (ha0X : cX.regs.get .a0 = a0v) (ha1X : cX.regs.get .a1 = 0#32)
    (ht1X : cX.regs.get .t1 = t1Val)
    (himX : KeccakImemLoaded isC1 shX.imems)
    (hstkX : readBioWords (kcCid isC1) shX kStkBase 244 = stk) :
    ∃ cF shF pcsF,
      KeccakStreamExec isC1 cX shX cF shF [] [] [] pcsF ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = (if isC1 then 0x0120#32 else 0x0128#32) ∧
      HasBiMasksBio cF.regs ∧ cF.regs.get .sp = kStkBase ∧
      cF.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) ∧
      cF.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
      cF.regs.get .a0 = a0v ^^^ t1Val ∧ cF.regs.get .a1 = 0#32 ∧
      KeccakImemLoaded isC1 shF.imems ∧ readBioWords (kcCid isC1) shF kStkBase 244 = stk ∧
      shF.fifos = shX.fifos ∧ shF.eventBits = shX.eventBits ∧
      shF.fifoEvents = shX.fifoEvents := by
  let offPad : BitVec 32 := if isC1 then 0x0120#32 else 0x0128#32
  let rfX := cX.toScratchRegFile
  have hmXr : HasBiMasks rfX := hasBiMasks_of_bio hmX
  have ha0Xr : rfX.get .a0 = a0v := rf_bio cX, ha0X
  have ht1Xr : rfX.get .t1 = t1Val := rf_bio cX, ht1X
  let offX : Nat := if isC1 then 0x11c else 0x124
  obtain ⟨cF, shF, rfF, stkF, pcsF, hF, hntF, hnpF, hpcF, hregsF, _, _, himF, hstkF, _,
      ⟨hmF, hspF, htpF, ht2F, ha0F, ha1F, hstF⟩, hfifF, hevF, hfevF⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := offPad)
      (Post := fun rf' stk' =>
        HasBiMasks rf' ∧ rf'.get .sp = kStkBase ∧
        rf'.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) ∧
        rf'.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
        rf'.get .a0 = a0v ^^^ t1Val ∧ rf'.get .a1 = 0#32 ∧ stk' = stk)
      hlen (by cases isC1 <;> decide) hntX hnpX hpcX himX hstkX (fun dm R hdm => by
        have hfXor : fetchAtOff (kcHeadImg isC1) offX = some (4, ⟨.XOR .a0 .a0 .t1⟩) :=
          hf_head isC1, 93, 90
        let r1 := rfX.set .a0 (a0v ^^^ t1Val)
        have hE : evalAluBlock (kcHeadImg isC1) 0#32 1 offX rfX =
            some (offX + 4, r1, [.fetch (BitVec.ofNat 32 offX) 4]) := by
          have hlt : offX < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [offX, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          simp only [evalAluBlock, hlt, ↓reduceIte, hfXor, stepFlatOp, ha0Xr, ht1Xr,
            BitVec.zero_add, List.cons_append, List.nil_append, r1]
        rw [show (if isC1 then (0x011c#32 : BitVec 32) else 0x0124#32) =
            0#32 + BitVec.ofNat 32 offX by cases isC1 <;> decide]
        refine kc_evalAlu_head hE ?_
        rw [show (0#32 + BitVec.ofNat 32 (offX + 4) : BitVec 32) = offPad by cases isC1 <;> decide]
        refine .done _ ⟨r1, stk, dm, _, rfl, rfl, ?_, hlen,
          ⟨bi_masks,
           rg_get (rf_bio cX, hspX),
           rg_get (rf_bio cX, htpX),
           rg_get (rf_bio cX, ht2X),
           rg_same,
           rg_get (rf_bio cX, ha1X), rfl⟩, hdm⟩
        exact keccakLeakSafe_append (keccakLeakSafe_nil isC1)
          (kc_safe_c isC1))
  exact ⟨cF, shF, pcsF, hF, hntF, hnpF, hpcF, hasBiMasksBio_of_regsEq hregsF hmF,
    (r_get hregsF, .sp, hspF), (r_get hregsF, .tp, htpF),
    (r_get hregsF, .t2, ht2F), (r_get hregsF, .a0, ha0F),
    (r_get hregsF, .a1, ha1F), himF, by rw [hstkF, hstF], hfifF, hevF, hfevF⟩

private theorem keccak_absorb_tail_pops {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk ws : List (BitVec 32)} {op rateLanes lane remLen : Nat}
    (hlen : stk.length = 244) (hrem : remLen < 8) (hwsLen : ws.length = (remLen + 3) / 4)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = if 4 ≤ remLen then (if isC1 then 0x0100#32 else 0x0108#32)
      else (if isC1 then 0x0114#32 else 0x011c#32))
    (hm : HasBiMasksBio core₀.regs) (hsp : core₀.regs.get .sp = kStkBase)
    (hs1 : core₀.regs.get .s1 = BitVec.ofNat 32 remLen)
    (htp : core₀.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)))
    (ht2 : core₀.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)))
    (ha0 : core₀.regs.get .a0 = 0#32) (ha1 : core₀.regs.get .a1 = 0#32)
    (ht1 : core₀.regs.get .t1 = BitVec.ofNat 32 (kcDomByte op).toNat <<< (8 * (remLen % 4)))
    (ha5 : core₀.regs.get .a5 = 4#32)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hempty : (sh₀.fifos.get (kcFifo isC1)).entries = [])
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    let pair := bioTailLaneWords remLen (kcDomByte op) ws
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ ws [] ops pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧
      core₁.pc = (if isC1 then 0x0120#32 else 0x0128#32) ∧
      HasBiMasksBio core₁.regs ∧ core₁.regs.get .sp = kStkBase ∧
      core₁.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) ∧
      core₁.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
      core₁.regs.get .a0 = pair.1 ∧ core₁.regs.get .a1 = pair.2 ∧
      (sh₁.fifos.get (kcFifo isC1)).entries = [] ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  intro pair
  let t1Val : BitVec 32 := BitVec.ofNat 32 (kcDomByte op).toNat <<< (8 * (remLen % 4))
  have hXor1J := absorb_tail_xor1j (isC1 := isC1) (rateLanes := rateLanes) (lane := lane)
    (t1Val := t1Val) hlen
  have hXor0 := absorb_tail_xor0 (isC1 := isC1) (rateLanes := rateLanes) (lane := lane)
    (t1Val := t1Val) hlen
  by_cases hge4 : 4 ≤ remLen
  · -- `4 ≤ remLen < 8`: pop `w0` into `a0`, branch on `remLen == 4`
    have hpcG : core₀.pc = if isC1 then 0x0100#32 else 0x0108#32 := by simpa [hge4] using hpc
    rcases ws with _ | ⟨w0, ws1⟩
    · simp at hwsLen; omega
    have hdec0 : ∃ d,
        bioDecode (bioFetchHalf (kcCid isC1) sh₀ ((if isC1 then 0x0100#32 else 0x0108#32) &&&
          ~~~1#32))
          (bioFetchWord32 (kcCid isC1) sh₀ ((if isC1 then 0x0100#32 else 0x0108#32) &&& ~~~1#32)) =
          some d ∧
        bioWellFormedInstr d = true ∧ d.size = 4 ∧
        d.instr.op = .ADDI .a0 (kcFifoReg isC1) (.int64 0) := by
      cases isC1
      · exact ⟨_, bioDecode_at_kcHead (isC1 := false) him₀ (by decide) (by decide) (by decide) rfl,
          by decide, by decide, by decide⟩
      · exact ⟨_, bioDecode_at_kcHead (isC1 := true) him₀ (by decide) (by decide) (by decide) rfl,
          by decide, by decide, by decide⟩
    obtain ⟨d0, hd0, hwf0, hsz0, hop0⟩ := hdec0
    have ⟨hP0, hntP0, hnpP0, hpcP0, hempP0, himP0, hstkP0, hevP0, hfevP0⟩ :=
      keccakStream_hostPush_pop w0 hnt hnp hpcG him₀ hempty hd0 hwf0 (Or.inr hop0)
        (by decide) (by decide)
    let cP0 : BioCoreState := { core₀ with
      pc := (((if isC1 then 0x0100#32 else 0x0108#32) &&& ~~~1#32) + BitVec.ofNat 32 d0.size) &&&
        ~~~1#32,
      regs := core₀.regs.set .a0 w0 }
    let fP0 := sh₀.fifos.set (kcFifo isC1) (((sh₀.fifos.get (kcFifo isC1)).push w0).pop.2)
    let shP0 : BioSharedState := { sh₀ with fifos := fP0 }
    have hpcP0' : cP0.pc = if isC1 then 0x0104#32 else 0x010c#32 := by
      rw [hpcP0, hsz0]; cases isC1 <;> decide
    have hstkP0' : readBioWords (kcCid isC1) shP0 kStkBase 244 = stk := (hstkP0 244).trans hstk
    have hmP0 : HasBiMasksBio cP0.regs :=
      ⟨by simpa [cP0, BioRegs.get, BioRegs.set] using hm.1,
       by simpa [cP0, BioRegs.get, BioRegs.set] using hm.2.1,
       by simpa [cP0, BioRegs.get, BioRegs.set] using hm.2.2.1,
       by simpa [cP0, BioRegs.get, BioRegs.set] using hm.2.2.2⟩
    let offBeq : Nat := if isC1 then 0x104 else 0x10c
    have hfBeq : fetchAtOff (kcHeadImg isC1) offBeq = some (4, ⟨.BEQ .s1 .a5 (.int64 8)⟩) :=
      hf_head isC1, 87, 84
    by_cases h4 : remLen = 4
    · have hnil : ws1 = [] := by rw [h4] at hwsLen; simpa using hwsLen
      subst hnil
      obtain ⟨cB, shB, rfB, stkB, pcsB, hB, hntB, hnpB, hpcB, hregsB, _, _, himB, hstkB, _,
          ⟨hmB, hspB, htpB, ht2B, ha0B, ha1B, ht1B, hstB⟩, hfifB, hevB, hfevB⟩ :=
        keccakStream_of_ct_pred (isC1 := isC1)
          (pc₁ := if isC1 then 0x010c#32 else 0x0114#32)
          (Post := fun rf' stk' =>
            HasBiMasks rf' ∧ rf'.get .sp = kStkBase ∧
            rf'.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) ∧
            rf'.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
            rf'.get .a0 = w0 ∧ rf'.get .a1 = 0#32 ∧ rf'.get .t1 = t1Val ∧ stk' = stk)
          hlen (by cases isC1 <;> decide) hntP0 hnpP0 hpcP0' himP0 hstkP0' (fun dm R hdm => by
            rw [show (if isC1 then (0x0104#32 : BitVec 32) else 0x010c#32) =
                0#32 + BitVec.ofNat 32 offBeq by cases isC1 <;> decide]
            refine kc_beq_head (by
              cases isC1 <;> simp [offBeq, kcHeadImg, c0HeadImg_size, c1HeadImg_size])
              hfBeq (fun _ => by cases isC1 <;> decide) ?_
            dsimp only
            have hs1B : cP0.toScratchRegFile.get .s1 = 4#32 := by
              rw [cP0.toScratchRegFile_get_lt16 (by decide)]
              simpa [cP0, BioRegs.get, BioRegs.set, h4] using hs1
            have ha5B : cP0.toScratchRegFile.get .a5 = 4#32 := by
              rw [cP0.toScratchRegFile_get_lt16 (by decide)]
              simpa [cP0, BioRegs.get, BioRegs.set] using ha5
            rw [hs1B, ha5B, beq_self_eq_true]; simp only [↓reduceIte]
            rw [show (0#32 + BitVec.ofNat 32 offBeq + (8 : Int64).toBitVec.setWidth 32 :
              BitVec 32) =
                if isC1 then 0x010c#32 else 0x0114#32 by cases isC1 <;> decide]
            refine .done _ ⟨cP0.toScratchRegFile, stk, dm, _, rfl, rfl, ?_, hlen,
              ⟨hasBiMasks_of_bio hmP0,
               (cP0.toScratchRegFile_get_lt16 (by decide)).trans
                 (by simpa [cP0, BioRegs.get, BioRegs.set] using hsp),
               (cP0.toScratchRegFile_get_lt16 (by decide)).trans
                 (by simpa [cP0, BioRegs.get, BioRegs.set] using htp),
               (cP0.toScratchRegFile_get_lt16 (by decide)).trans
                 (by simpa [cP0, BioRegs.get, BioRegs.set] using ht2),
               (cP0.toScratchRegFile_get_lt16 (by decide)).trans
                 (by simp [cP0, BioRegs.get, BioRegs.set]),
               (cP0.toScratchRegFile_get_lt16 (by decide)).trans
                 (by simpa [cP0, BioRegs.get, BioRegs.set] using ha1),
               (cP0.toScratchRegFile_get_lt16 (by decide)).trans
                 (by simpa [cP0, BioRegs.get, BioRegs.set] using ht1), rfl⟩, hdm⟩
            exact keccakLeakSafe_append (keccakLeakSafe_nil isC1)
              (kc_safe_c isC1))
      obtain ⟨cF, shF, pcsF, hF, hntF, hnpF, hpcF, hmF, hspF, htpF, ht2F, ha0F, ha1F,
          himF, hstkF, hfifF, hevF, hfevF⟩ :=
        hXor1J cB shB w0 0#32 hntB hnpB hpcB (hasBiMasksBio_of_regsEq hregsB hmB)
          ((r_get hregsB, .sp, hspB)) ((r_get hregsB, .tp, htpB))
          ((r_get hregsB, .t2, ht2B)) ((r_get hregsB, .a0, ha0B))
          ((r_get hregsB, .a1, ha1B)) ((r_get hregsB, .t1, ht1B))
          himB (by rw [hstkB, hstB])
      have htr := (hP0.trans hB).trans hF
      simp only [List.append_nil] at htr
      have hpEq : pair = (w0, 0#32 ^^^ t1Val) := by
        simp [pair, bioTailLaneWords, h4, t1Val]
      exact ⟨cF, shF, _, _, htr, hntF, hnpF, hpcF, hmF, hspF, htpF, ht2F,
        by rw [hpEq]; exact ha0F, by rw [hpEq]; exact ha1F,
        by rw [hfifF, hfifB]; exact hempP0, himF, hstkF,
        hevF.trans (hevB.trans hevP0), hfevF.trans (hfevB.trans hfevP0)⟩
    · rcases ws1 with _ | ⟨w1, ws2⟩
      · simp at hwsLen; omega
      have hnil : ws2 = [] := List.eq_nil_of_length_eq_zero (by simp at hwsLen; omega)
      subst hnil
      obtain ⟨cB, shB, rfB, stkB, pcsB, hB, hntB, hnpB, hpcB, hregsB, _, _, himB, hstkB, _,
          ⟨hmB, hspB, htpB, ht2B, ha0B, ht1B, hstB⟩, hfifB, hevB, hfevB⟩ :=
        keccakStream_of_ct_pred (isC1 := isC1)
          (pc₁ := if isC1 then 0x0108#32 else 0x0110#32)
          (Post := fun rf' stk' =>
            HasBiMasks rf' ∧ rf'.get .sp = kStkBase ∧
            rf'.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) ∧
            rf'.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
            rf'.get .a0 = w0 ∧ rf'.get .t1 = t1Val ∧ stk' = stk)
          hlen (by cases isC1 <;> decide) hntP0 hnpP0 hpcP0' himP0 hstkP0' (fun dm R hdm => by
            rw [show (if isC1 then (0x0104#32 : BitVec 32) else 0x010c#32) =
                0#32 + BitVec.ofNat 32 offBeq by cases isC1 <;> decide]
            refine kc_beq_head (by
              cases isC1 <;> simp [offBeq, kcHeadImg, c0HeadImg_size, c1HeadImg_size])
              hfBeq (fun _ => by cases isC1 <;> decide) ?_
            dsimp only
            have hbeqF : (cP0.toScratchRegFile.get .s1 == cP0.toScratchRegFile.get .a5) = false :=
              by
              rw [cP0.toScratchRegFile_get_lt16 (by decide),
                cP0.toScratchRegFile_get_lt16 (by decide)]
              have hs1P0 : cP0.regs.get .s1 = BitVec.ofNat 32 remLen := by
                simpa [cP0, BioRegs.get, BioRegs.set] using hs1
              have ha5P0 : cP0.regs.get .a5 = 4#32 := by
                simpa [cP0, BioRegs.get, BioRegs.set] using ha5
              rw [hs1P0, ha5P0, beq_eq_false_iff_ne]
              intro h; have hn := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat] at hn; omega
            rw [hbeqF]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show (0#32 + BitVec.ofNat 32 offBeq + 4#32 : BitVec 32) =
                if isC1 then 0x0108#32 else 0x0110#32 by cases isC1 <;> decide]
            refine .done _ ⟨cP0.toScratchRegFile, stk, dm, _, rfl, rfl, ?_, hlen,
              ⟨hasBiMasks_of_bio hmP0,
               (cP0.toScratchRegFile_get_lt16 (by decide)).trans
                 (by simpa [cP0, BioRegs.get, BioRegs.set] using hsp),
               (cP0.toScratchRegFile_get_lt16 (by decide)).trans
                 (by simpa [cP0, BioRegs.get, BioRegs.set] using htp),
               (cP0.toScratchRegFile_get_lt16 (by decide)).trans
                 (by simpa [cP0, BioRegs.get, BioRegs.set] using ht2),
               (cP0.toScratchRegFile_get_lt16 (by decide)).trans
                 (by simp [cP0, BioRegs.get, BioRegs.set]),
               (cP0.toScratchRegFile_get_lt16 (by decide)).trans
                 (by simpa [cP0, BioRegs.get, BioRegs.set] using ht1), rfl⟩, hdm⟩
            exact keccakLeakSafe_append (keccakLeakSafe_nil isC1)
              (kc_safe_c isC1))
      have hdec1 : ∃ d,
          bioDecode (bioFetchHalf (kcCid isC1) shB ((if isC1 then 0x0108#32 else 0x0110#32) &&&
            ~~~1#32))
            (bioFetchWord32 (kcCid isC1) shB ((if isC1 then 0x0108#32 else 0x0110#32) &&&
              ~~~1#32)) =
            some d ∧
          bioWellFormedInstr d = true ∧ d.size = 4 ∧
          d.instr.op = .ADDI .a1 (kcFifoReg isC1) (.int64 0) := by
        cases isC1
        · exact ⟨_, bioDecode_at_kcHead (isC1 :=
            false) himB (by decide) (by decide) (by decide) rfl,
            by decide, by decide, by decide⟩
        · exact ⟨_, bioDecode_at_kcHead (isC1 := true) himB (by decide) (by decide) (by decide) rfl,
            by decide, by decide, by decide⟩
      obtain ⟨d1, hd1, hwf1, hsz1, hop1⟩ := hdec1
      have ⟨hP1, hntP1, hnpP1, hpcP1, hempP1, himP1, hstkP1, hevP1, hfevP1⟩ :=
        keccakStream_hostPush_pop w1 hntB hnpB hpcB himB (by rw [hfifB]; exact hempP0) hd1 hwf1
          (Or.inr hop1) (by decide) (by decide)
      let cP1 : BioCoreState := { cB with
        pc := (((if isC1 then 0x0108#32 else 0x0110#32) &&& ~~~1#32) + BitVec.ofNat 32 d1.size) &&&
          ~~~1#32,
        regs := cB.regs.set .a1 w1 }
      let fP1 := shB.fifos.set (kcFifo isC1) (((shB.fifos.get (kcFifo isC1)).push w1).pop.2)
      let shP1 : BioSharedState := { shB with fifos := fP1 }
      have hpcP1' : cP1.pc = if isC1 then 0x010c#32 else 0x0114#32 := by
        rw [hpcP1, hsz1]; cases isC1 <;> decide
      have hmB' := hasBiMasksBio_of_regsEq hregsB hmB
      obtain ⟨cF, shF, pcsF, hF, hntF, hnpF, hpcF, hmF, hspF, htpF, ht2F, ha0F, ha1F,
          himF, hstkF, hfifF, hevF, hfevF⟩ :=
        hXor1J cP1 shP1 w0 w1 hntP1 hnpP1 hpcP1'
          ⟨by simpa [cP1, BioRegs.get, BioRegs.set] using hmB'.1,
           by simpa [cP1, BioRegs.get, BioRegs.set] using hmB'.2.1,
           by simpa [cP1, BioRegs.get, BioRegs.set] using hmB'.2.2.1,
           by simpa [cP1, BioRegs.get, BioRegs.set] using hmB'.2.2.2⟩
          (by simpa [cP1, BioRegs.get, BioRegs.set] using (r_get hregsB, .sp, hspB))
          (by simpa [cP1, BioRegs.get, BioRegs.set] using (r_get hregsB, .tp, htpB))
          (by simpa [cP1, BioRegs.get, BioRegs.set] using (r_get hregsB, .t2, ht2B))
          (by simpa [cP1, BioRegs.get, BioRegs.set] using (r_get hregsB, .a0, ha0B))
          (by simp [cP1, BioRegs.get, BioRegs.set])
          (by simpa [cP1, BioRegs.get, BioRegs.set] using (r_get hregsB, .t1, ht1B))
          himP1 ((hstkP1 244).trans (by rw [hstkB, hstB]))
      have htr := ((hP0.trans hB).trans hP1).trans hF
      simp only [List.append_nil, List.nil_append, List.cons_append] at htr
      have hpEq : pair = (w0, w1 ^^^ t1Val) := by
        simp [pair, bioTailLaneWords, hge4, h4, t1Val]
      exact ⟨cF, shF, _, _, htr, hntF, hnpF, hpcF, hmF, hspF, htpF, ht2F,
        by rw [hpEq]; exact ha0F, by rw [hpEq]; exact ha1F,
        by rw [hfifF]; exact hempP1, himF, hstkF,
        hevF.trans (hevP1.trans (hevB.trans hevP0)),
        hfevF.trans (hfevP1.trans (hfevB.trans hfevP0))⟩
  · -- `remLen < 4`: branch on `remLen == 0`
    have hpcL : core₀.pc = if isC1 then 0x0114#32 else 0x011c#32 := by simpa [hge4] using hpc
    let offBeq0 : Nat := if isC1 then 0x114 else 0x11c
    have hfBeq0 : fetchAtOff (kcHeadImg isC1) offBeq0 = some (4, ⟨.BEQ .s1 .x0 (.int64 8)⟩) :=
      hf_head isC1, 91, 88
    by_cases h0 : remLen = 0
    · have hnil : ws = [] := by rw [h0] at hwsLen; simpa using hwsLen
      subst hnil
      obtain ⟨cB, shB, rfB, stkB, pcsB, hB, hntB, hnpB, hpcB, hregsB, _, _, himB, hstkB, _,
          ⟨hmB, hspB, htpB, ht2B, ha0B, ha1B, ht1B, hstB⟩, hfifB, hevB, hfevB⟩ :=
        keccakStream_of_ct_pred (isC1 := isC1)
          (pc₁ := if isC1 then 0x011c#32 else 0x0124#32)
          (Post := fun rf' stk' =>
            HasBiMasks rf' ∧ rf'.get .sp = kStkBase ∧
            rf'.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) ∧
            rf'.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
            rf'.get .a0 = 0#32 ∧ rf'.get .a1 = 0#32 ∧ rf'.get .t1 = t1Val ∧ stk' = stk)
          hlen (by cases isC1 <;> decide) hnt hnp hpcL him₀ hstk (fun dm R hdm => by
            rw [show (if isC1 then (0x0114#32 : BitVec 32) else 0x011c#32) =
                0#32 + BitVec.ofNat 32 offBeq0 by cases isC1 <;> decide]
            refine kc_beq_head (by
              cases isC1 <;> simp [offBeq0, kcHeadImg, c0HeadImg_size, c1HeadImg_size])
              hfBeq0 (fun _ => by cases isC1 <;> decide) ?_
            dsimp only
            have hs10' : core₀.toScratchRegFile.get .s1 = 0#32 := by
              rw [core₀.toScratchRegFile_get_lt16 (by decide), hs1, h0]
            rw [hs10', RegFile.get_x0, beq_self_eq_true]; simp only [↓reduceIte]
            rw [show (0#32 + BitVec.ofNat 32 offBeq0 + (8 : Int64).toBitVec.setWidth 32 :
              BitVec 32) =
                if isC1 then 0x011c#32 else 0x0124#32 by cases isC1 <;> decide]
            refine .done _ ⟨core₀.toScratchRegFile, stk, dm, _, rfl, rfl, ?_, hlen,
              ⟨hasBiMasks_of_bio hm,
               rf_bio core₀, hsp,
               rf_bio core₀, htp,
               rf_bio core₀, ht2,
               rf_bio core₀, ha0,
               rf_bio core₀, ha1,
               rf_bio core₀, ht1, rfl⟩, hdm⟩
            exact keccakLeakSafe_append (keccakLeakSafe_nil isC1)
              (kc_safe_c isC1))
      obtain ⟨cF, shF, pcsF, hF, hntF, hnpF, hpcF, hmF, hspF, htpF, ht2F, ha0F, ha1F,
          himF, hstkF, hfifF, hevF, hfevF⟩ :=
        hXor0 cB shB 0#32 hntB hnpB hpcB (hasBiMasksBio_of_regsEq hregsB hmB)
          ((r_get hregsB, .sp, hspB)) ((r_get hregsB, .tp, htpB))
          ((r_get hregsB, .t2, ht2B)) ((r_get hregsB, .a0, ha0B))
          ((r_get hregsB, .a1, ha1B)) ((r_get hregsB, .t1, ht1B))
          himB (by rw [hstkB, hstB])
      have htr := hB.trans hF
      simp only [List.append_nil] at htr
      have hpEq : pair = (0#32 ^^^ t1Val, 0#32) := by
        simp [pair, bioTailLaneWords, h0, t1Val]
      exact ⟨cF, shF, _, _, htr, hntF, hnpF, hpcF, hmF, hspF, htpF, ht2F,
        by rw [hpEq]; exact ha0F, by rw [hpEq]; exact ha1F,
        by rw [hfifF, hfifB]; exact hempty, himF, hstkF,
        hevF.trans hevB, hfevF.trans hfevB⟩
    · rcases ws with _ | ⟨w0, ws1⟩
      · simp at hwsLen; omega
      have hnil : ws1 = [] := List.eq_nil_of_length_eq_zero (by simp at hwsLen; omega)
      subst hnil
      obtain ⟨cB, shB, rfB, stkB, pcsB, hB, hntB, hnpB, hpcB, hregsB, _, _, himB, hstkB, _,
          ⟨hmB, hspB, htpB, ht2B, ha1B, ht1B, hstB⟩, hfifB, hevB, hfevB⟩ :=
        keccakStream_of_ct_pred (isC1 := isC1)
          (pc₁ := if isC1 then 0x0118#32 else 0x0120#32)
          (Post := fun rf' stk' =>
            HasBiMasks rf' ∧ rf'.get .sp = kStkBase ∧
            rf'.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) ∧
            rf'.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) ∧
            rf'.get .a1 = 0#32 ∧ rf'.get .t1 = t1Val ∧ stk' = stk)
          hlen (by cases isC1 <;> decide) hnt hnp hpcL him₀ hstk (fun dm R hdm => by
            rw [show (if isC1 then (0x0114#32 : BitVec 32) else 0x011c#32) =
                0#32 + BitVec.ofNat 32 offBeq0 by cases isC1 <;> decide]
            refine kc_beq_head (by
              cases isC1 <;> simp [offBeq0, kcHeadImg, c0HeadImg_size, c1HeadImg_size])
              hfBeq0 (fun _ => by cases isC1 <;> decide) ?_
            dsimp only
            have hbeqF : (core₀.toScratchRegFile.get .s1 == core₀.toScratchRegFile.get .x0) =
              false := by
              rw [core₀.toScratchRegFile_get_lt16 (by decide), hs1, RegFile.get_x0,
                beq_eq_false_iff_ne]
              intro h; have hn := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat] at hn; omega
            rw [hbeqF]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show (0#32 + BitVec.ofNat 32 offBeq0 + 4#32 : BitVec 32) =
                if isC1 then 0x0118#32 else 0x0120#32 by cases isC1 <;> decide]
            refine .done _ ⟨core₀.toScratchRegFile, stk, dm, _, rfl, rfl, ?_, hlen,
              ⟨hasBiMasks_of_bio hm,
               rf_bio core₀, hsp,
               rf_bio core₀, htp,
               rf_bio core₀, ht2,
               rf_bio core₀, ha1,
               rf_bio core₀, ht1, rfl⟩, hdm⟩
            exact keccakLeakSafe_append (keccakLeakSafe_nil isC1)
              (kc_safe_c isC1))
      have hdec0 : ∃ d,
          bioDecode (bioFetchHalf (kcCid isC1) shB ((if isC1 then 0x0118#32 else 0x0120#32) &&&
            ~~~1#32))
            (bioFetchWord32 (kcCid isC1) shB ((if isC1 then 0x0118#32 else 0x0120#32) &&&
              ~~~1#32)) =
            some d ∧
          bioWellFormedInstr d = true ∧ d.size = 4 ∧
          d.instr.op = .ADDI .a0 (kcFifoReg isC1) (.int64 0) := by
        cases isC1
        · exact ⟨_, bioDecode_at_kcHead (isC1 :=
            false) himB (by decide) (by decide) (by decide) rfl,
            by decide, by decide, by decide⟩
        · exact ⟨_, bioDecode_at_kcHead (isC1 := true) himB (by decide) (by decide) (by decide) rfl,
            by decide, by decide, by decide⟩
      obtain ⟨d0, hd0, hwf0, hsz0, hop0⟩ := hdec0
      have ⟨hP0, hntP0, hnpP0, hpcP0, hempP0, himP0, hstkP0, hevP0, hfevP0⟩ :=
        keccakStream_hostPush_pop w0 hntB hnpB hpcB himB (by rw [hfifB]; exact hempty) hd0 hwf0
          (Or.inr hop0) (by decide) (by decide)
      let cP0 : BioCoreState := { cB with
        pc := (((if isC1 then 0x0118#32 else 0x0120#32) &&& ~~~1#32) + BitVec.ofNat 32 d0.size) &&&
          ~~~1#32,
        regs := cB.regs.set .a0 w0 }
      let fP0 := shB.fifos.set (kcFifo isC1) (((shB.fifos.get (kcFifo isC1)).push w0).pop.2)
      let shP0 : BioSharedState := { shB with fifos := fP0 }
      have hpcP0' : cP0.pc = if isC1 then 0x011c#32 else 0x0124#32 := by
        rw [hpcP0, hsz0]; cases isC1 <;> decide
      have hmB' := hasBiMasksBio_of_regsEq hregsB hmB
      obtain ⟨cF, shF, pcsF, hF, hntF, hnpF, hpcF, hmF, hspF, htpF, ht2F, ha0F, ha1F,
          himF, hstkF, hfifF, hevF, hfevF⟩ :=
        hXor0 cP0 shP0 w0 hntP0 hnpP0 hpcP0'
          ⟨by simpa [cP0, BioRegs.get, BioRegs.set] using hmB'.1,
           by simpa [cP0, BioRegs.get, BioRegs.set] using hmB'.2.1,
           by simpa [cP0, BioRegs.get, BioRegs.set] using hmB'.2.2.1,
           by simpa [cP0, BioRegs.get, BioRegs.set] using hmB'.2.2.2⟩
          (by simpa [cP0, BioRegs.get, BioRegs.set] using (r_get hregsB, .sp, hspB))
          (by simpa [cP0, BioRegs.get, BioRegs.set] using (r_get hregsB, .tp, htpB))
          (by simpa [cP0, BioRegs.get, BioRegs.set] using (r_get hregsB, .t2, ht2B))
          (by simp [cP0, BioRegs.get, BioRegs.set])
          (by simpa [cP0, BioRegs.get, BioRegs.set] using (r_get hregsB, .a1, ha1B))
          (by simpa [cP0, BioRegs.get, BioRegs.set] using (r_get hregsB, .t1, ht1B))
          himP0 ((hstkP0 244).trans (by rw [hstkB, hstB]))
      have htr := (hB.trans hP0).trans hF
      simp only [List.append_nil, List.nil_append] at htr
      have hpEq : pair = (w0 ^^^ t1Val, 0#32) := by
        simp [pair, bioTailLaneWords, hge4, h0, t1Val]
      exact ⟨cF, shF, _, _, htr, hntF, hnpF, hpcF, hmF, hspF, htpF, ht2F,
        by rw [hpEq]; exact ha0F, by rw [hpEq]; exact ha1F,
        by rw [hfifF]; exact hempP0, himF, hstkF,
        hevF.trans (hevP0.trans hevB), hfevF.trans (hfevP0.trans hfevB)⟩

private theorem keccak_absorb_tail_fin {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {st : KeccakState} {rateLanes lane : Nat} (a0v a1v : BitVec 32)
    (hstLen : st.length = 25) (hrPos : 1 ≤ rateLanes) (hrLe : rateLanes ≤ 25)
    (hlane : lane < rateLanes)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = if isC1 then 0x0120#32 else 0x0128#32)
    (hm : HasBiMasksBio core₀.regs) (hsp : core₀.regs.get .sp = kStkBase)
    (htp : core₀.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)))
    (ht2 : core₀.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)))
    (ha0 : core₀.regs.get .a0 = a0v) (ha1 : core₀.regs.get .a1 = a1v)
    (hbuf : HasBiBuf stk 8 (encodeCompState st))
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    ∃ core₁ sh₁ stk' pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = kcPostAbsPc isC1 ∧
      core₁.regs.get .sp = kStkBase ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
      ∃ hbuf' : HasBiBuf stk' 8 (encodeCompState (xorHighPad (xorLane st lane a0v a1v) rateLanes)),
        (∀ i (hi : i < 244), (i < 8 ∨ 115 ≤ i) →
          stk'[i]'(by rw [hbuf'.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  have hlen : stk.length = 244 := hbuf.stkLen
  let rf0 := core₀.toScratchRegFile
  let offPad : Nat := if isC1 then 0x120 else 0x128
  let stkX := (stk.set (8 + lane) (stk[8 + lane]'(by rw [hlen]; omega) ^^^
      toBiEven (u64OfWords a0v a1v))).set
    (33 + lane) (stk[33 + lane]'(by rw [hlen]; omega) ^^^ toBiOdd (u64OfWords a0v a1v))
  have hbufX : HasBiBuf stkX 8 (encodeCompState (xorLane st lane a0v a1v)) :=
    hasBiBuf_xorLane hbuf hstLen ⟨lane, by omega⟩ a0v a1v
  let hiIdx := 33 + (rateLanes - 1)
  let wHi := stkX[hiIdx]'(by rw [hbufX.stkLen]; dsimp only [hiIdx]; omega)
  let stkF := stkX.set hiIdx (wHi ^^^ 0x80000000#32)
  have hbufF : HasBiBuf stkF 8 (encodeCompState (xorHighPad (xorLane st lane a0v a1v) rateLanes)) :=
    hasBiBuf_xorHighPad hbufX (by rw [xorLane_length, hstLen]) hrPos hrLe
  obtain ⟨c1, sh1, rf1, stk1, pcs, hStr, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
      ⟨hsp1, hst1⟩, hfif1, hev1, hfev1⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := kcPostAbsPc isC1)
      (Post := fun rf' stk' => rf'.get .sp = kStkBase ∧ stk' = stkF)
      hlen (by cases isC1 <;> decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        have hfJal : fetchAtOff (kcHeadImg isC1) offPad =
            some (4, ⟨.JAL .ra (.int64 (if isC1 then 776 else 908))⟩) := hf_head isC1, 94, 91
        rw [show (if isC1 then (0x0120#32 : BitVec 32) else 0x0128#32) =
            0#32 + BitVec.ofNat 32 offPad by cases isC1 <;> decide]
        refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1)
          (by cases isC1 <;> simp [offPad, kcHeadImg, c0HeadImg_size, c1HeadImg_size])
          hfJal (by cases isC1 <;> decide) ?_
        let rfJ := rf0.set .ra (0#32 + BitVec.ofNat 32 offPad + 4#32)
        rw [show (0#32 + BitVec.ofNat 32 offPad +
            (if isC1 then (776 : Int64) else 908).toBitVec.setWidth 32 : BitVec 32) =
            kcCoreBase isC1 + 0x0c4#32 by cases isC1 <;> decide]
        have hraJ : rfJ.get .ra &&& ~~~1#32 = 0#32 + BitVec.ofNat 32 (offPad + 4) := by
          rw [RegFile.get_set_same rf0 (by decide)]; cases isC1 <;> decide
        have ha0J : rfJ.get .a0 = a0v :=
          rg_get (rf_bio core₀, ha0)
        have ha1J : rfJ.get .a1 = a1v :=
          rg_get (rf_bio core₀, ha1)
        refine kc_toBiXorTp_ct (lane := ⟨lane, by omega⟩)
          (hasBiMasks_set (hasBiMasks_of_bio hm) (by decide) (by decide) (by decide) (by decide))
          hlen (rg_get (rf_bio core₀, htp))
          (by rw [hraJ]; cases isC1 <;> decide) hdm
          fun dmX rfX ΔX hdmX _ hpresX' hsfX => ?_
        rw [hraJ]
        have hdmX' : (dmX =⋆ Eq (words32Mem kStkBase stkX) ⋆
            Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) := by
          dsimp only [rfJ, rf0] at ha0J ha1J
          simpa only [ha0J, ha1J, stkX] using hdmX
        have ht2X : rfX.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) :=
          (pres5 hpresX', .t2).trans
            (rg_get (rf_bio core₀, ht2))
        have hspX : rfX.get .sp = kStkBase :=
          (pres5 hpresX', .sp).trans
            (rg_get (rf_bio core₀, hsp))
        have hfLw : fetchAtOff (kcHeadImg isC1) (offPad + 4) =
            some (4, ⟨.LW .a5 ⟨.t2, .int64 96⟩⟩) := hf_head isC1, 95, 92
        have hfLui : fetchAtOff (kcHeadImg isC1) (offPad + 8) =
            some (4, ⟨.LUI .t0 (.int64 524288)⟩) := hf_head isC1, 96, 93
        have hfXor : fetchAtOff (kcHeadImg isC1) (offPad + 12) =
            some (4, ⟨.XOR .a5 .a5 .t0⟩) := hf_head isC1, 97, 94
        have hfSw : fetchAtOff (kcHeadImg isC1) (offPad + 16) =
            some (4, ⟨.SW .a5 ⟨.t2, .int64 96⟩⟩) := hf_head isC1, 98, 95
        let rfF1 := rfX.set .a5 wHi
        let rfF2 := rfF1.set .t0 0x80000000#32
        let rfF := rfF2.set .a5 (wHi ^^^ 0x80000000#32)
        let hiAddr := kStkBase + BitVec.ofNat 32 (4 * hiIdx)
        let trF : LeakTrace 32 :=
          [.fetch (BitVec.ofNat 32 (offPad + 4)) 4, .load hiAddr .W32,
           .fetch (BitVec.ofNat 32 (offPad + 8)) 4, .fetch (BitVec.ofNat 32 (offPad + 12)) 4,
           .fetch (BitVec.ofNat 32 (offPad + 16)) 4, .store hiAddr .W32]
        have haddr : kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) + 96#32 = hiAddr := by
          apply BitVec.eq_of_toNat_eq
          dsimp only [hiAddr, hiIdx, kStkBase]
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hEF : evalAutoBlock (kcHeadImg isC1) 0#32 kStkBase (kcRoBase isC1)
            (fun i _ => match i with | 0 => .stk hiIdx | 3 => .stk hiIdx | _ => .none)
            4 0 (offPad + 4) rfX stkX sharedRodataWords = some (offPad + 20, rfF, stkF, trF) := by
          have hi96 := sw32 96, 96#32
          have hiLui : (524288 : Int64).toBitVec.setWidth 32 <<< 12 = 0x80000000#32 := by decide
          have ha5F2 : rfF2.get .a5 = wHi :=
            rg_same
          have ht0F2 : rfF2.get .t0 = 0x80000000#32 := rg_same
          have ht2F : rfF.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) :=
            rg_get ht2X
          have ha5F : rfF.get .a5 = wHi ^^^ 0x80000000#32 := rg_same
          have hlt1 : offPad + 4 < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [offPad, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          have hlt2 : offPad + 4 + 4 < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [offPad, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          have hlt3 : offPad + 4 + 4 + 4 < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [offPad, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          have hlt4 : offPad + 4 + 4 + 4 + 4 < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [offPad, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          simp only [evalAutoBlock, hlt1, hlt2, hlt3, hlt4,
            show hiIdx < 244 by dsimp [hiIdx]; omega,
            show offPad + 4 + 4 = offPad + 8 by omega, show offPad + 8 + 4 = offPad + 12 by omega,
            show offPad + 12 + 4 = offPad + 16 by omega, show offPad + 16 + 4 =
              offPad + 20 by omega,
            hfLw, hfLui, hfXor, hfSw, stepFlatOp, MemExpr.eval, ConstExpr.interp!, hi96, hiLui,
            ht2X, haddr, beq_self_eq_true, hbufX.stkLen, show rfX.set .a5 wHi = rfF1 from rfl,
            show rfF1.set .t0 0x80000000#32 = rfF2 from rfl, ha5F2, ht0F2,
            show rfF2.set .a5 (wHi ^^^ 0x80000000#32) = rfF from rfl, ht2F, ha5F,
            BitVec.zero_add, ↓reduceIte, ↓reduceDIte, List.cons_append, List.nil_append, wHi,
            stkF, trF, hiAddr]
        refine kc_evalAuto_head hbufX.stkLen hdmX' hEF fun dmF hdmF => ?_
        rw [show (0#32 + BitVec.ofNat 32 (offPad + 20) : BitVec 32) = kcPostAbsPc isC1 by
          cases isC1 <;> decide]
        refine .done _ ⟨rfF, stkF, dmF, _, rfl, rfl, ?_, hbufF.stkLen,
          ⟨rg_get hspX, rfl⟩, hdmF⟩
        have hhiLo : 0x0c30 ≤ hiAddr.toNat := by
          dsimp only [hiAddr, hiIdx, kStkBase]; simp only [BitVec.toNat_add,
            BitVec.toNat_ofNat]; omega
        have hhiHi : hiAddr.toNat < 0x1000 := by
          dsimp only [hiAddr, hiIdx, kStkBase]; simp only [BitVec.toNat_add,
            BitVec.toNat_ofNat]; omega
        exact kc_safe_c isC1)
  refine ⟨c1, sh1, stkF, pcs, hStr, hnt1, hnp1, hpc1, (r_get hregs1, .sp, hsp1), him1,
    by rw [hstk1, hst1], hbufF, fun i hi hout => ?_, hfif1, hev1, hfev1⟩
  dsimp only [stkF, stkX, hiIdx]
  rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
    List.getElem_set_ne (by omega)]

/-! ## 5. Full Absorb Loop Induction & Master `keccak_absorb_exec` (`0x00b4` → `kcPostAbsPc`) -/

private theorem keccak_absorb_loop {isC1 : Bool} {op rateLanes : Nat}
    (hop : op < 5) (hno4 : isC1 = true → op ≠ 4)
    (hrPos : 1 ≤ rateLanes) (hrLe : rateLanes ≤ 25) :
    ∀ (remLen : Nat), remLen < 16384 →
    ∀ (lane : Nat) (st : KeccakState) (ws : List (BitVec 32))
      (core₀ : BioCoreState) (sh₀ : BioSharedState) (stk : List (BitVec 32)),
      lane < rateLanes → st.length = 25 → ws.length = (remLen + 3) / 4 →
      core₀.trapped = false → core₀.pendingWb = none → core₀.pc = 0x00c0#32 →
      HasBiMasksBio core₀.regs → core₀.regs.get .sp = kStkBase →
      core₀.regs.get .s1 = BitVec.ofNat 32 remLen →
      core₀.regs.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane)) →
      core₀.regs.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + rateLanes)) →
      (hbuf : HasBiBuf stk 8 (encodeCompState st)) →
      stk[1]'(by rw [hbuf.stkLen]; omega) = BitVec.ofNat 32 rateLanes →
      stk[2]'(by rw [hbuf.stkLen]; omega) = BitVec.ofNat 32 op →
      KeccakImemLoaded isC1 sh₀.imems →
      (sh₀.fifos.get (kcFifo isC1)).entries = [] →
      readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk →
      ∃ core₁ sh₁ stk' ops pcs,
        KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ ws [] ops pcs ∧
        core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = kcPostAbsPc isC1 ∧
        core₁.regs.get .sp = kStkBase ∧
        (sh₁.fifos.get (kcFifo isC1)).entries = [] ∧
        KeccakImemLoaded isC1 sh₁.imems ∧
        readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
        ∃ hbuf' : HasBiBuf stk' 8
            (encodeCompState (bioAbsorbLoop rateLanes (kcDomByte op) lane remLen st ws)),
          (∀ i (hi : i < 244), (i < 8 ∨ 115 ≤ i) →
            stk'[i]'(by rw [hbuf'.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) ∧
        sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  intro remLen
  induction remLen using Nat.strongRecOn with
  | ind remLen ih =>
    intro hremLt lane st ws core₀ sh₀ stk hlane hstLen hwsLen hnt hnp hpc hm hsp hs1 htp ht2
      hbuf hstk1 hstk2 him₀ hempty hstk
    by_cases hge8 : 8 ≤ remLen
    · rcases ws with _ | ⟨w0, _ | ⟨w1, wsRest⟩⟩
      · simp at hwsLen; omega
      · simp at hwsLen; omega
      obtain ⟨c1, sh1, stk1, ops1, pcs1, hLane, hnt1, hnp1, hpc1, hm1, hsp1, hs11, htp1, ht21,
          hemp1, him1, hstk1', hbuf1, hpres1, hev1, hfev1⟩ :=
        keccak_absorb_lane w0 w1 hstLen hrPos hrLe hlane hge8 hremLt hnt hnp hpc hm hsp hs1 htp ht2
          hbuf hstk1 him₀ hempty hstk
      let st1 := xorLane st lane w0 w1
      let full := lane + 1 = rateLanes
      let stNext := if full then keccakF1600 st1 else st1
      let laneNext := if full then 0 else lane + 1
      have hstNextLen : stNext.length = 25 := by
        dsimp only [stNext, st1]
        by_cases hf : full
        · simp only [hf, ↓reduceIte]
          have : (keccakF1600 (xorLane st lane w0 w1)).length = 25 := by
            unfold keccakF1600
            have h1 : ∀ r s, (keccakRound r s).length = 25 := fun r s => by
              unfold keccakRound keccakIota
              have hchi : (keccakChi (keccakRhoPi (keccakTheta s))).length = 25 := by
                unfold keccakChi; simp
              cases hc : keccakChi (keccakRhoPi (keccakTheta s)) with
              | nil => rw [hc] at hchi; cases hchi
              | cons s0 rest => rw [hc] at hchi; simpa using hchi
            have go : ∀ n s, s.length = 25 →
                ((List.range n).foldl (fun acc r => keccakRound r acc) s).length = 25 := by
              intro n; induction n with
              | zero => intro s hs; simpa using hs
              | succ n ihn =>
                intro s hs; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                exact h1 n _
            exact go 24 _ (by rw [xorLane_length, hstLen])
          exact this
        · simp only [hf, ↓reduceIte, xorLane_length, hstLen]
      obtain ⟨c2, sh2, stk2, ops2, pcs2, hRest, hnt2, hnp2, hpc2, hsp2, hemp2, him2, hstk2',
          hbuf2, hpres2, hev2, hfev2⟩ :=
        ih (remLen - 8) (by omega) (by omega) laneNext stNext wsRest c1 sh1 stk1
          (by dsimp only [laneNext, full]; split <;> omega) hstNextLen
          (by simp at hwsLen ⊢; omega) hnt1 hnp1 hpc1 hm1 hsp1 hs11 htp1 ht21 hbuf1
          ((hpres1 1 (by decide) (Or.inl (by decide))).trans hstk1)
          ((hpres1 2 (by decide) (Or.inl (by decide))).trans hstk2)
          him1 hemp1 hstk1'
      have hloopEq : bioAbsorbLoop rateLanes (kcDomByte op) laneNext (remLen - 8) stNext wsRest =
          bioAbsorbLoop rateLanes (kcDomByte op) lane remLen st (w0 :: w1 :: wsRest) := by
        symm
        rw [bioAbsorbLoop]
        simp only [hge8, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons,
          List.drop_zero, stNext, laneNext, full, st1]
        by_cases hf : lane + 1 = rateLanes <;> simp [hf]
      have htr := hLane.trans hRest
      simp only [List.cons_append, List.nil_append, List.append_nil] at htr
      exact ⟨c2, sh2, stk2, _, _, htr, hnt2, hnp2, hpc2, hsp2, hemp2, him2, hstk2',
        hloopEq ▸ hbuf2, fun i hi hout => (hpres2 i hi hout).trans (hpres1 i hi hout),
        hev2.trans hev1, hfev2.trans hfev1⟩
    · have hrem : remLen < 8 := by omega
      obtain ⟨cD, shD, pcsD, hD, hntD, hnpD, hpcD, hmD, hspD, hs1D, htpD, ht2D, ha0D, ha1D,
          ht1D, ha5D, himD, hstkD, hfifD, hevD, hfevD⟩ :=
        keccak_absorb_tail_dom hbuf.stkLen hop hno4 hrem hnt hnp hpc hm hsp hs1 htp ht2 hstk2
          him₀ hstk
      obtain ⟨cP, shP, opsP, pcsP, hP, hntP, hnpP, hpcP, hmP, hspP, htpP, ht2P, ha0P, ha1P,
          hempP, himP, hstkP, hevP, hfevP⟩ :=
        keccak_absorb_tail_pops hbuf.stkLen hrem hwsLen hntD hnpD hpcD hmD hspD hs1D htpD ht2D
          ha0D ha1D ht1D ha5D himD (by rw [hfifD]; exact hempty) hstkD
      let pair := bioTailLaneWords remLen (kcDomByte op) ws
      obtain ⟨cF, shF, stkF, pcsF, hF, hntF, hnpF, hpcF, hspF, himF, hstkF, hbufF, hpresF,
          hfifF, hevF, hfevF⟩ :=
        keccak_absorb_tail_fin pair.1 pair.2 hstLen hrPos hrLe hlane hntP hnpP hpcP hmP hspP
          htpP ht2P ha0P ha1P hbuf himP hstkP
      have hloopEq : xorHighPad (xorLane st lane pair.1 pair.2) rateLanes =
          bioAbsorbLoop rateLanes (kcDomByte op) lane remLen st ws := by
        rw [bioAbsorbLoop]; simp [hge8, pair]
      have htr := (hD.trans hP).trans hF
      simp only [List.append_nil, List.nil_append] at htr
      exact ⟨cF, shF, stkF, _, _, htr, hntF, hnpF, hpcF, hspF, by rw [hfifF]; exact hempP,
        himF, hstkF, hloopEq ▸ hbufF, hpresF,
        hevF.trans (hevP.trans hevD), hfevF.trans (hfevP.trans hfevD)⟩

/-- **Master Keccak Absorb & Pad Theorem (`keccak_absorb_exec`):**
Executes `0x00b4#32` → `kcPostAbsPc isC1` on Core 0 or Core 1, popping all `(inLen + 3) / 4` input
words `ws` from `kcFifo isC1` and leaving `stk[8..57]` holding the exact complemented
  bit-interleaved
state `encodeCompState (bioAbsorbPad rateLanes (kcDomByte op) inLen ws)`. -/
theorem keccak_absorb_exec {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk ws : List (BitVec 32)} {op rateLanes inLen : Nat}
    (hop : op < 5) (hno4 : isC1 = true → op ≠ 4)
    (hrPos : 1 ≤ rateLanes) (hrLe : rateLanes ≤ 25)
    (hin : inLen < 16384) (hwsLen : ws.length = (inLen + 3) / 4)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0x00b4#32)
    (hsp : core₀.regs.get .sp = kStkBase)
    (hs1 : core₀.regs.get .s1 = BitVec.ofNat 32 inLen)
    (hbuf : HasBiBuf stk 8 (encodeCompState keccakZeroState))
    (hstk1 : stk[1]'(by rw [hbuf.stkLen]; omega) = BitVec.ofNat 32 rateLanes)
    (hstk2 : stk[2]'(by rw [hbuf.stkLen]; omega) = BitVec.ofNat 32 op)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hempty : (sh₀.fifos.get (kcFifo isC1)).entries = [])
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    ∃ core₁ sh₁ stk' ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ ws [] ops pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = kcPostAbsPc isC1 ∧
      core₁.regs.get .sp = kStkBase ∧
      (sh₁.fifos.get (kcFifo isC1)).entries = [] ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
      ∃ hbuf' : HasBiBuf stk' 8
          (encodeCompState (bioAbsorbPad rateLanes (kcDomByte op) inLen ws)),
        (∀ i (hi : i < 244), (i < 8 ∨ 115 ≤ i) →
          stk'[i]'(by rw [hbuf'.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  obtain ⟨c1, sh1, pcs1, hInit, hnt1, hnp1, hpc1, hm1, hsp1, hs11, htp1, ht21, him1, hstk1',
      hfif1, hev1, hfev1⟩ :=
    keccak_absorb_blkInit hbuf.stkLen hrPos hrLe hnt hnp hpc hsp hs1 hstk1 him₀ hstk
  obtain ⟨c2, sh2, stk2, ops2, pcs2, hLoop, hnt2, hnp2, hpc2, hsp2, hemp2, him2, hstk2',
      hbuf2, hpres2, hev2, hfev2⟩ :=
    keccak_absorb_loop hop hno4 hrPos hrLe inLen hin 0 keccakZeroState ws c1 sh1 stk
      (by omega) rfl hwsLen hnt1 hnp1 hpc1 hm1 hsp1 hs11 htp1 ht21 hbuf hstk1 hstk2 him1
      (by rw [hfif1]; exact hempty) hstk1'
  have htr := hInit.trans hLoop
  simp only [List.nil_append] at htr
  exact ⟨c2, sh2, stk2, _, _, htr, hnt2, hnp2, hpc2, hsp2, hemp2, him2, hstk2', hbuf2, hpres2,
    hev2.trans hev1, hfev2.trans hfev1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
