/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Kraken.RISCV.MmioSem
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.WbToKraken
import Kraken.RISCV.CTByteSem
import Kraken.RISCV.Regs
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.RtlBridgeSpecs
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
/-!
# M-Mode Core Boot0 Non-CSR ISA Refinement Bridges (`<= std3`)
Unit-level & M3-delegation bridges extending Milestone 3 (`KrakenRefines/*`) without forking M3
under `Kraken.RISCV.MmioByteStep .rv32imacM`:
1. 16-bit RVC fetch/decompress & 32-bit `JALR` (`DecompBufInv`, `PipeRvcInv`,
   `bao1xDatapathStepRvc` at `pred = 0#1`, `bao1x_rvc_fetch_refines_kraken`,
   `bao1x_rv32_jalr_datapath_eq_kraken` covering all `2 mod 4` targets, and
   `bao1x_rvc_spanning32_stitch`).
2. `CFLUSH_D_L1` + `FENCE_I` decode/NOP & single-step cache-flush coherence (`CacheFlushPhase`,
   `{i,d}cache_flush_step_preserves_coh`, `bao1x_cacheFlush_refines_kraken_nop`).
3. `AMO_W` on M2 SRAM (`dcache_amo_m2_two_phase_spec` hit-case 2-phase spec,
   `bao1x_amoM2_refines_kraken` linking `amoAluMod` + `lsu_{load,store}` to `MmioByteStep`).
4. M3 bare-RV32IM (`ialign = 4`) M2 delegation (`bao1x_rv32im_m2_refines_mmioStep`,
   `coreBusStep_rv32im_m2_refines_mmioStep`).
-/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch Soc.AddrMap VexRiscv VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel KrakenRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs DecodeSpecs DatapathIsaSpecs CoreStageSpecs
  CacheSpecs PipeArbFetchRegSpecs Rv32DatapathRef RtlBridgeSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants Rv32IsaSpec CoreInv CoreBridge
  CoreInvConcrete CoreInvPreservation
local macro "dsimp_qcore" : tactic =>
  `(tactic| dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get,
    QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QType.interp, QExpr.btrue, QExpr.bfalse, QFns.interp])
/-! ## 0. Private BitVec, Byte-Read, Linear Decoder, & Config Helpers -/

private theorem rv32im_sub_rv32imacM : Config.rv32im.SubConfig Config.rv32imacM :=
  ⟨rfl, fun _ => rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h, fun h => PrivMode.noConfusion h, fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
private theorem ite_some_elim {α : Type} {c : Bool} {a b : Option α} {x : α}
    (h : (if c = true then a else b) = some x) :
    (c = true ∧ a = some x) ∨ (c = false ∧ b = some x) := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩
private theorem opt_ite_elim_P {α : Type} {P : Prop} {c : Bool} {a b : Option α} {x : α}
    (h : (if c = true then a else b) = some x) (ha : a = some x → P) (hb : b = some x → P) : P :=
  match c, h with | false, h => hb (by simpa using h) | true, h => ha (by simpa using h)
private theorem bv_ite_P {α : Type} {P : α → Prop} {c : Bool} {a b : α} (ha : P a) (hb : P b) :
    P (if c = true then a else b) := match c with | false => hb | true => ha
private theorem effects_all_mono {Data : Type} {w : Nat} {e : Kraken.Effects Data w}
    {P Q : Kraken.MachineState Data → Prop} (hImp : ∀ s, P s → Q s) (hAll : e.All P) : e.All Q := by
  induction e with
  | done s => exact hImp s hAll
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () hAll
  | nonmem_load _ _ _ _ _ | nonmem_store _ _ _ _ _ | divide_error | unaligned_sp _
  | gp_unaligned _ _ | unimplemented _ => exact False.elim hAll
  | undefined _ ih => exact fun v => ih v (hAll v)
private theorem all_require_read {Data : Type} {w : Nat} (a sz : BitVec w)
    (k : Unit → Kraken.Effects Data w) (P : Kraken.MachineState Data → Prop) :
    (Kraken.require_access .require_read_access a sz k).All P = (k ()).All P := by
  dsimp only [Kraken.require_access]; split <;> rfl
private theorem all_require_write {Data : Type} {w : Nat} (a sz : BitVec w)
    (k : Unit → Kraken.Effects Data w) (P : Kraken.MachineState Data → Prop) :
    (Kraken.require_access .require_write_access a sz k).All P = (k ()).All P := by
  dsimp only [Kraken.require_access]; split <;> rfl
private theorem all_ite_branch {Data : Type} {w : Nat} {c : Bool} {e1 e2 : Kraken.Effects Data w}
    {P Q : Kraken.MachineState Data → Prop} (h1 : e1.All P → e1.All Q) (h2 : e2.All P → e2.All Q)
    (hAll : (if c = true then e1 else e2).All P) : (if c = true then e1 else e2).All Q :=
  match c, hAll with | false, h => h2 h | true, h => h1 h
private theorem all_ite_false {Data : Type} {w : Nat} {p : Prop} [Decidable p]
    {e u : Kraken.Effects Data w} {P Q : Kraken.MachineState Data → Prop}
    (hu : u.All P → False) (h : (if p then e else u).All P) (he : p → e.All P → e.All Q) :
    (if p then e else u).All Q :=
  if hp : p then by simpa [hp] using he hp (by simpa [hp] using h)
  else False.elim (hu (by simpa [hp] using h))
private theorem pc64_toNat (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toUInt64.toNat = x.toNat := by
  change (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.toNat = x.toNat
  rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))
private theorem pc64_setWidth32 (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x :=
  BitVec.eq_of_toNat_eq (by
    rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.mod_eq_of_lt x.isLt])
private theorem extract01_eq_zero_iff_even (pc : BitVec 32) :
    pc.extractLsb' 0 1 = 0#1 ↔ pc.toNat % 2 = 0 :=
  ⟨fun h => by simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat h,
   fun h => BitVec.eq_of_toNat_eq (by simpa [BitVec.extractLsb'_toNat] using h)⟩
private theorem getLsbD0_of_extract01 (pc : BitVec 32) (h : pc.extractLsb' 0 1 = 0#1) :
    pc.getLsbD 0 = false := by
  simpa [BitVec.getLsbD_extractLsb'] using congrArg (fun v : BitVec 1 => v.getLsbD 0) h
private theorem wordAlign32_add_of_even (pc : BitVec 32) (hEv : pc.extractLsb' 0 1 = 0#1) :
    (pc.extractLsb' 1 1 = 0#1 → wordAlign32 pc = pc) ∧
    (pc.extractLsb' 1 1 = 1#1 → wordAlign32 pc + 2#32 = pc) := by
  have h2 := (extract01_eq_zero_iff_even pc).mp hEv; have hwa := wordAlign32_toNat pc
  have hlt := pc.isLt
  refine ⟨fun hb => BitVec.eq_of_toNat_eq ?_, fun hb => BitVec.eq_of_toNat_eq ?_⟩ <;>
    (have ht := congrArg BitVec.toNat hb
     simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at ht
     (try rw [BitVec.toNat_add, BitVec.toNat_ofNat]); rw [hwa]; omega)
private theorem readWord32_halves (mem : PhysMem) (a : BitVec 32) :
    (mem.readWord32 a).extractLsb' 0 16 = mem (a + 1#32) ++ mem a ∧
    (mem.readWord32 a).extractLsb' 16 16 = mem (a + 3#32) ++ mem (a + 2#32) := by
  refine ⟨BitVec.eq_of_getLsbD_eq fun i hi => ?_, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩ <;>
    (simp only [PhysMem.readWord32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi,
       decide_true, Bool.true_and, Nat.zero_add]; by_cases h8 : i < 8)
  · simp [h8]
  · simp [h8, show i - 8 < 8 by omega]
  · simp [h8, show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega,
      show 16 + i - 8 - 8 = i by omega]
  · simp [h8, show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega,
      show ¬(16 + i - 8 - 8 < 8) by omega, show 16 + i - 8 - 8 - 8 = i - 8 by omega]
private theorem byteAt_eq_codeMem {codeMem : PhysMem} {baseAddr pc : BitVec 32} {img : ByteArray}
    (hImg : PhysMemHasBytes codeMem baseAddr img) (hM2 : InM2Aperture baseAddr img.size)
    (hLo : baseAddr.toNat ≤ pc.toNat) {k : Nat} (hLt : pc.toNat - baseAddr.toNat + k < img.size) :
    (byteAt img (pc.toNat - baseAddr.toNat + k)).toBitVec = codeMem (pc + BitVec.ofNat 32 k) := by
  unfold byteAt; simp only [hLt, ↓reduceDIte]; rw [← hImg _ hLt]; congr 1
  apply BitVec.eq_of_toNat_eq; have hnw := hM2.no_wrap; have := pc.isLt
  rw [hM2.offset_toNat hLt, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
private theorem readU16LE_eq_wordAlign_half {codeMem : PhysMem} {baseAddr pc : BitVec 32}
    {img : ByteArray} (hImg : PhysMemHasBytes codeMem baseAddr img)
    (hM2 : InM2Aperture baseAddr img.size) (hEv : pc.extractLsb' 0 1 = 0#1)
    (hLo : baseAddr.toNat ≤ pc.toNat) (h2 : pc.toNat - baseAddr.toNat + 2 ≤ img.size) :
    readU16LE img (pc.toNat - baseAddr.toNat) =
      if pc.extractLsb' 1 1 = 1#1 then (codeMem.readWord32 (wordAlign32 pc)).extractLsb' 16 16
      else (codeMem.readWord32 (wordAlign32 pc)).extractLsb' 0 16 := by
  have hb0 := byteAt_eq_codeMem hImg hM2 hLo (k := 0) (by omega)
  simp only [Nat.add_zero, BitVec.add_zero] at hb0
  unfold readU16LE; rw [hb0, byteAt_eq_codeMem hImg hM2 hLo (k := 1) (by omega)]
  rcases bv1_cases (pc.extractLsb' 1 1) with h0 | h1
  · simp only [h0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
    rw [(wordAlign32_add_of_even pc hEv).1 h0, (readWord32_halves codeMem pc).1]
  · simp only [h1, ↓reduceIte]; have hwa := (wordAlign32_add_of_even pc hEv).2 h1
    have h3 : wordAlign32 pc + 3#32 = pc + 1#32 :=
      (BitVec.add_assoc (wordAlign32 pc) 2#32 1#32).symm.trans (congrArg (· + 1#32) hwa)
    rw [(readWord32_halves codeMem _).2, hwa, h3]
private theorem readU32LE_eq_spanning {codeMem : PhysMem} {baseAddr pc : BitVec 32}
    {img : ByteArray} (hImg : PhysMemHasBytes codeMem baseAddr img)
    (hM2 : InM2Aperture baseAddr img.size) (hEv : pc.extractLsb' 0 1 = 0#1)
    (hB1 : pc.extractLsb' 1 1 = 1#1) (hLo : baseAddr.toNat ≤ pc.toNat)
    (h4 : pc.toNat - baseAddr.toNat + 4 ≤ img.size) :
    readU32LE img (pc.toNat - baseAddr.toNat) =
      (codeMem.readWord32 (wordAlign32 pc + 4#32)).extractLsb' 0 16 ++
      (codeMem.readWord32 (wordAlign32 pc)).extractLsb' 16 16 := by
  have hwa := (wordAlign32_add_of_even pc hEv).2 hB1
  have hb0 := byteAt_eq_codeMem hImg hM2 hLo (k := 0) (by omega)
  simp only [Nat.add_zero, BitVec.add_zero] at hb0
  unfold readU32LE; rw [hb0, byteAt_eq_codeMem hImg hM2 hLo (k := 1) (by omega),
    byteAt_eq_codeMem hImg hM2 hLo (k := 2) (by omega),
    byteAt_eq_codeMem hImg hM2 hLo (k := 3) (by omega),
    (readWord32_halves codeMem _).1, (readWord32_halves codeMem _).2]
  have h2 : wordAlign32 pc + 3#32 = pc + 1#32 :=
    (BitVec.add_assoc (wordAlign32 pc) 2#32 1#32).symm.trans (congrArg (· + 1#32) hwa)
  have h3 : wordAlign32 pc + 4#32 = pc + 2#32 :=
    (BitVec.add_assoc (wordAlign32 pc) 2#32 2#32).symm.trans (congrArg (· + 2#32) hwa)
  have h4' : wordAlign32 pc + 4#32 + 1#32 = pc + 3#32 := by rw [h3, BitVec.add_assoc]; rfl
  rw [hwa, h2, h4', h3]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h16 : i < 16; · by_cases h8 : i < 8 <;> simp [h16, h8, show i < 24 by omega]
  · by_cases h24 : i < 24; · simp [h16, h24, show i - 16 < 8 by omega]
    · simp [h16, h24, show ¬(i - 16 < 8) by omega, show i - 16 - 8 = i - 24 by omega]
private theorem bv32_append16_lo16 (hi lo : BitVec 16) : (hi ++ lo).extractLsb' 0 16 = lo :=
  BitVec.eq_of_getLsbD_eq fun i hi' => by
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi', Nat.zero_add, decide_true,
      Bool.true_and, ↓reduceIte]
private theorem bv32_append16_lo2 (hi lo : BitVec 16) :
    (hi ++ lo).extractLsb' 0 2 = lo.extractLsb' 0 2 := BitVec.eq_of_getLsbD_eq fun i hi' => by
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi', show i < 16 by omega,
    Nat.zero_add, decide_true, Bool.true_and, ↓reduceIte]
private theorem regsAgree32_set' {regs : Fin 32 → BitVec 32} {kr : RegFile 32}
    (h : regsAgree32 regs kr) (r : Reg) (v : BitVec 32) :
    regsAgree32 (regFileWrite regs r.toFin v) (kr.set r v) := by
  intro r'; rw [RegFile.get_set, regFileWrite]
  have hNz : (r ≠ .x0) ↔ (r.toFin.val ≠ 0) := by cases r <;> decide
  by_cases hr : r' = r
  · rcases hr with rfl
    by_cases h0 : r' = .x0; · subst h0; simp [h .x0, show Reg.x0.toFin = 0 by decide]
    · simp [h0, hNz.mp h0]
  · simp [Ne.symm hr, show r'.toFin ≠ r.toFin from fun e => hr (Reg.toFin_inj.mp e), h r']
private abbrev opAllInt64 : Operation → Prop
  | .LUI _ c | .AUIPC _ c | .JAL _ c | .JALR _ _ c | .BEQ _ _ c | .BNE _ _ c | .BLT _ _ c
  | .BGE _ _ c | .BLTU _ _ c | .BGEU _ _ c | .ADDI _ _ c | .SLTI _ _ c | .SLTIU _ _ c
  | .XORI _ _ c | .ORI _ _ c | .ANDI _ _ c => match c with | .int64 _ => True | _ => False
  | .LB _ m | .LH _ m | .LW _ m | .LBU _ m | .LHU _ m | .SB _ m | .SH _ m | .SW _ m =>
    match m.offset with | .int64 _ => True | _ => False
  | _ => True
private abbrev isRvcAllowedOp : Operation → Prop
  | .LR_W .. | .SC_W .. | .AMO_W .. | .CSRRW .. | .CSRRS .. | .CSRRC ..
  | .CSRRWI .. | .CSRRSI .. | .CSRRCI .. | .MRET | .WFI | .CFLUSH_D_L1 => False
  | _ => True
local macro "elim_opt" body:tactic : tactic =>
  `(tactic| repeat first
    | (intro hx; refine opt_ite_elim_P hx ?_ ?_)
    | (intro hx; cases hx; $body) | (intro hx; cases hx))
local macro "dec_triv" : tactic =>
  `(tactic| (intro hx; refine opt_ite_elim_P hx (fun hx => by
      cases hx; exact ⟨trivial, trivial, fun _ _ _ => trivial⟩) ?_))
local macro "dec_sub" f:ident : tactic =>
  `(tactic| (intro hx; refine opt_ite_elim_P hx (fun hx => by
      unfold $f at hx; dsimp only at hx; revert hx
      elim_opt (exact ⟨trivial, trivial, fun _ _ _ => trivial⟩)) ?_))
local macro "dec_none" f:ident : tactic =>
  `(tactic| (intro hx; refine opt_ite_elim_P hx (fun hx => by unfold $f at hx; cases hx) ?_))
private theorem decode32_op_spec (w : BitVec 32) :
    ∀ ins, decode32 .RV32 w = some ins → opAllInt64 ins.op ∧
      (match ins.op with
       | .JAL rd imm =>
         rvOpcode w = opJal ∧ rd = Reg.ofBitVec5 (rvRd w) ∧ imm = .int64 (rvImmJ w)
       | .JALR rd rs1 imm => rvOpcode w = opJalr ∧ rvFunct3 w = 0#3 ∧
         rd = Reg.ofBitVec5 (rvRd w) ∧ rs1 = Reg.ofBitVec5 (rvRs1 w) ∧ imm = .int64 (rvImmI w)
       | .AMO_W amo rd rs1 rs2 => rvOpcode w = opAmo ∧ rvFunct3 w = 2#3 ∧
         rd = Reg.ofBitVec5 (rvRd w) ∧ rs1 = Reg.ofBitVec5 (rvRs1 w) ∧
         rs2 = Reg.ofBitVec5 (rvRs2 w) ∧ w.extractLsb' 27 5 = match amo with
           | .swap => 0b00001#5 | .add => 0b00000#5 | .xor => 0b00100#5 | .and => 0b01100#5
           | .or => 0b01000#5 | .min => 0b10000#5 | .max => 0b10100#5 | .minu => 0b11000#5
           | .maxu => 0b11100#5
       | _ => True) ∧
      (rvOpcode w ≠ opAmo → rvOpcode w ≠ opMiscMem →
        (rvOpcode w = opSystem → w = 0x00100073#32) → isRvcAllowedOp ins.op) := by
  intro ins; unfold decode32; dsimp only; dec_triv; dec_triv
  intro h; rcases ite_some_elim h with ⟨hc, h⟩ | ⟨_, h⟩
  · cases h; exact ⟨trivial, ⟨beq_iff_eq.mp hc, rfl, rfl⟩, fun _ _ _ => trivial⟩
  rcases ite_some_elim h with ⟨hc, h⟩ | ⟨_, h⟩
  · rcases ite_some_elim h with ⟨hf, h⟩ | ⟨_, h⟩
    · cases h; exact ⟨trivial, ⟨beq_iff_eq.mp hc, beq_iff_eq.mp hf, rfl, rfl, rfl⟩,
        fun _ _ _ => trivial⟩
    · cases h
  revert h; dec_sub decodeBranch; dec_sub decodeLoad; dec_sub decodeStore; dec_sub decodeOpImm
  dec_none decodeOpImm32; dec_sub decodeOpReg; dec_none decodeOpReg32
  intro h; rcases ite_some_elim h with ⟨hc, h⟩ | ⟨_, h⟩
  · have hm := beq_iff_eq.mp hc; unfold decodeMiscMem at h; dsimp only at h; revert h
    elim_opt (exact ⟨trivial, trivial, fun _ hne _ => absurd hm hne⟩)
  rcases ite_some_elim h with ⟨hc, h⟩ | ⟨_, h⟩
  · have ha := beq_iff_eq.mp hc; unfold decodeAmo at h; dsimp only at h
    rcases ite_some_elim h with ⟨hf3, h⟩ | ⟨_, h⟩
    · have hf3' := beq_iff_eq.mp hf3
      rcases ite_some_elim h with ⟨_, hlr⟩ | ⟨_, h⟩
      · revert hlr; elim_opt (exact ⟨trivial, trivial, fun hne _ _ => absurd ha hne⟩)
      rcases ite_some_elim h with ⟨_, hsc⟩ | ⟨_, h⟩
      · cases hsc; exact ⟨trivial, trivial, fun hne _ _ => absurd ha hne⟩
      repeat first
        | (rcases ite_some_elim h with ⟨hf5, h1⟩ | ⟨_, h⟩
           · cases h1; exact ⟨trivial, ⟨ha, hf3', rfl, rfl, rfl, beq_iff_eq.mp hf5⟩,
               fun hne _ _ => absurd ha hne⟩)
        | cases h
    · cases h
  rcases ite_some_elim h with ⟨hc, h⟩ | ⟨_, h⟩
  · have hsys := beq_iff_eq.mp hc; unfold decodeSystem at h; dsimp only at h
    rcases ite_some_elim h with ⟨_, h0⟩ | ⟨hf3Ne, h0⟩
    · revert h0; dec_triv; dec_triv; intro h0
      repeat first
        | (rcases ite_some_elim h0 with ⟨hw, h1⟩ | ⟨_, h0⟩
           · cases h1; exact ⟨trivial, trivial, fun _ _ heb => by
               have h3 := beq_iff_eq.mp hw; rw [heb hsys] at h3; cases h3⟩)
        | cases h0
    · have hNotEb : w ≠ 0x00100073#32 := fun heq => by rw [heq] at hf3Ne; cases hf3Ne
      revert h0; elim_opt (exact ⟨trivial, trivial, fun _ _ heb => absurd (heb hsys) hNotEb⟩)
  · cases h

/-! ## 1. 16-Bit RVC Fetch / Decompress Bridge (`DecompBufInv`, `PipeRvcInv`) -/
/-- 2-byte PC alignment predicate (`pc[0] = 0#1`), relaxing M3's 4-byte `extractLsb' 0 2 = 0#2`. -/
@[expose] public def pcAligned2 (pc : BitVec 32) : Prop := pc.extractLsb' 0 1 = 0#1
public theorem pcAligned2_of_aligned4 {pc : BitVec 32} (h : pc.extractLsb' 0 2 = 0#2) :
    pcAligned2 pc := (bv32_extract01_of_extract02 pc h).1
private theorem pcAligned2_add2 {pc : BitVec 32} (h : pcAligned2 pc) : pcAligned2 (pc + 2#32) := by
  rw [pcAligned2, extract01_eq_zero_iff_even] at h ⊢; simp [BitVec.toNat_add]; omega
private theorem pcAligned2_add4 {pc : BitVec 32} (h : pcAligned2 pc) : pcAligned2 (pc + 4#32) := by
  rw [pcAligned2, extract01_eq_zero_iff_even] at h ⊢; simp [BitVec.toNat_add]; omega
set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **RVC Halfword-Stitcher Buffer Invariant:** couples `Fetch.DecompStateRec` + `s2Pc` to `codeMem`
across aligned, upper-half, and spanning halfword fetch states. -/
public structure DecompBufInv (codeMem : PhysMem) (s2Pc : BitVec 32)
    (dec : Fetch.DecompStateRec) : Prop where
  decodePcAligned2 : pcAligned2 dec.decodePc
  bufThrow2Mutex   : ¬(dec.bufValid = 1#1 ∧ dec.throw2Reg = 1#1)
  bufValidSpec     : dec.bufValid = 1#1 → dec.decodePc.extractLsb' 1 1 = 1#1 ∧
    dec.bufData = (codeMem.readWord32 (wordAlign32 dec.decodePc)).extractLsb' 16 16 ∧
    dec.bufData.extractLsb' 0 2 = 3#2 ∧ wordAlign32 s2Pc = wordAlign32 dec.decodePc + 4#32
  bufEmptySpec     : dec.bufValid = 0#1 → wordAlign32 s2Pc = wordAlign32 dec.decodePc ∧
    (dec.decodePc.extractLsb' 1 1 = 1#1 ↔ (dec.throw2Reg ||| s2Pc.extractLsb' 1 1) = 1#1) ∧
    (dec.throw2Reg = 1#1 → (codeMem.readWord32 (wordAlign32 dec.decodePc)).extractLsb' 16 2 ≠ 3#2)
/-- Clean reset / 2-byte jump-redirect establishment of `DecompBufInv`. -/
private theorem decompBufInv_of_clean (codeMem : PhysMem) (pc : BitVec 32) (hAl : pcAligned2 pc)
    (dec : Fetch.DecompStateRec) (hPc : dec.decodePc = pc) (hBuf : dec.bufValid = 0#1)
    (hT2 : dec.throw2Reg = 0#1) : DecompBufInv codeMem pc dec where
  decodePcAligned2 := hPc ▸ hAl
  bufThrow2Mutex   := fun ⟨h1, _⟩ => by rw [hBuf] at h1; cases h1
  bufValidSpec     := fun h1 => by rw [hBuf] at h1; cases h1
  bufEmptySpec     := fun _ => by rw [hPc, hT2]; refine ⟨rfl, by simp, fun h => by cases h⟩
set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **Relaxed 2-Byte-Aligned RVC Pipeline Invariant (`PipeRvcInv`):**
Extends M3's `CoreBareMModeInv` to 2-byte PC alignment (`pcAligned2`) and `DecompBufInv`. -/
public structure PipeRvcInv (codeMem : PhysMem) (s : CoreBridge.CoreWithRams) : Prop where
  coreInv        : coreInvConcrete.holds s
  aesMutex       : PipeAesCtrlMutex (cpuStages s.1)
  bootX0ClrZero  : (RegFile.RegFileStateRec.ofQ (cpuRegFile s.1)).bootX0Clr = 0#1
  fetchBooted    : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).booted = 1#1
  privMachine    : qget((cpuCsrTrap s.1) .file.privilege) = Arch.VexRiscv.PrivMode.machine.toQ
  satpBare       : qget((cpuCsrTrap s.1) .file.satp.mode) = 0#1
  pcRegAligned2  : pcAligned2 (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg
  s2PcAligned2   : pcAligned2 (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Pc
  decompBufInv   : DecompBufInv codeMem (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Pc
                     (Fetch.DecompStateRec.ofQ (cpuDecomp s.1))
  ptwIdle        : qget((cpuMmu s.1) .ptw.state) = 0#3
  ptwShareZero   : qget((cpuStages s.1) .ptwShare.mem) = 0#1 ∧
                   qget((cpuStages s.1) .ptwShare.wb) = 0#1
  dbusForkEnOne  : qget((cpuDbusAxi s.1) .forkAddrEn) = 1#1 ∧
                   qget((cpuDbusAxi s.1) .forkDataEn) = 1#1
  icDecTlbBypass : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
                   qget((cpuICache s.1) .decode.mmu.tlb.isPaging) = 0#1 ∧
                   qget((cpuICache s.1) .decode.mmu.tlb.allowExec) = 1#1 ∧
                   qget((cpuICache s.1) .decode.mmu.tlb.exception) = 0#1 ∧
                   qget((cpuICache s.1) .decode.mmu.tlb.refilling) = 0#1
public theorem pipeRvcInv_of_bareMMode (codeMem : PhysMem) {s : CoreBridge.CoreWithRams}
    (hBare : CoreBareMModeInv s)
    (hS2Eq : wordAlign32 (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Pc =
             wordAlign32 (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc) :
    PipeRvcInv codeMem s where
  coreInv := hBare.coreInv; aesMutex := hBare.aesMutex; bootX0ClrZero := hBare.bootX0ClrZero
  fetchBooted := hBare.fetchBooted; privMachine := hBare.privMachine; satpBare := hBare.satpBare
  pcRegAligned2 := pcAligned2_of_aligned4 hBare.pcRegAligned
  s2PcAligned2 := pcAligned2_of_aligned4 hBare.s2PcAligned
  decompBufInv :=
    { decodePcAligned2 := pcAligned2_of_aligned4 hBare.decodePcAligned
      bufThrow2Mutex := fun ⟨h1, _⟩ => by rw [hBare.decompBufZero] at h1; cases h1
      bufValidSpec := fun h1 => by rw [hBare.decompBufZero] at h1; cases h1
      bufEmptySpec := fun _ =>
        ⟨hS2Eq, by rw [(bv32_extract01_of_extract02 _ hBare.decodePcAligned).2,
           hBare.decompThrow2Zero, (bv32_extract01_of_extract02 _ hBare.s2PcAligned).2]; simp,
         fun h => by rw [hBare.decompThrow2Zero] at h; cases h⟩ }
  ptwIdle := hBare.ptwIdle; ptwShareZero := hBare.ptwShareZero
  dbusForkEnOne := hBare.dbusForkEnOne; icDecTlbBypass := hBare.icDecTlbBypass
/-- Live evaluation wrappers for `Fetch.{rvcStitcher, decompNext}` (`injectFsm = 0#3`). -/
@[expose] public def rvcStitchEval (dec : Fetch.DecompStateRec) (s2PcB1 : BitVec 1)
    (rspInst injectInst : BitVec 32) : Fetch.RvcStitchOutRec :=
  Fetch.RvcStitchOutRec.ofQ ((Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
    DecodeSpecs.rvcDecompEval (.const dec.toQ) (.const s2PcB1) (.const 1#1)
    (.const rspInst) (.const 0#3) (.const injectInst) (.const 0#1)).interp)
@[expose] public def decompStepEval (dec : Fetch.DecompStateRec) (resetVec rspInst : BitVec 32)
    (sw : Fetch.RvcStitchOutRec) : Fetch.DecompStateRec :=
  let stepIn : Fetch.DecompStepInRec :=
    { icData := rspInst, decIsStuck := 0#1, decRemoveIt := 0#1, decFlushNext := 0#1
    , decIsFiring := 1#1, jumpValid := 0#1, jumpPc := 0#32, decompInValid := 1#1
    , decompOutValid := sw.decompOutValid, throw2 := sw.throw2, bufFill := sw.bufFill
    , nextThrow2 := sw.nextThrow2, injectedDecode := sw.injectedDecode
    , decodeIsRvc := sw.decodeIsRvc }
  Fetch.DecompStateRec.ofQ ((Fetch.decompNext (var := QType.interp) (fn := QType.interpFn)
    (.const 0#1) (.const resetVec) (.const dec.toQ) (.const stepIn.toQ)).interp)
/-- Live Bao1x RVC-aware datapath step (`Core.lean:840, 847`, unit-level with `pred = 0#1`):
evaluates live EX units with `isRvc` on `JAL`/`JALR` (`+2` vs `+4` link & 2-byte `IALIGN` matching
both Bao1x `branchUnitFn` and Kraken `.rv32imacM` `hasC = true`), delegating non-jumps to M3's
`bao1xDatapathStep`. -/
@[expose] public def bao1xDatapathStepRvc (isRvc : BitVec 1) (w pc : BitVec 32)
    (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32) :
    Kraken.RISCV.Effects 32 :=
  let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
  match c.branchCtrl with
  | .jal | .jalr =>
    match c.envCtrl, c.isCsr, c.memMgmt, c.memEn with
    | .none, 0#1, 0#1, 0#1 =>
      let rd := Reg.ofBitVec5 (w.extractLsb' 7 5)
      let rs1 := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5))
      let rs2 := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)); let instHi := w.extractLsb' 7 25
      let srcOut := evalQFns AluBranchShift.srcPluginFn (isRvc, rs1, rs2, pc, instHi,
        c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
      let aluOut := evalQFns AluBranchShift.intAluFn (c.aluCtrl.toQ, c.aluBwCtrl.toQ, srcOut, ())
      let brOut := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
        (c.branchCtrl.toQ, 0#1, isRvc, rs1, pc.extractLsb' 1 31, instHi, srcOut, ()))
      let s' := if c.rfWe == 1#1 then { s with regs := s.regs.set rd aluOut } else s
      if brOut.branchDo == 1#1 then
        let tgt32 : BitVec 32 := (brOut.targetPcHi ++ 0#1).cast (by decide)
        jmp32 tgt32 s'
      else next s'
    | _, _, _, _ => bao1xDatapathStep w pc s next jmp32
  | _ => bao1xDatapathStep w pc s next jmp32
private theorem rvcStitch_valid_of_out (rvcFn : BitVec 16 → BitVec 32)
    (dec : Fetch.DecompStateRec) (s2PcB1 : BitVec 1) (rspInst injectInst : BitVec 32) :
    let sw := Fetch.RvcStitchOutRec.ofQ ((Fetch.rvcStitcher (var := QType.interp)
      (fn := QType.interpFn) rvcFn (.const dec.toQ) (.const s2PcB1) (.const 1#1)
      (.const rspInst) (.const 0#3) (.const injectInst) (.const 0#1)).interp)
    (dec.bufValid = 1#1 → sw.decompOutValid = 1#1) ∧
    (dec.bufValid = 0#1 → ((dec.throw2Reg ||| s2PcB1) = 0#1 ∨ rspInst.extractLsb' 16 2 ≠ 3#2) →
      sw.decompOutValid = 1#1) ∧ (sw.decompOutValid = 1#1 → sw.decodeIsValid = 1#1) := by
  rcases dec with ⟨dPc, bData, bV, bVL, t2L, t2R⟩
  dsimp only [Fetch.rvcStitcher, Fetch.RvcStitchOutRec.ofQ, Fetch.DecompStateRec.toQ,
    Fetch.RvcStitchOut, Fetch.RvcStitchOutRec.qtype, Fetch.DecompState,
    Fetch.DecompStateRec.qtype]; dsimp_qcore
  refine ⟨fun h1 => by subst h1; simp, fun h0 hC => ?_, fun h => by rw [h]; decide⟩
  subst h0; rcases hC with ht0 | hHi; · simp [ht0]
  · simp [(qne_eq_one_iff _ 3#2).mpr hHi]
private theorem decompStepEval_pc (dec : Fetch.DecompStateRec) (rv rsp : BitVec 32)
    (sw : Fetch.RvcStitchOutRec) (hInj0 : sw.injectedDecode = 0#1) :
    (decompStepEval dec rv rsp sw).decodePc =
      dec.decodePc + (if sw.decodeIsRvc = 1#1 then 2#32 else 4#32) :=
  decompNext_decodePc_step_spec rv dec _ rfl rfl hInj0
/-- **Live RVC Halfword Stitch & `+2` PC Advance:** on any legal 16-bit RV32C halfword under
`DecompBufInv`, live `rvcStitchEval` outputs `exp32` (`legal = 1#1`) and `decodePc' = pc + 2`. -/
private theorem bao1x_rvc_stitch_and_pc_step
    (img : ByteArray) (baseAddr : BitVec 32) (codeMem : PhysMem) (s2Pc : BitVec 32)
    (dec : Fetch.DecompStateRec) (resetVec injectInst exp32 : BitVec 32)
    (hImg : PhysMemHasBytes codeMem baseAddr img) (hM2 : InM2Aperture baseAddr img.size)
    (hInv : DecompBufInv codeMem s2Pc dec) (hLo : baseAddr.toNat ≤ dec.decodePc.toNat)
    (h2 : dec.decodePc.toNat - baseAddr.toNat + 2 ≤ img.size)
    (hExp : expandRvc .RV32 (readU16LE img (dec.decodePc.toNat - baseAddr.toNat)) = some exp32) :
    let rspInst := codeMem.readWord32 (wordAlign32 s2Pc)
    let sw := rvcStitchEval dec (s2Pc.extractLsb' 1 1) rspInst injectInst
    let dec' := decompStepEval dec resetVec rspInst sw
    sw.decompOutValid = 1#1 ∧ sw.decodeIsValid = 1#1 ∧ sw.decodeIsRvc = 1#1 ∧
    sw.injectedDecode = 0#1 ∧ sw.decodeInst = exp32 ∧ DecodeSpecs.rv32LegalEval exp32 = 1#1 ∧
    dec'.decodePc = dec.decodePc + 2#32 ∧ pcAligned2 dec'.decodePc ∧
    ¬(dec'.bufValid = 1#1 ∧ dec'.throw2Reg = 1#1) := by
  let rspInst := codeMem.readWord32 (wordAlign32 s2Pc)
  let sw := rvcStitchEval dec (s2Pc.extractLsb' 1 1) rspInst injectInst
  have hLoNe3 : (readU16LE img (dec.decodePc.toNat - baseAddr.toNat)).extractLsb' 0 2 ≠ 3#2 := by
    intro h3; unfold expandRvc at hExp
    cases hl : rvcLegal (readU16LE img (dec.decodePc.toNat - baseAddr.toNat)) with
    | false => rw [hl] at hExp; cases hExp
    | true => unfold rvcLegal at hl; rw [h3] at hl; simp at hl
  have hHalf := readU16LE_eq_wordAlign_half hImg hM2 hInv.decodePcAligned2 hLo h2
  have hBuf0 : dec.bufValid = 0#1 := by
    rcases bv1_cases dec.bufValid with h0 | h1; · exact h0
    · obtain ⟨hB1, hData, hLo3, _⟩ := hInv.bufValidSpec h1; simp only [hB1, ↓reduceIte] at hHalf
      exact absurd hLo3 (by rw [hData, ← hHalf]; exact hLoNe3)
  obtain ⟨hS2Wa, hB1Iff, hT2Hi⟩ := hInv.bufEmptySpec hBuf0
  have hSpec := rvcStitcher_spec DecodeSpecs.rvcDecompEval dec (s2Pc.extractLsb' 1 1) 1#1
    rspInst 0#3 injectInst 0#1
  have hVal := rvcStitch_valid_of_out DecodeSpecs.rvcDecompEval dec (s2Pc.extractLsb' 1 1)
    rspInst injectInst
  have hRawLo : (stitchRaw32 dec (s2Pc.extractLsb' 1 1) 1#1 rspInst).extractLsb' 0 16 =
      readU16LE img (dec.decodePc.toNat - baseAddr.toNat) := by
    unfold stitchRaw32
    simp only [hBuf0, show (1#1 != 0#1) = true by decide, show (0#1 != 0#1) = false by decide,
      Bool.false_eq_true, ↓reduceIte, bv32_append16_lo16, rspInst, hS2Wa]; rw [hHalf]
    rcases bv1_cases (dec.decodePc.extractLsb' 1 1) with hb0 | hb1
    · have ht0 : (dec.throw2Reg ||| s2Pc.extractLsb' 1 1) = 0#1 := by
        rcases bv1_cases (dec.throw2Reg ||| s2Pc.extractLsb' 1 1) with ht | ht; · exact ht
        · exact absurd (hB1Iff.mpr ht) (by rw [hb0]; decide)
      simp [hb0, ht0]
    · simp [hb1, hB1Iff.mp hb1]
  have hIsRvc : sw.decodeIsRvc = 1#1 := hSpec.1.mpr (by
    rw [(bv_extract_extract _ (s1 := 0) (len1 := 16) (s2 := 0) (len2 := 2) (by decide)).symm,
      hRawLo]; exact hLoNe3)
  obtain ⟨hInj0, hDecInst⟩ := hSpec.2.1 rfl
  obtain ⟨hDecompEq, hLeg⟩ := bao1x_rvcDecomp_of_kraken _ exp32 hExp
  have hOutValid : sw.decompOutValid = 1#1 := hVal.2.1 hBuf0 (by
    rcases bv1_cases (dec.throw2Reg ||| s2Pc.extractLsb' 1 1) with ht0 | ht1; · exact Or.inl ht0
    · right; have hB1 := hB1Iff.mpr ht1; simp only [hB1, ↓reduceIte] at hHalf
      rw [(bv_extract_extract rspInst (s1 := 16) (len1 := 16) (s2 := 0) (len2 := 2)
        (by decide)).symm]; dsimp only [rspInst]; rw [hS2Wa, ← hHalf]; exact hLoNe3)
  have hPcStep : (decompStepEval dec resetVec rspInst sw).decodePc = dec.decodePc + 2#32 := by
    simpa [hIsRvc] using decompStepEval_pc dec resetVec rspInst sw hInj0
  have hMutex' := decompNext_not_bufValid_and_throw2Reg_preserved DecodeSpecs.rvcDecompEval
    0#1 resetVec dec (s2Pc.extractLsb' 1 1) 1#1 rspInst 0#3 injectInst 0#1 0#1 0#1 0#1 1#1 0#1 0#32
    hInv.bufThrow2Mutex (fun ht => by dsimp only [rspInst]; rw [hS2Wa]; exact hT2Hi ht)
  refine ⟨hOutValid, hVal.2.2 hOutValid, hIsRvc, hInj0, ?_, hLeg,
    hPcStep, hPcStep ▸ pcAligned2_add2 hInv.decodePcAligned2, hMutex'⟩
  dsimp only [sw, rvcStitchEval] at hIsRvc ⊢; rw [hDecInst]
  simp only [hIsRvc, ↓reduceIte, hRawLo, hDecompEq]
/-- **Unaligned 32-Bit Spanning Halfword Stitch:** when `dec.bufValid = 1#1` (`decodePc[1] = 1#1`),
live `rvcStitchEval` reconstructs `readU32LE img off` (`isRvc = 0#1`) and `decodePc' = pc + 4`. -/
public theorem bao1x_rvc_spanning32_stitch
    (img : ByteArray) (baseAddr : BitVec 32) (codeMem : PhysMem) (s2Pc : BitVec 32)
    (dec : Fetch.DecompStateRec) (resetVec injectInst : BitVec 32)
    (hImg : PhysMemHasBytes codeMem baseAddr img) (hM2 : InM2Aperture baseAddr img.size)
    (hInv : DecompBufInv codeMem s2Pc dec) (hBuf1 : dec.bufValid = 1#1)
    (hLo : baseAddr.toNat ≤ dec.decodePc.toNat)
    (h4 : dec.decodePc.toNat - baseAddr.toNat + 4 ≤ img.size) :
    let rspInst := codeMem.readWord32 (wordAlign32 s2Pc)
    let sw := rvcStitchEval dec (s2Pc.extractLsb' 1 1) rspInst injectInst
    let dec' := decompStepEval dec resetVec rspInst sw
    sw.decompOutValid = 1#1 ∧ sw.decodeIsValid = 1#1 ∧ sw.decodeIsRvc = 0#1 ∧
    sw.decodeInst = readU32LE img (dec.decodePc.toNat - baseAddr.toNat) ∧
    dec'.decodePc = dec.decodePc + 4#32 ∧ pcAligned2 dec'.decodePc := by
  let rspInst := codeMem.readWord32 (wordAlign32 s2Pc)
  let sw := rvcStitchEval dec (s2Pc.extractLsb' 1 1) rspInst injectInst
  obtain ⟨hB1, hData, hLo3, hS2Wa⟩ := hInv.bufValidSpec hBuf1
  have hSpec := rvcStitcher_spec DecodeSpecs.rvcDecompEval dec (s2Pc.extractLsb' 1 1) 1#1
    rspInst 0#3 injectInst 0#1
  have hVal := rvcStitch_valid_of_out DecodeSpecs.rvcDecompEval dec (s2Pc.extractLsb' 1 1)
    rspInst injectInst
  have hRawEq : stitchRaw32 dec (s2Pc.extractLsb' 1 1) 1#1 rspInst =
      readU32LE img (dec.decodePc.toNat - baseAddr.toNat) := by
    unfold stitchRaw32
    simp only [hBuf1, show (1#1 != 0#1) = true by decide, ↓reduceIte, rspInst, hS2Wa, hData]
    exact (readU32LE_eq_spanning hImg hM2 hInv.decodePcAligned2 hB1 hLo h4).symm
  have hIsRvc0 : sw.decodeIsRvc = 0#1 := by
    rcases bv1_cases sw.decodeIsRvc with h0 | h1; · exact h0
    · exfalso; apply hSpec.1.mp h1; unfold stitchRaw32
      simp only [hBuf1, show (1#1 != 0#1) = true by decide, ↓reduceIte, bv32_append16_lo2]
      exact hLo3
  obtain ⟨hInj0, hDecInst⟩ := hSpec.2.1 rfl; have hOutValid := hVal.1 hBuf1
  have hPcStep : (decompStepEval dec resetVec rspInst sw).decodePc = dec.decodePc + 4#32 := by
    simpa [hIsRvc0] using decompStepEval_pc dec resetVec rspInst sw hInj0
  refine ⟨hOutValid, hVal.2.2 hOutValid, hIsRvc0, ?_,
    hPcStep, hPcStep ▸ pcAligned2_add4 hInv.decodePcAligned2⟩
  dsimp only [sw, rvcStitchEval] at hIsRvc0 ⊢; rw [hDecInst]
  simp only [hIsRvc0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte, hRawEq]
private theorem srcPlugin_isRvc_eq_of_ne_pcInc (rs1 rs2 pc : BitVec 32) (instHi : BitVec 25)
    (s1 : Src1Ctrl) (s2 : Src2Ctrl) (fz lu us : BitVec 1) (hNe : s1 ≠ .pcInc) :
    evalQFns AluBranchShift.srcPluginFn
      (1#1, rs1, rs2, pc, instHi, s1.toQ, s2.toQ, fz, lu, us, ()) =
    evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2, pc, instHi, s1.toQ, s2.toQ, fz, lu, us, ()) := by
  cases s1 with
  | pcInc => exact absurd rfl hNe
  | rs1 | imu | urs1 =>
    dsimp only [evalQFns, AluBranchShift.srcPluginFn, AluBranchShift.srcPluginCore, Src1Ctrl.toQ]
    dsimp_qcore; rfl
private theorem branchUnit_isRvc_eq_of_pred0 (br : BranchCtrl) (rs1 : BitVec 32)
    (pcHi : BitVec 31) (instHi : BitVec 25) (src : AluBranchShift.SrcOut.qtype.interp) :
    evalQFns AluBranchShift.branchUnitFn (br.toQ, 0#1, 1#1, rs1, pcHi, instHi, src, ()) =
    evalQFns AluBranchShift.branchUnitFn (br.toQ, 0#1, 0#1, rs1, pcHi, instHi, src, ()) := by
  cases br <;> (dsimp only [evalQFns, AluBranchShift.branchUnitFn, AluBranchShift.branchUnitCore,
    BranchCtrl.toQ]; dsimp_qcore; rfl)
private theorem rvc_jump_eval (rs1 rs2 pc : BitVec 32) (instHi : BitVec 25)
    (bw : AluBitwiseCtrl) (lu : BitVec 1) :
    let src := evalQFns AluBranchShift.srcPluginFn
      (1#1, rs1, rs2, pc, instHi, Src1Ctrl.pcInc.toQ, Src2Ctrl.pc.toQ, 0#1, lu, 0#1, ())
    let boJ := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (BranchCtrl.jal.toQ, 0#1, 1#1, rs1, pc.extractLsb' 1 31, instHi, src, ()))
    let boR := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (BranchCtrl.jalr.toQ, 0#1, 1#1, rs1, pc.extractLsb' 1 31, instHi, src, ()))
    evalQFns AluBranchShift.intAluFn (AluCtrl.addSub.toQ, bw.toQ, src, ()) = 2#32 + pc ∧
    boJ.branchDo = 1#1 ∧ boJ.targetPcHi =
      (((pc.extractLsb' 1 31 ++ 0#1).cast (by decide : 31 + 1 = 32)) + (AluBranchShift.immJ
        (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp).extractLsb' 1 31 ∧
    boR.branchDo = 1#1 ∧ boR.targetPcHi = (rs1 + (AluBranchShift.immI
      (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp).extractLsb' 1 31 := by
  dsimp only
  have hSrc : (evalQFns AluBranchShift.srcPluginFn (1#1, rs1, rs2, pc, instHi,
      Src1Ctrl.pcInc.toQ, Src2Ctrl.pc.toQ, 0#1, lu, 0#1, ())).2.2.1 = 2#32 + pc := by
    dsimp only [evalQFns, AluBranchShift.srcPluginFn, AluBranchShift.srcPluginCore,
      Src1Ctrl.toQ, Src2Ctrl.toQ]; dsimp_qcore; rfl
  generalize evalQFns AluBranchShift.srcPluginFn _ = src at hSrc ⊢
  refine ⟨by dsimp only [evalQFns, AluBranchShift.intAluFn, AluBranchShift.intAluCore,
      AluCtrl.toQ]; dsimp_qcore; exact hSrc, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [evalQFns, AluBranchShift.branchUnitFn, AluBranchShift.branchUnitCore,
    AluBranchShift.BranchOut.ofQ, AluBranchShift.BranchOut.qtype, BranchCtrl.toQ]; dsimp_qcore
  all_goals first | rfl | simp
private theorem setMachineData_if_rfWe' (s : MachineData 32) (rd5 : BitVec 5) (v : BitVec 32) :
    (if (BitVec.ofBool (rd5 != 0#5) == 1#1) = true then
      { regs := s.regs.set (Reg.ofBitVec5 rd5) v, dmem := s.dmem, csrs := s.csrs }
     else s) = { regs := s.regs.set (Reg.ofBitVec5 rd5) v, dmem := s.dmem, csrs := s.csrs } := by
  by_cases h : rd5 = 0#5
  · subst h; have h0 : Reg.ofBitVec5 0#5 = .x0 := rfl; rcases s with ⟨r, m, c⟩; simp [h0]
  · simp [bne_iff_ne.mpr h]
private theorem bv32_hi31_append0_eq_and_not1 (x : BitVec 32) :
    ((x.extractLsb' 1 31 ++ 0#1).cast (by decide : 31 + 1 = 32)) = x &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases i with
  | zero => simp
  | succ k => simp [hi, show k < 31 by omega, show 1 + k = k + 1 by omega]
private theorem bv32_even_reconstruct (pc : BitVec 32) (hEv : pc.getLsbD 0 = false) :
    ((pc.extractLsb' 1 31 ++ 0#1).cast (by decide : 31 + 1 = 32)) = pc := by
  rw [bv32_hi31_append0_eq_and_not1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases i with
  | zero => simpa using hEv.symm
  | succ k => simp [hi]
local macro "nj_br" hc:term : tactic =>
  `(tactic| (obtain ⟨_, hB⟩ := $hc; first
    | exact Or.inr ⟨by rw [hB.2.2.2.2.2.2.1]; decide, by rw [hB.2.2.2.2.2.2.1]; decide⟩
    | exact Or.inr ⟨by rw [hB.2.2.2.2.2.2.2.1]; decide, by rw [hB.2.2.2.2.2.2.2.1]; decide⟩
    | exact Or.inr ⟨by rw [hB.2.2.2.2.2.2.2.2.1]; decide, by rw [hB.2.2.2.2.2.2.2.2.1]; decide⟩
    | exact Or.inr ⟨by rw [hB.2.2.2.2.2.2.2.2.2.1]; decide,
        by rw [hB.2.2.2.2.2.2.2.2.2.1]; decide⟩))
private theorem rvc_nonJump_op_and_ctrl [Kraken.Labels] (w : BitVec 32) (op : Operation)
    (d : Decode.Rv32DecodedRec) (p2 p4 : Std.Rco Int64) (s : MachineData 32)
    (next : MachineData 32 → Effects 32) (jmp : Int64 → MachineData 32 → Effects 32)
    (hLo : p2.lower = p4.lower) (hI64 : opAllInt64 op) (hctrl : Bao1xCtrlExpect w op d)
    (hRvc : isRvcAllowedOp op)
    (hNeJ : (∀ r c, op ≠ .JAL r c) ∧ (∀ r s c, op ≠ .JALR r s c)) :
    Operation.interp .rv32imacM op p2 s next jmp = Operation.interp .rv32im op p4 s next jmp ∧
    (d.ctrl.envCtrl ≠ .none ∨ (d.ctrl.branchCtrl ≠ .jal ∧ d.ctrl.branchCtrl ≠ .jalr)) := by
  match op, hI64, hctrl, hRvc with
  | .JAL r c, _, _, _ => exact False.elim (hNeJ.1 r c rfl)
  | .JALR r s c, _, _, _ => exact False.elim (hNeJ.2 r s c rfl)
  | .LR_W .., _, _, h | .SC_W .., _, _, h | .AMO_W .., _, _, h | .CSRRW .., _, _, h
  | .CSRRS .., _, _, h | .CSRRC .., _, _, h | .CSRRWI .., _, _, h | .CSRRSI .., _, _, h
  | .CSRRCI .., _, _, h | .MRET, _, _, h | .WFI, _, _, h | .CFLUSH_D_L1, _, _, h =>
    exact False.elim h
  | .LD .., _, hc, _ | .LWU .., _, hc, _ | .SD .., _, hc, _ | .ADDIW .., _, hc, _
  | .SLLIW .., _, hc, _ | .SRLIW .., _, hc, _ | .SRAIW .., _, hc, _ | .ADDW .., _, hc, _
  | .SUBW .., _, hc, _ | .SLLW .., _, hc, _ | .SRLW .., _, hc, _ | .SRAW .., _, hc, _
  | .MULW .., _, hc, _ | .DIVW .., _, hc, _ | .DIVUW .., _, hc, _ | .REMW .., _, hc, _
  | .REMUW .., _, hc, _ | .ANDN .., _, hc, _ | .ORN .., _, hc, _ | .XNOR .., _, hc, _
  | .CLZ .., _, hc, _ | .CTZ .., _, hc, _ | .CPOP .., _, hc, _ | .MAX .., _, hc, _
  | .MAXU .., _, hc, _ | .MIN .., _, hc, _ | .MINU .., _, hc, _ | .SEXT_B .., _, hc, _
  | .SEXT_H .., _, hc, _ | .ZEXT_H .., _, hc, _ | .ROL .., _, hc, _ | .ROR .., _, hc, _
  | .RORI .., _, hc, _ | .ORC_B .., _, hc, _ | .REV8 .., _, hc, _ | .SH1ADD .., _, hc, _
  | .SH2ADD .., _, hc, _ | .SH3ADD .., _, hc, _ | .BCLR .., _, hc, _ | .BEXT .., _, hc, _
  | .BINV .., _, hc, _ | .BSET .., _, hc, _ | .BCLRI .., _, hc, _ | .BEXTI .., _, hc, _
  | .BINVI .., _, hc, _ | .BSETI .., _, hc, _ | .BREV8 .., _, hc, _ | .ZIP .., _, hc, _
  | .UNZIP .., _, hc, _ | .PACK .., _, hc, _ | .PACKH .., _, hc, _ | .CLMUL .., _, hc, _
  | .CLMULH .., _, hc, _ | .CZERO_EQZ .., _, hc, _ | .CZERO_NEZ .., _, hc, _ =>
    exact False.elim hc.2
  | .AUIPC _ c, hI, hc, _ =>
    cases c with
    | int64 _ =>
      refine ⟨by dsimp only [Operation.interp, ConstExpr.interp!]; rw [hLo], ?_⟩; nj_br hc
    | _ => exact False.elim hI
  | .BEQ _ _ c, hI, hc, _ | .BNE _ _ c, hI, hc, _ | .BLT _ _ c, hI, hc, _
  | .BGE _ _ c, hI, hc, _ | .BLTU _ _ c, hI, hc, _ | .BGEU _ _ c, hI, hc, _ =>
    cases c with
    | int64 _ =>
      refine ⟨by dsimp only [Operation.interp, ConstExpr.evalBranchTarget]; rw [hLo], ?_⟩; nj_br hc
    | _ => exact False.elim hI
  | .LUI _ c, hI, hc, _ | .ADDI _ _ c, hI, hc, _ | .SLTI _ _ c, hI, hc, _
  | .SLTIU _ _ c, hI, hc, _ | .XORI _ _ c, hI, hc, _ | .ORI _ _ c, hI, hc, _
  | .ANDI _ _ c, hI, hc, _ =>
    cases c with
    | int64 _ => refine ⟨rfl, ?_⟩; nj_br hc
    | _ => exact False.elim hI
  | .LB _ ⟨_, off⟩, hI, hc, _ | .LH _ ⟨_, off⟩, hI, hc, _ | .LW _ ⟨_, off⟩, hI, hc, _
  | .LBU _ ⟨_, off⟩, hI, hc, _ | .LHU _ ⟨_, off⟩, hI, hc, _ | .SB _ ⟨_, off⟩, hI, hc, _
  | .SH _ ⟨_, off⟩, hI, hc, _ | .SW _ ⟨_, off⟩, hI, hc, _ =>
    cases off with
    | int64 _ => refine ⟨rfl, ?_⟩; nj_br hc
    | _ => exact False.elim hI
  | .SLLI .., _, hc, _ | .SRLI .., _, hc, _ | .SRAI .., _, hc, _ | .ADD .., _, hc, _
  | .SUB .., _, hc, _ | .SLL .., _, hc, _ | .SLT .., _, hc, _ | .SLTU .., _, hc, _
  | .XOR .., _, hc, _ | .SRL .., _, hc, _ | .SRA .., _, hc, _ | .OR .., _, hc, _
  | .AND .., _, hc, _ | .MUL .., _, hc, _ | .MULH .., _, hc, _ | .MULHSU .., _, hc, _
  | .MULHU .., _, hc, _ | .DIV .., _, hc, _ | .DIVU .., _, hc, _ | .REM .., _, hc, _
  | .REMU .., _, hc, _ => refine ⟨rfl, ?_⟩; nj_br hc
  | .FENCE .., _, hc, _ | .FENCE_I, _, hc, _ =>
    rcases hc with ⟨_, _, _, _, hBr, _⟩
    exact ⟨rfl, Or.inr ⟨by rw [hBr]; decide, by rw [hBr]; decide⟩⟩
  | .ECALL, _, hc, _ | .EBREAK, _, hc, _ =>
    rcases hc with ⟨_, _, _, _, _, _, _, _, _, hEnv⟩
    exact ⟨rfl, Or.inl (by rw [hEnv]; decide)⟩

/-- **RVC Datapath Agreement:** for all RV32IM + `FENCE`/`FENCE_I` + `ECALL`/`EBREAK` words (all
27 RV32C expansions), `bao1xDatapathStepRvc 1#1` matches `Operation.interp .rv32imacM` (`+2`). -/
private theorem bao1x_rvc_datapath_eq_kraken [Kraken.Labels]
    (w : BitVec 32) (ins : Kraken.RISCV.Instr) (pc : BitVec 32) (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hdec : Kraken.RISCV.decode32 .RV32 w = some ins) (hRvcOps : isRvcAllowedOp ins.op)
    (hPcAl2 : pcAligned2 pc) (hMem : bao1xMemWordMapped w pc s) :
    let p2 : Std.Rco Int64 :=
      ⟨Int64.ofBitVec (pc.zeroExtend 64), Int64.ofBitVec ((pc + 2#32).zeroExtend 64)⟩
    bao1xDatapathStepRvc 1#1 w pc s next jmp32 =
      Kraken.RISCV.Operation.interp .rv32imacM ins.op p2 s next
        (fun t s' => jmp32 (t.toBitVec.setWidth 32) s') := by
  have hctrl := bao1x_decode_ctrl_of_kraken w ins hdec
  have hAllSpec := decode32_op_spec w ins hdec
  have hI64 := hAllSpec.1; have hOpSpec := hAllSpec.2.1; have hImms := imm_extract_eq_kraken w
  have hPcEven := getLsbD0_of_extract01 pc hPcAl2; have hPcRec := bv32_even_reconstruct pc hPcEven
  rcases ins with ⟨op⟩; dsimp only at hctrl hI64 hOpSpec hRvcOps ⊢
  by_cases hJ : ∃ rd imm, op = .JAL rd imm
  · rcases hJ with ⟨rd, imm, rfl⟩; rcases hOpSpec with ⟨_, rfl, rfl⟩; unfold bao1xDatapathStepRvc
    generalize Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w) = dec at hctrl ⊢
    rcases dec with ⟨_, _, _, c⟩
    rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩,
      _, _, hRfWe, hS1, hS2, hFz, hSub, hAlu, hBr, _, _, _, hMemEn, hEnv⟩
    dsimp only at *; rw [hIsCsr, hMemMgmt, hMemEn, hEnv, hS1, hS2, hFz, hSub, hAlu, hBr, hRfWe,
      reg_ofBitVec5_bne_x0]
    dsimp only [Operation.interp, ConstExpr.interp!, ConstExpr.evalBranchTarget, MachineData.setReg,
      Config.rv32imacM, Config.bits, Xlen.bits]
    have hTgt : (((pc + (rvImmJ w).toBitVec.setWidth 32).extractLsb' 1 31 ++ 0#1).cast
        (by decide : 31 + 1 = 32)) =
        (Int64.ofBitVec (pc.zeroExtend 64) + rvImmJ w).toBitVec.setWidth 32 := by
      have hImmEv : ((rvImmJ w).toBitVec.setWidth 32).getLsbD 0 = false := by
        unfold rvImmJ
        simp only [Int64.toBitVec_ofBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
          BitVec.getLsbD_append, show (0 : Nat) < 32 by decide, show (0 : Nat) < 64 by decide,
          show (0 : Nat) < 21 by decide, show (0 : Nat) < 1 by decide, decide_true, Bool.true_and,
          ↓reduceIte]; rfl
      have hAddEv : (pc + (rvImmJ w).toBitVec.setWidth 32).getLsbD 0 = false := by
        have h0 := (extract01_eq_zero_iff_even pc).mp hPcAl2
        rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_zero, decide_eq_false_iff_not] at hImmEv ⊢; rw [BitVec.toNat_add]; omega
      rw [bv32_even_reconstruct _ hAddEv]; apply BitVec.eq_of_toNat_eq
      rw [Int64.toBitVec_add, BitVec.toNat_setWidth, BitVec.toNat_add, Int64.toBitVec_ofBitVec,
        BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth]
      have := pc.isLt; have := (rvImmJ w).toBitVec.isLt; omega
    obtain ⟨hAluE, hDoJ, hTgtJ, _, _⟩ := rvc_jump_eval _ _ pc (w.extractLsb' 7 25) c.aluBwCtrl
      c.srcLessUns
    simp only [pc64_setWidth32]; rw [hDoJ, hTgtJ, hAluE, BitVec.add_comm 2#32 pc, hPcRec,
      hImms.2.2.2.2, hTgt]; simp only [beq_self_eq_true, ↓reduceIte, rvRd]
    congr 1; exact setMachineData_if_rfWe' s (w.extractLsb' 7 5) (pc + 2#32)
  · by_cases hJR : ∃ rd rs1 imm, op = .JALR rd rs1 imm
    · rcases hJR with ⟨rd, rs1, imm, rfl⟩; rcases hOpSpec with ⟨_, _, rfl, rfl, rfl⟩
      unfold bao1xDatapathStepRvc
      generalize Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w) = dec at hctrl ⊢
      rcases dec with ⟨_, _, _, c⟩
      rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩,
        _, _, hRfWe, hS1, hS2, hFz, hSub, hAlu, hBr, _, _, _, hMemEn, hEnv⟩
      dsimp only at *; rw [hIsCsr, hMemMgmt, hMemEn, hEnv, hS1, hS2, hFz, hSub, hAlu, hBr, hRfWe,
        reg_ofBitVec5_bne_x0]
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg,
        Config.rv32imacM, Config.bits, Xlen.bits]
      simp only [pc64_setWidth32]
      obtain ⟨hAluE, _, _, hDoR, hTgtR⟩ := rvc_jump_eval _ _ pc (w.extractLsb' 7 25) c.aluBwCtrl
        c.srcLessUns
      rw [hDoR, hTgtR, hAluE, BitVec.add_comm 2#32 pc, hImms.1, bv32_hi31_append0_eq_and_not1]
      simp only [beq_self_eq_true, ↓reduceIte, rvRd, rvRs1]
      congr 1; exact setMachineData_if_rfWe' s (w.extractLsb' 7 5) (pc + 2#32)
    · let p4 : Std.Rco Int64 :=
        ⟨Int64.ofBitVec (pc.zeroExtend 64), Int64.ofBitVec ((pc + 4#32).zeroExtend 64)⟩
      have hM3 := bao1x_datapath_eq_kraken_rv32im w ⟨op⟩ p4 pc s next jmp32 hdec
        (pc64_setWidth32 pc) (pc64_setWidth32 (pc + 4#32)) hPcEven hMem
      obtain ⟨hOpEq, hNJc⟩ := rvc_nonJump_op_and_ctrl w op _
        ⟨Int64.ofBitVec (pc.zeroExtend 64), Int64.ofBitVec ((pc + 2#32).zeroExtend 64)⟩ p4 s next
        (fun t s' => jmp32 (t.toBitVec.setWidth 32) s') rfl hI64 hctrl hRvcOps
        ⟨fun r c h => hJ ⟨r, c, h⟩, fun r s c h => hJR ⟨r, s, c, h⟩⟩
      rw [hOpEq, ← hM3]; unfold bao1xDatapathStepRvc
      generalize Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w) = dec at hNJc ⊢
      rcases hNJc with hEnv | ⟨hNeJal, hNeJalr⟩
      · dsimp only; cases hB : dec.ctrl.branchCtrl
        all_goals first | rfl | (cases hE : dec.ctrl.envCtrl <;>
          first | exact absurd hE hEnv | rfl)
      · dsimp only; cases hB : dec.ctrl.branchCtrl <;>
          first | exact absurd hB hNeJal | exact absurd hB hNeJalr | rfl

private theorem rv32_jalr_eval (rs1 rs2 pc : BitVec 32) (instHi : BitVec 25)
    (bw : AluBitwiseCtrl) (lu : BitVec 1) :
    let src := evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2, pc, instHi, Src1Ctrl.pcInc.toQ, Src2Ctrl.pc.toQ, 0#1, lu, 0#1, ())
    let boR := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (BranchCtrl.jalr.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, instHi, src, ()))
    evalQFns AluBranchShift.intAluFn (AluCtrl.addSub.toQ, bw.toQ, src, ()) = 4#32 + pc ∧
    boR.branchDo = 1#1 ∧ boR.targetPcHi = (rs1 + (AluBranchShift.immI
      (var := QType.interp) (fn := QType.interpFn) (.var instHi)).interp).extractLsb' 1 31 := by
  dsimp only
  have hSrc : (evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, pc, instHi,
      Src1Ctrl.pcInc.toQ, Src2Ctrl.pc.toQ, 0#1, lu, 0#1, ())).2.2.1 = 4#32 + pc := by
    dsimp only [evalQFns, AluBranchShift.srcPluginFn, AluBranchShift.srcPluginCore,
      Src1Ctrl.toQ, Src2Ctrl.toQ]; dsimp_qcore; rfl
  generalize evalQFns AluBranchShift.srcPluginFn _ = src at hSrc ⊢
  refine ⟨by dsimp only [evalQFns, AluBranchShift.intAluFn, AluBranchShift.intAluCore,
      AluCtrl.toQ]; dsimp_qcore; exact hSrc, ?_, ?_⟩
  all_goals dsimp only [evalQFns, AluBranchShift.branchUnitFn, AluBranchShift.branchUnitCore,
    AluBranchShift.BranchOut.ofQ, AluBranchShift.BranchOut.qtype, BranchCtrl.toQ]; dsimp_qcore
  all_goals first | rfl | simp

/-- **32-Bit `JALR` Datapath Agreement (`bao1x_rv32_jalr_datapath_eq_kraken`, `<= std3`):**
For ALL 32-bit RV32I `JALR rd rs1 imm` instructions (`isRvc = 0#1`) and ALL target addresses —
explicitly including `tgt32 % 4 == 2` (`tgt32.getLsbD 1 = true`, zero `.gp_unaligned` trap,
matching both Bao1x RTL `branchUnitFn` and Kraken `.rv32imacM` with `hasC = true` across all `49`
Boot0 EarlyInit 32-bit `JALR`s to `2 mod 4` targets) — live `bao1xDatapathStepRvc 0#1` agrees
identically with `Kraken.RISCV.Operation.interp .rv32imacM (.JALR rd rs1 imm)`! -/
public theorem bao1x_rv32_jalr_datapath_eq_kraken [Kraken.Labels]
    (w : BitVec 32) (rd rs1 : Reg) (imm : ConstExpr) (pc : BitVec 32)
    (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hdec : Kraken.RISCV.decode32 .RV32 w = some ⟨.JALR rd rs1 imm⟩) :
    let p4 : Std.Rco Int64 :=
      ⟨Int64.ofBitVec (pc.zeroExtend 64), Int64.ofBitVec ((pc + 4#32).zeroExtend 64)⟩
    bao1xDatapathStepRvc 0#1 w pc s next jmp32 =
      Kraken.RISCV.Operation.interp .rv32imacM (.JALR rd rs1 imm) p4 s next
        (fun t s' => jmp32 (t.toBitVec.setWidth 32) s') := by
  have hctrl := bao1x_decode_ctrl_of_kraken w ⟨.JALR rd rs1 imm⟩ hdec
  have hOpSpec := (decode32_op_spec w ⟨.JALR rd rs1 imm⟩ hdec).2.1
  have hImms := imm_extract_eq_kraken w
  rcases hOpSpec with ⟨_, _, rfl, rfl, rfl⟩
  unfold bao1xDatapathStepRvc
  generalize Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w) = dec at hctrl ⊢
  rcases dec with ⟨_, _, _, c⟩
  rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩,
    _, _, hRfWe, hS1, hS2, hFz, hSub, hAlu, hBr, _, _, _, hMemEn, hEnv⟩
  dsimp only at *; rw [hIsCsr, hMemMgmt, hMemEn, hEnv, hS1, hS2, hFz, hSub, hAlu, hBr, hRfWe,
    reg_ofBitVec5_bne_x0]
  dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg,
    Config.rv32imacM, Config.bits, Xlen.bits]
  simp only [pc64_setWidth32]
  obtain ⟨hAluE, hDoR, hTgtR⟩ := rv32_jalr_eval _ _ pc (w.extractLsb' 7 25) c.aluBwCtrl
    c.srcLessUns
  rw [hDoR, hTgtR, hAluE, BitVec.add_comm 4#32 pc, hImms.1, bv32_hi31_append0_eq_and_not1]
  simp only [beq_self_eq_true, ↓reduceIte, rvRd, rvRs1]
  congr 1; exact setMachineData_if_rfWe' s (w.extractLsb' 7 5) (pc + 4#32)
private theorem expandRvc_only_rv32i_or_ebreak (c : BitVec 16) (exp32 : BitVec 32)
    (ins : Kraken.RISCV.Instr) (hExp : Kraken.RISCV.expandRvc .RV32 c = some exp32)
    (hDec : Kraken.RISCV.decode32 .RV32 exp32 = some ins) : isRvcAllowedOp ins.op := by
  let P (w : BitVec 32) : Prop :=
    rvOpcode w ≠ opAmo ∧ rvOpcode w ≠ opMiscMem ∧ (rvOpcode w = opSystem → w = 0x00100073#32)
  let okOp (op : BitVec 7) : Prop := op ≠ opAmo ∧ op ≠ opMiscMem ∧ op ≠ opSystem
  have hLo7 : ∀ {m n : Nat} (a : BitVec m) (b : BitVec n), 7 ≤ n →
      (a ++ b).extractLsb' 0 7 = b.extractLsb' 0 7 := fun {m n} a b hn =>
    BitVec.eq_of_getLsbD_eq fun i hi => by
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, Nat.zero_add,
        show i < n by omega, decide_true, Bool.true_and, ↓reduceIte]
  have hSelf7 : ∀ (op : BitVec 7), op.extractLsb' 0 7 = op := fun _ =>
    BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi]
  have hOfOp : ∀ {w : BitVec 32} (op : BitVec 7), rvOpcode w = op → okOp op → P w :=
    fun _ heq ⟨h1, h2, h3⟩ => ⟨heq ▸ h1, heq ▸ h2, fun hs => absurd (heq.symm.trans hs) h3⟩
  have hI : ∀ a b c d op, okOp op → P (encI a b c d op) := fun _ _ _ _ op =>
    hOfOp op (by unfold rvOpcode encI; rw [hLo7, hLo7, hLo7, hLo7, hSelf7] <;> decide)
  have hS : ∀ a b c d op, okOp op → P (encS a b c d op) := fun _ _ _ _ op =>
    hOfOp op (by unfold rvOpcode encS; rw [hLo7, hLo7, hLo7, hLo7, hLo7, hSelf7] <;> decide)
  have hU : ∀ a b op, okOp op → P (encU a b op) := fun _ _ op =>
    hOfOp op (by unfold rvOpcode encU; rw [hLo7, hLo7, hSelf7] <;> decide)
  have hJ : ∀ a b, P (encJ a b) := fun _ _ => hOfOp opJal
    (by unfold rvOpcode encJ; rw [hLo7, hLo7, hLo7, hLo7, hLo7, hSelf7] <;> decide) (by decide)
  have hB : ∀ a b c d, P (encB a b c d) := fun _ _ _ _ => hOfOp opBranch
    (by unfold rvOpcode encB; rw [hLo7, hLo7, hLo7, hLo7, hLo7, hLo7, hLo7, hSelf7] <;> decide)
    (by decide)
  have hR : ∀ a b c d e op, okOp op → P (encR a b c d e op) := fun _ _ _ _ _ op =>
    hOfOp op (by unfold rvOpcode encR; rw [hLo7, hLo7, hLo7, hLo7, hLo7, hSelf7] <;> decide)
  have hP : P exp32 := by
    unfold Kraken.RISCV.expandRvc at hExp
    cases hl : Kraken.RISCV.rvcLegal c with
    | false => rw [hl] at hExp; cases hExp
    | true =>
      rw [hl] at hExp; dsimp only at hExp; injection hExp with hW; subst hW
      let f := @bv_ite_P _ P; let gI := fun {a b c d op} (h : okOp op) => hI a b c d op h
      let gS := fun {a b c d op} (h : okOp op) => hS a b c d op h
      let gR := fun {a b c d e op} (h : okOp op) => hR a b c d e op h
      refine f (f (gI (by decide)) (f (gI (by decide)) (gS (by decide))))
        (f (f (gI (by decide)) (f (hJ _ _) (f (gI (by decide)) (f (f (gI (by decide))
            (hU _ _ _ (by decide))) (f (f (gI (by decide)) (f (gI (by decide)) (f (gI (by decide))
            (gR (by decide))))) (f (hJ _ _) (hB _ _ _ _)))))))
           (f (f (gI (by decide)) (f (gI (by decide)) (f (f (f (f (gI (by decide))
            ⟨by decide, by decide, fun _ => rfl⟩) (gI (by decide))) (gR (by decide)))
            (gS (by decide))))) ⟨by decide, by decide, fun h => by cases h⟩))
  exact (decode32_op_spec exp32 ins hDec).2.2 hP.1 hP.2.1 hP.2.2
/-- **Headline 1 (Unit-Level 16-Bit RVC Fetch/Decompress Refinement):** under `PipeRvcInv`, on any
legal RV32C halfword at `pc`, standalone `rvcStitchEval`, `decompStepEval`, and
`bao1xDatapathStepRvc 1#1` (`pred = 0#1`) advance `decodePc` by `+2` and match `stepB .rv32imacM`
(whole-core `Core.stepCpuAclk` lifting is performed in `CoreMModeRefines`). -/
public theorem bao1x_rvc_fetch_refines_kraken (img : ByteArray) (baseAddr pc : BitVec 32)
    (codeMem : PhysMem) (s : CoreBridge.CoreWithRams) (resetVec injectInst exp32 : BitVec 32)
    (ins : Kraken.RISCV.Instr) (ks : Kraken.RISCV.MachineState 32)
    (hImg : PhysMemHasBytes codeMem baseAddr img) (hM2 : InM2Aperture baseAddr img.size)
    (hPipe : PipeRvcInv codeMem s)
    (hPcDef : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = pc)
    (hPcEq : ks.pc = Int64.ofBitVec (pc.zeroExtend 64)) (hLo : baseAddr.toNat ≤ pc.toNat)
    (h2 : pc.toNat - baseAddr.toNat + 2 ≤ img.size)
    (hExp : Kraken.RISCV.expandRvc .RV32 (readU16LE img (pc.toNat - baseAddr.toNat)) = some exp32)
    (hDec32 : Kraken.RISCV.decode32 .RV32 exp32 = some ins)
    (hMem : bao1xMemWordMapped exp32 pc ks.data) :
    let ft := Fetch.FetchStateRec.ofQ (cpuFetch s.1)
    let dec := Fetch.DecompStateRec.ofQ (cpuDecomp s.1)
    let rspInst := codeMem.readWord32 (wordAlign32 ft.s2Pc)
    let sw := rvcStitchEval dec (ft.s2Pc.extractLsb' 1 1) rspInst injectInst
    let dec' := decompStepEval dec resetVec rspInst sw
    let nextPc64 : Int64 := Int64.ofBitVec ((pc + 2#32).zeroExtend 64)
    Kraken.RISCV.fetchDecode .rv32imacM img baseAddr ks.pc = some (2, ins) ∧
    sw.decodeIsRvc = 1#1 ∧ sw.decodeInst = exp32 ∧ DecodeSpecs.rv32LegalEval exp32 = 1#1 ∧
    dec'.decodePc = pc + 2#32 ∧ pcAligned2 dec'.decodePc ∧
    Kraken.RISCV.stepB .rv32imacM img baseAddr ks .done =
      Kraken.RISCV.require_exec_access ⟨Int64.ofBitVec (pc.zeroExtend 64), nextPc64⟩
        (fun _ => bao1xDatapathStepRvc 1#1 exp32 pc ks.data (fun d' => .done ⟨d', nextPc64⟩)
          (fun tgt32 d' => if tgt32.toNat % 2 = 0 then
            .done ⟨d', Int64.ofBitVec (tgt32.zeroExtend 64)⟩ else .gp_unaligned tgt32 2)) := by
  obtain ⟨_, _, hRvc, _, hInst, hLeg, hPc', hAl', _⟩ :=
    bao1x_rvc_stitch_and_pc_step img baseAddr codeMem (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Pc
      (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)) resetVec injectInst exp32 hImg hM2
      hPipe.decompBufInv (hPcDef.symm ▸ hLo) (hPcDef.symm ▸ h2) (hPcDef.symm ▸ hExp)
  rw [hPcDef] at hPc'; have hPcNat : ks.pc.toUInt64.toNat = pc.toNat := by rw [hPcEq, pc64_toNat]
  have hAl2 : pcAligned2 pc := hPcDef ▸ hPipe.decompBufInv.decodePcAligned2
  have hIn : pcInImage baseAddr img.size ks.pc := by
    unfold pcInImage; rw [hPcNat]; have := hM2.no_wrap; exact ⟨by omega, hLo, by omega⟩
  have hAl : ks.pc.toUInt64.toNat % Config.rv32imacM.ialign = 0 :=
    hPcNat.symm ▸ (extract01_eq_zero_iff_even pc).mp hAl2
  have h2' : ks.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size := hPcNat.symm ▸ h2
  have hDec16 : decode16 .RV32 (readU16LE img (ks.pc.toUInt64.toNat - baseAddr.toNat)) = some ins :=
    by rw [hPcNat]; unfold decode16; rw [hExp]; exact hDec32
  refine ⟨fetchDecode_of_fetch16 (cfg := .rv32imacM) rfl hIn hAl h2' hDec16,
    hRvc, hInst, hLeg, hPc', hAl', ?_⟩
  have hLoNe3 := extractLsb'_0_2_ne_three_of_decode16_some hDec16; unfold Kraken.RISCV.stepB
  simp only [hIn, hAl, h2', hLoNe3, Bool.false_eq_true, ↓reduceIte, Config.rv32imacM, hDec16]
  unfold execDecoded Instr.interp; dsimp only [Config.bits, Config.ialign, Xlen.bits]
  rw [hPcEq, pc64_setWidth32]; letI : Kraken.Labels := ⟨fun _ => none⟩; congr 1; funext _
  exact (bao1x_rvc_datapath_eq_kraken exp32 ins pc ks.data
    (fun d' => .done ⟨d', Int64.ofBitVec ((pc + 2#32).zeroExtend 64)⟩)
    (fun tgt32 d' => if tgt32.toNat % 2 = 0 then
      .done ⟨d', Int64.ofBitVec (tgt32.zeroExtend 64)⟩ else .gp_unaligned tgt32 2)
    hDec32 (expandRvc_only_rv32i_or_ebreak _ exp32 ins hExp hDec32) hAl2 hMem).symm

/-! ## 2. `CFLUSH_D_L1` + `FENCE_I` Cache-Flush Stuttering Bridge (`CacheFlushPhase`) -/
set_option genSizeOf false in set_option genSizeOfSpec false in
/-- 2-state cache tag-invalidation phase parameterizing `ICacheCodeCoherent ∧ DCacheMemCoherent`. -/
public inductive CacheFlushPhase where | normal | flushing (cnt : BitVec 8)
  deriving DecidableEq, Repr
@[expose] public def icacheFlushPhase (st : ICache.ICacheState.interp) : CacheFlushPhase :=
  let fc := icLdrFlushCounter (icLoader st)
  if fc.extractLsb' 7 1 = 1#1 then .normal else .flushing fc
@[expose] public def dcacheFlushPhase (st : DataCache.DataCacheState.interp) : CacheFlushPhase :=
  let fc := dcCtrlFlusherCounter (dcCtrl st)
  if fc.extractLsb' 7 1 = 1#1 then .normal else .flushing fc
public abbrev TagsClearedBelow (tagRams : Fin 4 → SramModel.SyncRamState 7 22) (n : Nat) : Prop :=
  ∀ (w : Fin 4) (set : BitVec 7), set.toNat < n → tagWordValid ((tagRams w).mem set) = 0#1
private abbrev ICacheTagsCoh (img : ByteArray) (baseAddr : BitVec 32)
    (tagRams : Fin 4 → SramModel.SyncRamState 7 22)
    (bankRams : Fin 4 → SramModel.SyncRamState 9 64) : Prop :=
  ∀ (w : Fin 4) (set : BitVec 7) (beat : BitVec 2),
    let tagW := (tagRams w).mem set
    let addr64 : BitVec 32 :=
      BitVec.cast (by decide : 20 + 7 + 2 + 3 = 32) (((tagWordAddr tagW ++ set) ++ beat) ++ 0#3)
    tagWordValid tagW = 1#1 → ∀ (j : Fin 8) (i : Nat) (hi : i < img.size),
      addr64 + BitVec.ofNat 32 j.val = baseAddr + BitVec.ofNat 32 i → tagWordError tagW = 0#1 ∧
        ((bankRams w).mem (set ++ beat)).extractLsb' (8 * j.val) 8 = img[i].toBitVec
private abbrev DCacheTagsCoh (mem : PhysMem) (tagRams : Fin 4 → SramModel.SyncRamState 7 22)
    (dataRams : Fin 4 → SramModel.SyncRamState 10 32) : Prop :=
  ∀ (w : Fin 4) (set : BitVec 7) (wordOff : BitVec 3),
    let tagW := (tagRams w).mem set
    let addr32 : BitVec 32 := BitVec.cast (by decide : 20 + 7 + 3 + 2 = 32)
      (((tagWordAddr tagW ++ set) ++ wordOff) ++ 0#2)
    tagWordValid tagW = 1#1 → InM2Addr addr32 →
    tagWordError tagW = 0#1 ∧ (dataRams w).mem (set ++ wordOff) = mem.readWord32 addr32
/-- Parameterized ICache & DCache coherence invariants across `.normal` and `.flushing cnt`. -/
@[expose] public def ICacheFlushCohInv (img : ByteArray) (baseAddr : BitVec 32)
    (phase : CacheFlushPhase) (s : CoreBridge.CoreWithRams) : Prop :=
  icacheFlushPhase (cpuICache s.1) = phase ∧ ICacheCodeCoherent img baseAddr s ∧
  (∀ cnt, phase = .flushing cnt →
    cnt.extractLsb' 7 1 = 0#1 ∧ TagsClearedBelow s.2.icacheTags cnt.toNat)
@[expose] public def DCacheFlushCohInv (mem : PhysMem) (phase : CacheFlushPhase)
    (s : CoreBridge.CoreWithRams) : Prop :=
  dcacheFlushPhase (cpuDCache s.1) = phase ∧ DCacheMemCoherent s mem true ∧
  (∀ cnt, phase = .flushing cnt →
    cnt.extractLsb' 7 1 = 0#1 ∧ TagsClearedBelow s.2.dcacheTags cnt.toNat)
private theorem bv8_cnt_lt128_of_bit7_zero {cnt : BitVec 8} (h0 : cnt.extractLsb' 7 1 = 0#1) :
    cnt.toNat < 128 := by
  have h := congrArg BitVec.toNat h0; have := cnt.isLt
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at h; omega
private theorem syncRam_unmasked_mem_upd {aW dW mW : Nat}
    {cmd : (Ram1w1rsCmd aW dW mW).interp} {r r' : SramModel.SyncRamState aW dW}
    (h : SramModel.SyncRamStep SramModel.expandUnmasked cmd r r') (a : BitVec aW) :
    r'.mem a = if ramWrEn (ramCmdWr cmd) = 1#1 ∧ a = ramWrAddr (ramCmdWr cmd)
      then ramWrData (ramCmdWr cmd) else r.mem a := by
  have hAll : (~~~(0#dW)) = BitVec.allOnes dW := BitVec.eq_of_getLsbD_eq (fun _ hi => by simp [hi])
  simpa [SramModel.expandUnmasked, hAll] using h.1 a
private theorem syncRam_masked_noWr {aW dW mW : Nat} {exp : BitVec mW → BitVec dW}
    {cmd : (Ram1w1rsCmd aW dW mW).interp} {r r' : SramModel.SyncRamState aW dW}
    (h : SramModel.SyncRamStep exp cmd r r') (hNo : ramWrEn (ramCmdWr cmd) = 0#1) (a : BitVec aW) :
    r'.mem a = r.mem a := by have hm := h.1 a; simp [hNo] at hm; exact hm
private theorem tagWordValid_mkZero (addr : BitVec 20) (err : BitVec 1) :
    tagWordValid (BitVec.cast (by decide : 20 + 2 = 22)
      (addr ++ BitVec.cast (by decide : 1 + 1 = 2) (err ++ 0#1))) = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; obtain rfl : i = 0 := by omega
  simp only [tagWordValid, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
    Nat.zero_add, show (0 : Nat) < 2 by decide, show (0 : Nat) < 1 by decide, decide_true,
    Bool.true_and, ↓reduceIte]
private theorem tagClear_preserves_prefix {tagRams tagRams' : Fin 4 → SramModel.SyncRamState 7 22}
    {cmds : QVec (Ram1w1rsCmd 7 22 0).interp 4} {cnt : BitVec 8} (hFl : cnt.extractLsb' 7 1 = 0#1)
    (hSteps : ∀ w : Fin 4, SramModel.SyncRamStep SramModel.expandUnmasked
      (qvec4Get cmds w) (tagRams w) (tagRams' w))
    (hCmds : ∀ w : Fin 4, ramWrEn (ramCmdWr (qvec4Get cmds w)) = 1#1 ∧
      ramWrAddr (ramCmdWr (qvec4Get cmds w)) = cnt.extractLsb' 0 7 ∧
      tagWordValid (ramWrData (ramCmdWr (qvec4Get cmds w))) = 0#1)
    (hPrefix : TagsClearedBelow tagRams cnt.toNat) :
    TagsClearedBelow tagRams' (cnt.toNat + 1) ∧ (∀ (w : Fin 4) (set : BitVec 7),
      tagWordValid ((tagRams' w).mem set) = 1#1 → (tagRams' w).mem set = (tagRams w).mem set) := by
  have hCntLt := bv8_cnt_lt128_of_bit7_zero hFl; constructor
  · intro w set hlt; obtain ⟨hEn, hAddr, hVal0⟩ := hCmds w
    rw [syncRam_unmasked_mem_upd (hSteps w) set, hEn, hAddr]
    by_cases hEq : set = cnt.extractLsb' 0 7; · simp [hEq, hVal0]
    · simp only [hEq, and_false, ↓reduceIte]
      have hNe : set.toNat ≠ cnt.toNat := fun hN => hEq (BitVec.eq_of_toNat_eq (by
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hN, Nat.mod_eq_of_lt hCntLt]))
      exact hPrefix w set (by omega)
  · intro w set hVal1; obtain ⟨hEn, hAddr, hVal0⟩ := hCmds w
    rw [syncRam_unmasked_mem_upd (hSteps w) set, hEn, hAddr] at hVal1 ⊢
    by_cases hEq : set = cnt.extractLsb' 0 7; · simp [hEq, hVal0] at hVal1
    · simp [hEq]
private theorem icacheNext_flushing_spec (dec : ICache.ICacheDecodeState.interp)
    (laddr : BitVec 27) (herr frdy cmdS fl fv fst dst mcr mre : BitVec 1) (cnt : BitVec 8)
    (wayA widx : BitVec 2) (hit : ICache.ICacheHitOut.interp) (mmu : ICache.ICacheMmuLatch.interp)
    (ppc : BitVec 32) (mrd : BitVec 64) (hFl : cnt.extractLsb' 7 1 = 0#1) :
    let res := evalQFns ICache.icacheNextFn
      (0#1, (dec, (0#1, laddr, herr, 0#1, cnt, frdy, cmdS, wayA, widx, ()), ()), hit, mmu,
       (fl, ppc, fv, fst, dst, 0#1, mcr, 0#1, mrd, mre, ()), ())
    icLdrFlushCounter (icLoader res.1) = cnt + 1#8 ∧ icLdrValid (icLoader res.1) = 0#1 ∧
    (∀ w : Fin 4, ramWrEn (ramCmdWr (qvec4Get res.2.1 w)) = 0#1) ∧
    (∀ w : Fin 4, ramWrEn (ramCmdWr (qvec4Get res.2.2 w)) = 1#1 ∧
      ramWrAddr (ramCmdWr (qvec4Get res.2.2 w)) = cnt.extractLsb' 0 7 ∧
      tagWordValid (ramWrData (ramCmdWr (qvec4Get res.2.2 w))) = 0#1) := by
  dsimp only [evalQFns, ICache.icacheNextFn, ICache.icacheNext, icLoader, icLdrFlushCounter,
    icLdrValid, ICache.ICacheState, ICache.ICacheStateRec.qtype, ICache.ICacheLoaderState,
    ICache.ICacheLoaderStateRec.qtype, CacheCommon.icacheCfg, CacheCommon.beatLast,
    CacheCommon.stepFlushCounter, CacheCommon.victimStep, CacheCommon.beatStep,
    CacheCommon.victimWayMask4, CacheCommon.tagWriteMux, CacheCommon.mkTagWord,
    CacheCommon.mkWayRamFanout4, CacheCommon.mkRamCmd]; dsimp_qcore
  simp only [hFl, show (0#1 != 0#1) = false by decide, show (0#1 == 0#1) = true by decide,
    show (1#1 != 0#1) = true by decide, bv1_ofBool_true, bv1_zero_and, bv1_and_zero,
    bv1_zero_or, bv1_or_one, bv1_one_and, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp_qcore; simp [hFl], trivial, fun ⟨wv, hw⟩ => ?_, fun ⟨wv, hw⟩ => ?_⟩
  · match wv, hw with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · match wv, hw with | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl, tagWordValid_mkZero _ _⟩
/-- **Single-Cycle Live `ICache` Flush Sweep Step:** during `.flushing cnt`, `icacheLookupFn` halts
prefetch and `icacheNextFn` clears all 4 tag ways at `cnt[6:0]` with zero bank writes. -/
private theorem icache_flush_step_preserves_coh (img : ByteArray) (baseAddr : BitVec 32)
    (ic : ICache.ICacheState.interp) (tagRams tagRams' : Fin 4 → SramModel.SyncRamState 7 22)
    (bankRams bankRams' : Fin 4 → SramModel.SyncRamState 9 64) (hit : ICache.ICacheHitOut.interp)
    (mmu : ICache.ICacheMmuLatch.interp) (ctrl : ICache.ICacheNextCtrlInRec)
    (lkIn : ICache.ICacheLookupIn.interp) (cnt : BitVec 8) (hLkSt : lkIn.1 = ic)
    (hCnt : icLdrFlushCounter (icLoader ic) = cnt) (hFl : cnt.extractLsb' 7 1 = 0#1)
    (hIdle : icLdrValid (icLoader ic) = 0#1) (hNoPend : icLdrFlushPending (icLoader ic) = 0#1)
    (hNoRsp : ctrl.memRspValid = 0#1) (hNoFill : ctrl.fillValid = 0#1)
    (hTagSteps : ∀ w : Fin 4, SramModel.SyncRamStep SramModel.expandUnmasked
      (qvec4Get (evalQFns ICache.icacheNextFn (0#1, ic, hit, mmu, ctrl.toQ, ())).2.2 w)
      (tagRams w) (tagRams' w))
    (hBankSteps : ∀ w : Fin 4, SramModel.SyncRamStep SramModel.expandUnmasked
      (qvec4Get (evalQFns ICache.icacheNextFn (0#1, ic, hit, mmu, ctrl.toQ, ())).2.1 w)
      (bankRams w) (bankRams' w))
    (hPrefix : TagsClearedBelow tagRams cnt.toNat)
    (hCoh : ICacheTagsCoh img baseAddr tagRams bankRams) :
    let res := evalQFns ICache.icacheNextFn (0#1, ic, hit, mmu, ctrl.toQ, ())
    (evalQFns ICache.icacheLookupFn lkIn).1 = 1#1 ∧
    icLdrFlushCounter (icLoader res.1) = cnt + 1#8 ∧ icLdrValid (icLoader res.1) = 0#1 ∧
    TagsClearedBelow tagRams' (cnt.toNat + 1) ∧ ICacheTagsCoh img baseAddr tagRams' bankRams' := by
  have hHalt := icache_flushing_halts_prefetch lkIn (by rw [hLkSt, hCnt]; exact hFl)
  rcases ic with ⟨dec, ⟨vld, laddr, herr, fpend, fcnt, frdy, cmdS, wayA, widx, ⟨⟩⟩, ⟨⟩⟩
  rcases ctrl with ⟨fl, ppc, fv, fst, dst, fvl, mcr, mrv, mrd, mre⟩
  dsimp only [icLoader, icLdrFlushCounter, icLdrValid, icLdrFlushPending,
    QPath.get, QType.structGetAt] at hCnt hIdle hNoPend hNoRsp hNoFill
  subst fcnt; subst vld; subst fpend; subst mrv; subst fvl
  obtain ⟨hCnt', hVld', hBNoWr, hTagCmd⟩ := icacheNext_flushing_spec dec laddr herr frdy cmdS
    fl fv fst dst mcr mre cnt wayA widx hit mmu ppc mrd hFl
  obtain ⟨hPref', hTagEq⟩ := tagClear_preserves_prefix hFl hTagSteps hTagCmd hPrefix
  refine ⟨hHalt, hCnt', hVld', hPref', fun w set beat hVal1 j i hi hA => ?_⟩
  have heq := hTagEq w set hVal1; rw [heq] at hVal1 hA ⊢
  rw [syncRam_masked_noWr (hBankSteps w) (hBNoWr w) (set ++ beat)]
  exact hCoh w set beat hVal1 j i hi hA
private theorem dcacheNext_flushing_spec (sA : DataCache.DCacheStageA.interp)
    (sBMmu : DataCache.DCacheMmuRsp.interp) (sB : DataCache.DCacheStageB.interp)
    (amoR wbCSd fMRspD : BitVec 32) (amoV lrsc mSent lErr lVldP wbCSt wbCF fV fMRdy fMRspV
    fMRspE : BitVec 1) (cnt : BitVec 8) (lCnt : BitVec 3) (lWays : BitVec 4) (fLid : BitVec 7)
    (wbC : DataCache.DCacheWbInternal.interp) (exI : DataCache.DCacheExecIn.interp)
    (memI : DataCache.DCacheMemIn.interp) (sramRd : DataCache.DCacheSramRdIn.interp)
    (hFl : cnt.extractLsb' 7 1 = 0#1) (hSBL0 : wbC.2.2.1 = 0#1) :
    let res := DataCache.dcacheNextMod.eval
      (0#1, (sA, sBMmu, sB, (amoR, amoV, 1#1, cnt, 0#1, lrsc, mSent, 0#1, lCnt, lWays, lErr,
        lVldP, ()), ()), wbC, exI, memI, (0#1, wbCSt, wbCF, wbCSd, ()),
       (fV, 0#1, fLid, fMRdy, fMRspV, fMRspD, fMRspE, ()), sramRd, ())
    dcCtrlFlusherCounter (dcCtrl res.1) = cnt + 1#8 ∧
    dcCtrlFlusherWaitDone (dcCtrl res.1) = 1#1 ∧ dcCtrlLoaderValid (dcCtrl res.1) = 0#1 ∧
    (∀ w : Fin 4, ramWrEn (ramCmdWr (qvec4Get res.2.1.1 w)) = 0#1) ∧
    (∀ w : Fin 4, ramWrEn (ramCmdWr (qvec4Get res.2.1.2.1 w)) = 1#1 ∧
      ramWrAddr (ramCmdWr (qvec4Get res.2.1.2.1 w)) = cnt.extractLsb' 0 7 ∧
      tagWordValid (ramWrData (ramCmdWr (qvec4Get res.2.1.2.1 w))) = 0#1) := by
  rcases wbC with ⟨aR, abF, sbL, aW, scF, mCV, cRd, ⟨⟩⟩; dsimp only at hSBL0; subst sbL
  dsimp only [QCombModule.eval, DataCache.dcacheNextMod, DataCache.dcacheNextFn,
    DataCache.dcacheNextBody, dcCtrl, dcCtrlFlusherCounter, dcCtrlFlusherWaitDone,
    dcCtrlLoaderValid, DataCache.DataCacheState, DataCache.DataCacheStateRec.qtype,
    DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype, DataCache.DCacheNextOut,
    DataCache.DCacheNextOutRec.qtype, DataCache.DCacheSramCmds, DataCache.DCacheSramCmdsRec.qtype,
    CacheCommon.dcacheCfg, CacheCommon.beatLast, CacheCommon.stepFlushCounter,
    CacheCommon.tagWriteMux, CacheCommon.mkTagWord, CacheCommon.mkWayRamFanout4,
    CacheCommon.mkRamCmd]; dsimp_qcore
  simp only [hFl, show (0#1 != 0#1) = false by decide, show (0#1 == 0#1) = true by decide,
    bv1_ofBool_true, bv1_zero_and, bv1_and_zero, bv1_zero_or, bv1_or_zero, bv1_one_and,
    bv1_and_one, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp_qcore; simp [hFl], trivial, trivial, fun ⟨wv, hw⟩ => ?_, fun ⟨wv, hw⟩ => ?_⟩
  · match wv, hw with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · match wv, hw with | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl, tagWordValid_mkZero _ _⟩
private abbrev dcacheFlushNextEval (dc : DataCache.DataCacheState.interp)
    (wbCombIn : DataCache.DCacheWbCombInRec) (exIn : DataCache.DCacheExecInRec)
    (memIn : DataCache.DCacheMemInRec) (wbCtrl : DataCache.DCacheWbCtrlInRec)
    (flMem : DataCache.DCacheFlushMemInRec) (sramRd : DataCache.DCacheSramRdInRec) :=
  DataCache.dcacheNextMod.eval (0#1, dc, (DataCache.dcacheWbCombMod.eval wbCombIn.toQ).2.2.1,
    exIn.toQ, memIn.toQ, wbCtrl.toQ, flMem.toQ, sramRd.toQ, ())
/-- **Single-Cycle Live `DataCache` Flush Sweep Step:** during `.flushing cnt`, `dcacheWbCombMod`
halts EX and `dcacheNextMod` clears all 4 tag ways at `cnt[6:0]` preserving `DCacheTagsCoh`. -/
private theorem dcache_flush_step_preserves_coh
    (mem : PhysMem) (dc : DataCache.DataCacheState.interp)
    (tagRams tagRams' : Fin 4 → SramModel.SyncRamState 7 22)
    (dataRams dataRams' : Fin 4 → SramModel.SyncRamState 10 32)
    (wbCombIn : DataCache.DCacheWbCombInRec) (exIn : DataCache.DCacheExecInRec)
    (memIn : DataCache.DCacheMemInRec) (wbCtrl : DataCache.DCacheWbCtrlInRec)
    (flMem : DataCache.DCacheFlushMemInRec) (sramRd : DataCache.DCacheSramRdInRec) (cnt : BitVec 8)
    (hWbSt : wbCombIn.state = DataCache.DataCacheStateRec.ofQ dc) (hWbV0 : wbCombIn.wbValid = 0#1)
    (hWbCtrlV0 : wbCtrl.isValid = 0#1) (hCnt : dcCtrlFlusherCounter (dcCtrl dc) = cnt)
    (hFl : cnt.extractLsb' 7 1 = 0#1) (hWait1 : dcCtrlFlusherWaitDone (dcCtrl dc) = 1#1)
    (hStart0 : dcCtrlFlusherStart (dcCtrl dc) = 0#1) (hLdr0 : dcCtrlLoaderValid (dcCtrl dc) = 0#1)
    (hFull : flMem.flushSingleLine = 0#1)
    (hTagSteps : ∀ w : Fin 4, SramModel.SyncRamStep SramModel.expandUnmasked
      (qvec4Get (dcacheFlushNextEval dc wbCombIn exIn memIn wbCtrl flMem sramRd).2.1.2.1 w)
      (tagRams w) (tagRams' w))
    (hDataSteps : ∀ w : Fin 4, SramModel.SyncRamStep SramModel.expandByteMask4
      (qvec4Get (dcacheFlushNextEval dc wbCombIn exIn memIn wbCtrl flMem sramRd).2.1.1 w)
      (dataRams w) (dataRams' w))
    (hPrefix : TagsClearedBelow tagRams cnt.toNat) (hCoh : DCacheTagsCoh mem tagRams dataRams) :
    let wbOut := DataCache.dcacheWbCombMod.eval wbCombIn.toQ
    let dc' := (dcacheFlushNextEval dc wbCombIn exIn memIn wbCtrl flMem sramRd).1
    wbOut.1.1 = 1#1 ∧ (DataCache.DCacheCpuOutRec.ofQ wbOut.1).flushReady = 0#1 ∧
    (DataCache.DCacheMemCmdOutRec.ofQ wbOut.2.1).cmdValid = 0#1 ∧
    dcCtrlFlusherCounter (dcCtrl dc') = cnt + 1#8 ∧ dcCtrlFlusherWaitDone (dcCtrl dc') = 1#1 ∧
    dcCtrlLoaderValid (dcCtrl dc') = 0#1 ∧ TagsClearedBelow tagRams' (cnt.toNat + 1) ∧
    DCacheTagsCoh mem tagRams' dataRams' := by
  have hDcRt : wbCombIn.state.toQ = dc := hWbSt ▸ DataCache.DataCacheStateRec.toQ_ofQ dc
  rcases wbCombIn with ⟨wbSt, wbV, wbSd, mRdy, mRspV, mRspD, mRspE⟩
  dsimp only at hWbV0 hDcRt; subst wbV
  have hExHalt := dcache_flushing_halts_execute
    (wbSt.toQ, 0#1, wbSd, mRdy, mRspV, mRspD, mRspE, ()) (by rw [hDcRt, hCnt]; exact hFl)
  rcases dc with ⟨sA, sBMmu, sB,
    ⟨amoR, amoV, flW, flC, flS, lrsc, mSent, lVld, lCnt, lWays, lErr, lVldP, ⟨⟩⟩, ⟨⟩⟩
  rcases wbCtrl with ⟨wbCV, wbCSt, wbCF, wbCSd⟩
  rcases flMem with ⟨fV, fSl, fLid, fMRdy, fMRspV, fMRspD, fMRspE⟩
  dsimp only [dcCtrl, dcCtrlFlusherCounter, dcCtrlFlusherWaitDone, dcCtrlFlusherStart,
    dcCtrlLoaderValid, QPath.get, QType.structGetAt] at hCnt hWait1 hStart0 hLdr0 hWbCtrlV0 hFull
  subst flC; subst flW; subst flS; subst lVld; subst wbCV; subst fSl
  have hWbP :
      let wbOut := DataCache.dcacheWbCombMod.eval
        (wbSt.toQ, 0#1, wbSd, mRdy, mRspV, mRspD, mRspE, ())
      (DataCache.DCacheCpuOutRec.ofQ wbOut.1).flushReady = 0#1 ∧
      (DataCache.DCacheMemCmdOutRec.ofQ wbOut.2.1).cmdValid = 0#1 ∧ wbOut.2.2.1.2.2.1 = 0#1 := by
    dsimp only; rw [hDcRt]
    dsimp only [QCombModule.eval, DataCache.dcacheWbCombMod, DataCache.dcacheWbCombFn,
      DataCache.dcacheWbCombBody, DataCache.DCacheCpuOutRec.ofQ, DataCache.DCacheMemCmdOutRec.ofQ,
      DataCache.DCacheWbCombOut, DataCache.DCacheWbCombOutRec.qtype, DataCache.DCacheCpuOut,
      DataCache.DCacheCpuOutRec.qtype, DataCache.DCacheMemCmdOut,
      DataCache.DCacheMemCmdOutRec.qtype, DataCache.DCacheWbInternal,
      DataCache.DCacheWbInternalRec.qtype]; dsimp_qcore
    exact ⟨by simp [hFl], by simp, by simp⟩
  obtain ⟨hCnt', hW', hL', hDNoWr, hTagCmd⟩ :=
    dcacheNext_flushing_spec sA sBMmu sB amoR wbCSd fMRspD amoV lrsc mSent lErr lVldP wbCSt wbCF
      fV fMRdy fMRspV fMRspE cnt lCnt lWays fLid _ exIn.toQ memIn.toQ sramRd.toQ hFl hWbP.2.2
  obtain ⟨hPref', hTagEq⟩ := tagClear_preserves_prefix hFl hTagSteps hTagCmd hPrefix
  refine ⟨hExHalt, hWbP.1, hWbP.2.1, hCnt', hW', hL', hPref', fun w set wordOff hVal1 hM2 => ?_⟩
  have heq := hTagEq w set hVal1; rw [heq] at hVal1 hM2 ⊢
  rw [syncRam_masked_noWr (hDataSteps w) (hDNoWr w) (set ++ wordOff)]
  exact hCoh w set wordOff hVal1 hM2
/-- Exact live decode certificate for `FENCE_I` (`0x0000100f`) and `CFLUSH_D_L1` (`0x0000500f`). -/
private theorem bao1x_cacheFlush_decode_exact :
    let dFI := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x0000_100f#32)
    let dCF := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x0000_500f#32)
    Kraken.RISCV.decode32 .RV32 0x0000_100f#32 = some ⟨.FENCE_I⟩ ∧ dFI.legal = 1#1 ∧
    dFI.ctrl.rfWe = 0#1 ∧ dFI.ctrl.memEn = 0#1 ∧ dFI.ctrl.memMgmt = 0#1 ∧ dFI.ctrl.isCsr = 0#1 ∧
    dFI.ctrl.branchCtrl = .inc ∧ dFI.ctrl.envCtrl = .none ∧
    DecodeSpecs.isFenceI 0x0000_100f#32 = 1#1 ∧
    Kraken.RISCV.decode32 .RV32 0x0000_500f#32 = some ⟨.CFLUSH_D_L1⟩ ∧ dCF.legal = 1#1 ∧
    dCF.ctrl.rfWe = 0#1 ∧ dCF.ctrl.memEn = 0#1 ∧ dCF.ctrl.memMgmt = 1#1 ∧ dCF.ctrl.isCsr = 0#1 ∧
    dCF.ctrl.branchCtrl = .inc ∧ dCF.ctrl.envCtrl = .none ∧
    DecodeSpecs.isFenceI 0x0000_500f#32 = 0#1 ∧
    (0x0000_500f#32 : BitVec 32).extractLsb' 15 5 = 0#5 := by decide
/-- Machine state with `mip` refreshed from `env.extMip ms.tick` (matching `MmioByteStep`). -/
public abbrev withExtMip (env : MmioEnv 32) (ms : MmioState 32) : MachineState 32 :=
  ⟨{ ms.mach.data with csrs := { ms.mach.data.csrs with mip := env.extMip ms.tick } }, ms.mach.pc⟩
private theorem mmioByteStep_of_fetch32_exact
    {img : ByteArray} {baseAddr pc w : BitVec 32} {env : MmioEnv 32} {ms : MmioState 32}
    {ins : Kraken.RISCV.Instr} {mach' : MachineState 32} (hM2 : InM2Aperture baseAddr img.size)
    (hPcEq : ms.mach.pc = Int64.ofBitVec (pc.zeroExtend 64)) (hAl2 : pcAligned2 pc)
    (hLo : baseAddr.toNat ≤ pc.toNat) (h4 : pc.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hImgW : readU32LE img (pc.toNat - baseAddr.toNat) = w)
    (hDec : Kraken.RISCV.decode32 .RV32 w = some ins)
    (hExec : (execDecoded .rv32imacM (withExtMip env ms) 4 ins .done).All (fun s => s = mach')) :
    Kraken.RISCV.MmioByteStep .rv32imacM img baseAddr env ms
      { mach := mach', mmioLog := ms.mmioLog, tick := ms.tick + 1 } := by
  have hPcNat : ms.mach.pc.toUInt64.toNat = pc.toNat := by rw [hPcEq, pc64_toNat]
  have hIn : pcInImage baseAddr img.size ms.mach.pc := by
    unfold pcInImage; rw [hPcNat]; have := hM2.no_wrap; exact ⟨by omega, hLo, by omega⟩
  have hAl : ms.mach.pc.toUInt64.toNat % Config.rv32imacM.ialign = 0 := by
    rw [hPcNat]; exact (extract01_eq_zero_iff_even pc).mp hAl2
  let stIn := withExtMip env ms
  have hS1 : byteStep1 .rv32imacM img baseAddr stIn (fun s => s = mach') :=
    byteStep1_of_fetch32 hIn hAl (hPcNat.symm ▸ h4) (by rw [hPcNat, hImgW]; exact hDec) hExec
  obtain ⟨ks', hEv, hEq⟩ := evalEffectsMmio_of_all Config.rv32imacM.priv env stIn ms.tick
    ms.mmioLog (unalignedCauseOfStep .rv32imacM img baseAddr stIn.pc) hS1
    (CT.stepB_deterministic .rv32imacM img baseAddr stIn)
  subst hEq; exact ⟨hIn, by dsimp only; rw [hEv]⟩
/-- **Headline 2 (`CFLUSH_D_L1` + `FENCE_I` Static Decode & Kraken NOP Refinement):** proves
`rv32DecodeEval` decodes both words as legal non-reg/non-mem incremental ops (`rfWe = 0`,
`memEn = 0`, `branchCtrl = .inc`, `envCtrl = .none`) matching Kraken `Operation.interp .rv32imacM`
NOP and `MmioByteStep` (single-step cache-flush coherence is proved separately in
`icache_flush_step_preserves_coh` and `dcache_flush_step_preserves_coh`). -/
public theorem bao1x_cacheFlush_refines_kraken_nop
    (img : ByteArray) (baseAddr pc w : BitVec 32) (env : MmioEnv 32) (ms : MmioState 32)
    (hWord : w = 0x0000_100f#32 ∨ w = 0x0000_500f#32) (hM2 : InM2Aperture baseAddr img.size)
    (hPcEq : ms.mach.pc = Int64.ofBitVec (pc.zeroExtend 64)) (hAl2 : pcAligned2 pc)
    (hLo : baseAddr.toNat ≤ pc.toNat) (h4 : pc.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hImgW : readU32LE img (pc.toNat - baseAddr.toNat) = w) :
    let d := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)
    d.legal = 1#1 ∧ d.ctrl.rfWe = 0#1 ∧ d.ctrl.memEn = 0#1 ∧
    d.ctrl.branchCtrl = .inc ∧ d.ctrl.envCtrl = .none ∧
    (∃ ins, Kraken.RISCV.decode32 .RV32 w = some ins ∧
      (∀ [Kraken.Labels] p s next jmp,
        Kraken.RISCV.Operation.interp .rv32imacM ins.op p s next jmp = next s)) ∧
    Kraken.RISCV.MmioByteStep .rv32imacM img baseAddr env ms
      { mach := ⟨(withExtMip env ms).data, Int64.ofBitVec ((pc + 4#32).zeroExtend 64)⟩
      , mmioLog := ms.mmioLog, tick := ms.tick + 1 } := by
  obtain ⟨hFI, hFL, hFRf, hFM, _, _, hFBr, hFEnv, _,
    hCF, hCL, hCRf, hCM, _, _, hCBr, hCEnv, _, _⟩ := bao1x_cacheFlush_decode_exact
  have hStep : ∀ ins, decode32 .RV32 w = some ins →
      (∀ [Kraken.Labels] p s nx jm, Operation.interp .rv32imacM ins.op p s nx jm = nx s) →
      MmioByteStep .rv32imacM img baseAddr env ms
        { mach := ⟨(withExtMip env ms).data, Int64.ofBitVec ((pc + 4#32).zeroExtend 64)⟩
        , mmioLog := ms.mmioLog, tick := ms.tick + 1 } := fun ins hD hN =>
    mmioByteStep_of_fetch32_exact hM2 hPcEq hAl2 hLo h4 hImgW hD (by
      unfold execDecoded Instr.interp; dsimp only [Config.rv32imacM, Config.bits, Xlen.bits]
      letI : Kraken.Labels := ⟨fun _ => none⟩
      show (Operation.interp .rv32imacM ins.op _ (withExtMip env ms).data _ _).All _
      rw [hN]; dsimp only [Kraken.Effects.All, withExtMip]; rw [hPcEq, pc64_setWidth32])
  rcases hWord with rfl | rfl
  · exact ⟨hFL, hFRf, hFM, hFBr, hFEnv, ⟨⟨.FENCE_I⟩, hFI, fun _ _ _ _ => rfl⟩,
      hStep ⟨.FENCE_I⟩ hFI (fun _ _ _ _ => rfl)⟩
  · exact ⟨hCL, hCRf, hCM, hCBr, hCEnv, ⟨⟨.CFLUSH_D_L1⟩, hCF, fun _ _ _ _ => rfl⟩,
      hStep ⟨.CFLUSH_D_L1⟩ hCF (fun _ _ _ _ => rfl)⟩
/-! ## 3. `AMO_W` (`amoor.w` / `amoadd.w` / All 9 RV32A Ops) on M2 SRAM Bridge -/
/-- Live Baochip-1x PMA IO-range predicate (`Soc.AddrMap.isIoRange`). -/
public abbrev hwIsIoRange (pa : BitVec 32) : BitVec 1 :=
  (isIoRange (var := QType.interp) (fn := QType.interpFn) (.const pa)).interp
public theorem hwIsIoRange_eq_zero_of_inM2 {pa : BitVec 32} (hM2 : InM2Addr pa) :
    hwIsIoRange pa = 0#1 := by
  rcases bv1_cases (hwIsIoRange pa) with h0 | h1; · exact h0
  · exfalso; have hSpec := (isIoRange_matches_spec pa).mp h1
    have hTop : (pa.extractLsb' 28 4).toNat = pa.toNat / 2 ^ 28 := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have := pa.isLt; exact Nat.mod_eq_of_lt (by omega)
    rcases hM2 with ⟨hLo, hHi⟩; rcases hSpec with h4 | h5 | hGe
    · have := congrArg BitVec.toNat h4; rw [hTop] at this; change _ = 4 at this; omega
    · have := congrArg BitVec.toNat h5; rw [hTop] at this; change _ = 5 at this; omega
    · rw [hTop] at hGe; omega
/-- Exact correspondence between Bao1x `Lsu.{dcReqOfCtrlMod, amoAluMod}` and
`Kraken.RISCV.AmoOp.eval` across ALL 9 RV32A `AMO*.W` operations. -/
private theorem amoAlu_eq_kraken_amoOp (w : BitVec 32) (amo : AmoOp) (rd rs1 rs2 : Reg)
    (oldVal srcVal : BitVec 32) (hDec : decode32 .RV32 w = some ⟨.AMO_W amo rd rs1 rs2⟩) :
    let req := Lsu.LsuDcReqRec.ofQ
      (Lsu.dcReqOfCtrlMod.eval (1#1, 0#1, 1#1, w.extractLsb' 12 2, w.extractLsb' 27 5, ()))
    Lsu.amoAluMod.eval (srcVal, oldVal, req.amoSwap, req.amoAlu, ()) = amo.eval oldVal srcVal := by
  have hf5 := (decode32_op_spec w ⟨.AMO_W amo rd rs1 rs2⟩ hDec).2.1.2.2.2.2.2
  dsimp only; rw [amoAlu_spec]
  change rv32aAmoSpec srcVal oldVal ((w.extractLsb' 27 5).extractLsb' 0 1)
    ((w.extractLsb' 27 5).extractLsb' 2 3) = amo.eval oldVal srcVal
  rw [hf5]; cases amo with
  | swap => rfl | add => exact BitVec.add_comm _ _
  | xor => exact BitVec.xor_comm _ _
  | and => exact BitVec.and_comm _ _
  | or => exact BitVec.or_comm _ _
  | min | max =>
    change (if srcVal.slt oldVal then _ else _) = (if oldVal.slt srcVal then _ else _)
    cases h1 : srcVal.slt oldVal <;> cases h2 : oldVal.slt srcVal <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      simp only [BitVec.slt, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 <;>
      first | rfl | omega | exact BitVec.eq_of_toInt_eq (by omega)
  | minu | maxu =>
    change (if srcVal.ult oldVal then _ else _) = (if oldVal.ult srcVal then _ else _)
    cases h1 : srcVal.ult oldVal <;> cases h2 : oldVal.ult srcVal <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      simp only [BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 <;>
      first | rfl | omega | exact BitVec.eq_of_toNat_eq (by omega)
/-- Exact live decode + address-calculation certificate for every RV32A `AMO_W` word. -/
private theorem bao1x_amo_decode_and_addr_exact (w pc rs1Val rs2Val : BitVec 32)
    (amo : AmoOp) (rd rs1 rs2 : Reg) (hDec : decode32 .RV32 w = some ⟨.AMO_W amo rd rs1 rs2⟩) :
    let d := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w); let c := d.ctrl
    let srcOut := evalQFns AluBranchShift.srcPluginFn (0#1, rs1Val, rs2Val, pc,
      w.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ, c.src2ForceZero, c.srcLessUns,
      c.srcUseSubLess, ())
    d.legal = 1#1 ∧ c.memEn = 1#1 ∧ c.memWr = 1#1 ∧ c.memLrsc = 0#1 ∧ c.memAmo = 1#1 ∧
    c.rfWe = BitVec.ofBool (rd != .x0) ∧ c.branchCtrl = .inc ∧ c.envCtrl = .none ∧
    c.isAes = 0#1 ∧ c.isMul = 0#1 ∧ c.isCsr = 0#1 ∧ c.memMgmt = 0#1 ∧
    w.extractLsb' 12 3 = 2#3 ∧ srcOut.2.2.1 = rs1Val := by
  obtain ⟨hop, hf3, hrd, _, _, hf5⟩ := (decode32_op_spec w ⟨.AMO_W amo rd rs1 rs2⟩ hDec).2.1
  unfold rvOpcode at hop; unfold rvFunct3 at hf3; unfold rvRd at hrd
  have hLeg := bao1x_decode_legal_of_kraken w ⟨.AMO_W amo rd rs1 rs2⟩ hDec
  have hNS : (w == 0x00000073#32) = false ∧ (w == 0x00100073#32) = false ∧
      (w == 0x30200073#32) = false ∧ (w == 0x10200073#32) = false ∧
      (w == 0x10500073#32) = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [beq_eq_false_iff_ne] <;> intro h <;> subst h <;> cases hop
  let amoCls : Decode.Rv32Class.interp := (0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1,
    0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ())
  have hCls : DecodeSpecs.rv32ClassifyEval w = amoCls := by
    unfold DecodeSpecs.rv32ClassifyEval Decode.rv32Classify
    dsimp only [Decode.Rv32Class, Decode.Rv32ClassRec.qtype, amoCls]; dsimp_qcore
    simp only [hNS.1, hNS.2.1, hNS.2.2.1, hNS.2.2.2.1, hNS.2.2.2.2, hop, hf3]
    cases amo <;> simp [hf5, Decode.opLoad, Decode.opStore, Decode.opImm, Decode.opReg,
      Decode.opAmo, Decode.opSystem, Decode.opLui, Decode.opAuipc, Decode.opJal, Decode.opJalr,
      Decode.opBranch, Decode.opMiscMem] <;> rfl
  have hP : let d := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.ctrlOfEval w amoCls); let c := d.ctrl
      d.legal = 1#1 ∧ c.memEn = 1#1 ∧ c.memWr = 1#1 ∧ c.memLrsc = 0#1 ∧ c.memAmo = 1#1 ∧
      c.rfWe = BitVec.ofBool (w.extractLsb' 7 5 != 0#5) ∧ c.branchCtrl = .inc ∧
      c.envCtrl = .none ∧ c.isAes = 0#1 ∧ c.isMul = 0#1 ∧ c.isCsr = 0#1 ∧ c.memMgmt = 0#1 ∧
      c.src1Ctrl = .rs1 ∧ c.src2Ctrl = .pc ∧ c.src2ForceZero = 1#1 ∧ c.srcUseSubLess = 0#1 := by
    dsimp only [DecodeSpecs.ctrlOfEval, Decode.ctrlOf, amoCls, Decode.Rv32DecodedRec.ofQ,
      Decode.DecodedCtrlRec.ofQ, Decode.Rv32Class, Decode.Rv32ClassRec.qtype, Decode.Rv32Decoded,
      Decode.Rv32DecodedRec.qtype, Decode.DecodedCtrl, Decode.DecodedCtrlRec.qtype]; dsimp_qcore
    rw [hf3]; simp only [quartz_simp]
    exact ⟨trivial, trivial, trivial, trivial, trivial, by simp [bne], rfl, rfl, trivial, trivial,
      trivial, trivial, rfl, rfl, trivial, trivial⟩
  obtain ⟨hL, hME, hMW, hML, hMA, hRf, hBr, hEnv, hAes, hMul, hCsr, hMm, hS1, hS2, hFz, hSub⟩ := hP
  dsimp only; rw [rv32Decode_legal_eq_ctrlOf_full w hLeg, hCls]
  refine ⟨hL, hME, hMW, hML, hMA, by rw [hRf, hrd, reg_ofBitVec5_bne_x0],
    hBr, hEnv, hAes, hMul, hCsr, hMm, hf3, ?_⟩
  rw [hS1, hS2, hFz, hSub]; exact BitVec.add_zero rs1Val
/-- Build aligned non-IO M2 Stage-B `DataCacheStateRec` & `DCacheWbCombInRec` for an `AMO_W` hit. -/
private def mkAmoM2DCacheState (w addr : BitVec 32) (k : Fin 4)
    (ways : QVec (BitVec 32) 4) (sA : DataCache.DCacheStageARec)
    (ctrl : DataCache.DCacheCtrlRec) : DataCache.DataCacheStateRec :=
  let req := Lsu.LsuDcReqRec.ofQ
    (Lsu.dcReqOfCtrlMod.eval (1#1, 0#1, 1#1, w.extractLsb' 12 2, w.extractLsb' 27 5, ()))
  let mmu : DataCache.DCacheMmuRspRec :=
    { physicalAddress := addr, isIoAccess := 0#1, isPaging := 0#1, allowRead := 1#1,
      allowWrite := 1#1, exception := 0#1, refilling := 0#1 }
  let sB : DataCache.DCacheStageBRec :=
    { ways := ways, req := req, tagErrs := 0#4, collisions := 0#4, unaligned := 0#1,
      waysHits := oneHot4 k, mask := 0xF#4 }
  { stageA := sA, stageBMmu := mmu, stageB := sB, ctrl := ctrl }
private abbrev mkAmoM2WbIn (w addr srcVal : BitVec 32) (k : Fin 4) (ways : QVec (BitVec 32) 4)
    (sA : DataCache.DCacheStageARec) (c : DataCache.DCacheCtrlRec) : DataCache.DCacheWbCombInRec :=
  { state := mkAmoM2DCacheState w addr k ways sA c, wbValid := 1#1, wbStoreData := srcVal,
    memCmdReady := 1#1, memRspValid := 0#1, memRspData := 0#32, memRspError := 0#1 }
private abbrev mkAmoM2WbOut (addr wbAesCalc : BitVec 32) (wbMulLow : BitVec 52)
    (wbMulHh : BitVec 32) (rfWe : BitVec 1) (cpu : DataCache.DCacheCpuOutRec) :
    RegFile.WbStageOutRec :=
  let wbIn : RegFile.WbStageInRec :=
    { wbValid := 1#1, wbFunct3 := 2#3, wbRfData := addr, wbIsAes := 0#1, wbAesCalc := wbAesCalc,
      wbIsMul := 0#1, wbMulLow := wbMulLow, wbMulHh := wbMulHh, wbMemEn := 1#1, wbMemLrsc := 0#1,
      wbMemWr := 1#1, dcWbData := cpu.wbData, dcWbExclOk := 0#1, dcRedo := cpu.redo,
      dcWbAccErr := cpu.wbAccessError, dcWbMmuExc := cpu.wbMmuException,
      dcWbUnalign := cpu.wbUnalignedAccess, wbIsDbusSharing := 0#1,
      dcWbHalt := cpu.wbHaltIt, wbRfWe := rfWe }
  RegFile.WbStageOutRec.ofQ ((RegFile.wbStageComb (var := QType.interp) (fn := QType.interpFn)
    (.const wbIn.toQ)).interp)
/-- **Live 2-Phase `DataCache` + `wbStageComb` M2 AMO RMW Spec:** Phase 1 computes `amo.eval` while
halting WB; Phase 2 commits `wbFinal = oldVal` (`wbFire = rfWe`) and issues the M2 store. -/
private theorem dcache_amo_m2_two_phase_spec (w addr oldVal srcVal : BitVec 32) (amo : AmoOp)
    (rd rs1 rs2 : Reg) (k : Fin 4) (ways : QVec (BitVec 32) 4) (sA : DataCache.DCacheStageARec)
    (ctrl0 : DataCache.DCacheCtrlRec) (wbAesCalc : BitVec 32) (wbMulLow : BitVec 52)
    (wbMulHh : BitVec 32) (rfWe : BitVec 1)
    (hDec : decode32 .RV32 w = some ⟨.AMO_W amo rd rs1 rs2⟩) (hAddrAl4 : addr.toNat % 4 = 0)
    (hWayK : QVec.getD 0#32 ways k.val = oldVal) (hLdr0 : ctrl0.loaderValid = 0#1)
    (hAmoV0 : ctrl0.amoResultValid = 0#1) :
    let out1 := DataCache.DCacheWbCombOutRec.ofQ
      (DataCache.dcacheWbCombMod.eval (mkAmoM2WbIn w addr srcVal k ways sA ctrl0).toQ)
    let ctrl2 := { ctrl0 with amoResultReg := out1.internal.amoResult, amoResultValid := 1#1 }
    let out2 := DataCache.DCacheWbCombOutRec.ofQ
      (DataCache.dcacheWbCombMod.eval (mkAmoM2WbIn w addr srcVal k ways sA ctrl2).toQ)
    let wbOut := mkAmoM2WbOut addr wbAesCalc wbMulLow wbMulHh rfWe out2.cpu
    let newVal := amo.eval oldVal srcVal
    out1.cpu.wbHaltIt = 1#1 ∧ out1.cpu.redo = 0#1 ∧ out1.mem.cmdValid = 0#1 ∧
    out1.internal.amoResult = newVal ∧ out2.cpu.wbHaltIt = 0#1 ∧ out2.cpu.redo = 0#1 ∧
    out2.cpu.wbData = oldVal ∧ out2.mem.cmdValid = 1#1 ∧ out2.mem.cmdWr = 1#1 ∧
    out2.mem.cmdUncached = 0#1 ∧ out2.mem.cmdAddr = addr ∧ out2.mem.cmdData = newVal ∧
    out2.mem.cmdMask = 0xF#4 ∧ out2.mem.cmdSize = 2#3 ∧
    wbOut.wbFinal = oldVal ∧ wbOut.wbFire = rfWe := by
  have hAmoEq := amoAlu_eq_kraken_amoOp w amo rd rs1 rs2 oldVal srcVal hDec
  have hF3 : w.extractLsb' 12 3 = 2#3 := (decode32_op_spec w ⟨.AMO_W amo rd rs1 rs2⟩ hDec).2.1.2.1
  have hSz : w.extractLsb' 12 2 = 2#2 := by
    have := bv_extract_extract w (s1 := 12) (len1 := 3) (s2 := 0) (len2 := 2) (by decide)
    rw [hF3] at this; exact this.symm
  have hOh0 := (by decide : ∀ j : Fin 4, (0#4 &&& oneHot4 j) = 0#4 ∧ (oneHot4 j &&& 0#4) = 0#4 ∧
    BitVec.ofBool (oneHot4 j == 0#4) = 0#1) k
  have hPhase : ∀ (c : DataCache.DCacheCtrlRec), c.loaderValid = 0#1 →
      let out := DataCache.DCacheWbCombOutRec.ofQ
        (DataCache.dcacheWbCombMod.eval (mkAmoM2WbIn w addr srcVal k ways sA c).toQ)
      out.cpu.redo = 0#1 ∧ out.cpu.wbData = oldVal ∧ out.cpu.wbAccessError = 0#1 ∧
      out.cpu.wbMmuException = 0#1 ∧ out.cpu.wbUnalignedAccess = 0#1 ∧
      out.internal.amoResult = amo.eval oldVal srcVal ∧
      (c.amoResultValid = 0#1 → out.cpu.wbHaltIt = 1#1 ∧ out.mem.cmdValid = 0#1) ∧
      (c.amoResultValid = 1#1 → out.cpu.wbHaltIt = 0#1 ∧ out.mem.cmdValid = 1#1 ∧
        out.mem.cmdWr = 1#1 ∧ out.mem.cmdUncached = 0#1 ∧ out.mem.cmdAddr = addr ∧
        out.mem.cmdData = c.amoResultReg ∧ out.mem.cmdMask = 0xF#4 ∧ out.mem.cmdSize = 2#3) := by
    intro c hL; rcases c with ⟨aReg, aV, flW, flC, flS, lrsc, mSent, lVld, lCnt, lWays, lErr, lVldP⟩
    dsimp only at hL ⊢; subst lVld
    have hAlu : (Lsu.amoAluBody (var := QType.interp) (fn := QType.interpFn)
        (.var (srcVal, oldVal, (w.extractLsb' 27 5).extractLsb' 0 1,
          (w.extractLsb' 27 5).extractLsb' 2 3, ()))).interp = amo.eval oldVal srcVal := hAmoEq
    dsimp only [mkAmoM2WbIn, mkAmoM2DCacheState, QCombModule.eval, DataCache.dcacheWbCombMod,
      DataCache.dcacheWbCombFn, DataCache.dcacheWbCombBody, DataCache.DCacheWbCombInRec.toQ,
      DataCache.DataCacheStateRec.toQ, DataCache.DCacheMmuRspRec.toQ, DataCache.DCacheStageBRec.toQ,
      DataCache.DCacheCtrlRec.toQ, DataCache.DCacheWbCombOutRec.ofQ, DataCache.DCacheCpuOutRec.ofQ,
      DataCache.DCacheMemCmdOutRec.ofQ, DataCache.DCacheWbInternalRec.ofQ, Lsu.dcReqOfCtrlMod,
      Lsu.dcReqOfCtrlFn, Lsu.dcReqOfCtrlBody, Lsu.LsuDcReqRec.ofQ, Lsu.LsuDcReqRec.toQ,
      Mmu.dtlbFault, Mmu.DtlbFaultOut.qtype, Lsu.AmoAluIn, Lsu.AmoAluInRec.qtype,
      DataCache.DCacheWbCombOut, DataCache.DCacheWbCombOutRec.qtype, DataCache.DCacheCpuOut,
      DataCache.DCacheCpuOutRec.qtype, DataCache.DCacheMemCmdOut,
      DataCache.DCacheMemCmdOutRec.qtype, DataCache.DCacheWbInternal,
      DataCache.DCacheWbInternalRec.qtype, Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype]; dsimp_qcore
    simp only [hOh0.1, hOh0.2.1, hOh0.2.2, bv1_zero_and, bv1_and_zero, bv1_zero_or, bv1_or_zero,
      bv1_one_and, bv1_and_one, bv1_or_one, show (0#4 == 0#4) = true by decide,
      show (1#1 == 0#1) = false by decide, show (0#1 == 0#1) = true by decide,
      show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
      bv1_ofBool_true, bv1_ofBool_false, Bool.false_eq_true, ↓reduceIte, hSz]
    rcases k with ⟨kv, hkv⟩
    match kv, hkv with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      dsimp only [oneHot4, QPath.plug, QType.default]; simp [hWayK]
      exact ⟨hAlu, fun h0 => by subst h0; decide, fun h1 => by subst h1; simp⟩
  obtain ⟨hR1, _, _, _, _, hRes1, hP10, _⟩ := hPhase ctrl0 hLdr0; obtain ⟨hH1, hC1⟩ := hP10 hAmoV0
  obtain ⟨hR2, hD2w, hE2, hM2e, hU2, _, _, hP21⟩ :=
    hPhase { ctrl0 with amoResultReg := amo.eval oldVal srcVal, amoResultValid := 1#1 } hLdr0
  obtain ⟨hH2, hC2, hWr2, hUnc2, hA2, hD2, hM2, hS2⟩ := hP21 rfl; dsimp only; rw [hRes1]
  refine ⟨hH1, hR1, hC1, rfl, hH2, hR2, hD2w, hC2, hWr2, hUnc2, hA2, hD2, hM2, hS2, ?_, ?_⟩
  · have hLo2 : addr.extractLsb' 0 2 = 0#2 :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]; exact hAddrAl4)
    dsimp only [mkAmoM2WbOut, RegFile.wbStageComb, RegFile.WbStageInRec.toQ,
      RegFile.WbStageOutRec.ofQ, RegFile.WbStageOut, RegFile.WbStageOutRec.qtype, qMux4]
    rw [hD2w]; dsimp_qcore
    simp only [hLo2, (bv32_extract01_of_extract02 addr hLo2).2, bv1_zero_and, bv1_and_zero,
      bv1_ofBool_false, show (2#3 : BitVec 3).extractLsb' 0 2 = 2#2 by decide,
      show (0#2 : BitVec 2).extractLsb' 1 1 = 0#1 by decide,
      show (0#2 : BitVec 2).extractLsb' 0 1 = 0#1 by decide,
      show (2#2 == 0#2) = false by decide, show (2#2 == 1#2) = false by decide,
      show (1#1 &&& 1#1) = 1#1 by decide, show (0#1 != 0#1) = false by decide,
      show (1#1 != 0#1) = true by decide, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h8 : i < 8; · simp [h8, show i < 8 + 8 by omega]
    · by_cases h16 : i < 16
      · simp [h8, show i < 8 + 8 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
      · have : Nat.add 8 8 = 16 := rfl
        simp [h16, show i - 16 < 16 by omega, show 16 + (i - 16) = i by omega]
  · dsimp only [mkAmoM2WbOut, RegFile.wbStageComb, RegFile.WbStageInRec.toQ,
      RegFile.WbStageOutRec.ofQ, RegFile.WbStageOut, RegFile.WbStageOutRec.qtype]
    rw [hH2, hR2, hE2, hM2e, hU2]; dsimp_qcore; rcases bv1_cases rfWe with rfl | rfl <;> decide
private theorem memAgrees32_writeByte {mem0 : PhysMem} {dmem : Mem 32}
    (hMem : memAgrees32 mem0 dmem) (a : BitVec 32) (b : BitVec 8) :
    memAgrees32 (mem0.writeByte a b) (dmem.insert a (UInt8.ofBitVec b)) := by
  intro k v hg; rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert] at hg
  unfold PhysMem.writeByte; by_cases hEq : a = k
  · rcases hEq with rfl; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
    rcases hg with rfl; simp
  · simp only [beq_false_of_ne hEq] at hg; simp only [Ne.symm hEq, ↓reduceIte]
    exact hMem k v (by rwa [Std.ExtHashMap.get?_eq_getElem?])
private theorem memAgrees32_applyMaskedWord32_full {mem0 : PhysMem} {dmem : Mem 32}
    (hMem : memAgrees32 mem0 dmem) (addr val : BitVec 32) :
    memAgrees32 (mem0.writeMasked32 addr val 0xF#4) (applyMaskedWord32 dmem addr val 0xF#4) := by
  unfold PhysMem.writeMasked32 applyMaskedWord32
  have hF : ∀ i < 4, (0xF#4 : BitVec 4).getLsbD i = true := by decide
  simp only [hF 0 (by decide), hF 1 (by decide), hF 2 (by decide), hF 3 (by decide), ↓reduceIte]
  exact memAgrees32_writeByte (memAgrees32_writeByte (memAgrees32_writeByte
    (memAgrees32_writeByte hMem addr _) (addr + 1#32) _) (addr + 2#32) _) (addr + 3#32) _
/-- **Headline 3 (`AMO_W` ALU + LSU M2 SRAM Refinement):** for ANY RV32A `AMO_W` on aligned M2
SRAM (`hwIsIoRange = 0#1`), links `Lsu.amoAluMod` + `lsu_{load,store}_eq_kraken` to `MmioByteStep`
(hit-case 2-phase `DataCache` + `wbStageComb` RMW behavior is proved separately in
`dcache_amo_m2_two_phase_spec`). -/
public theorem bao1x_amoM2_refines_kraken (img : ByteArray) (baseAddr pc w : BitVec 32)
    (amo : AmoOp) (rd rs1 rs2 : Reg) (regs0 : Fin 32 → BitVec 32) (mem0 : PhysMem)
    (env : MmioEnv 32) (ms : MmioState 32) (oldVal : BitVec 32)
    (hDec : decode32 .RV32 w = some ⟨.AMO_W amo rd rs1 rs2⟩)
    (hM2Img : InM2Aperture baseAddr img.size)
    (hPcEq : ms.mach.pc = Int64.ofBitVec (pc.zeroExtend 64)) (hAl2 : pcAligned2 pc)
    (hLo : baseAddr.toNat ≤ pc.toNat) (h4 : pc.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hImgW : readU32LE img (pc.toNat - baseAddr.toNat) = w)
    (hRegs : regsAgree32 regs0 ms.mach.data.regs) (hMem : memAgrees32 mem0 ms.mach.data.dmem)
    (hAddrM2 : InM2Addr (regs0 rs1.toFin)) (hAddrAl4 : (regs0 rs1.toFin).toNat % 4 = 0)
    (hMapped : readWord32? ms.mach.data.dmem (regs0 rs1.toFin) = some oldVal) :
    let addr := regs0 rs1.toFin; let srcVal := regs0 rs2.toFin; let newVal := amo.eval oldVal srcVal
    let req := Lsu.LsuDcReqRec.ofQ
      (Lsu.dcReqOfCtrlMod.eval (1#1, 0#1, 1#1, w.extractLsb' 12 2, w.extractLsb' 27 5, ()))
    hwIsIoRange addr = 0#1 ∧
    Lsu.amoAluMod.eval (srcVal, oldVal, req.amoSwap, req.amoAlu, ()) = newVal ∧
    ∃ ms', Kraken.RISCV.MmioByteStep .rv32imacM img baseAddr env ms ms' ∧
      ms'.mmioLog = ms.mmioLog ∧ ms'.tick = ms.tick + 1 ∧
      regsAgree32 (regFileWrite regs0 rd.toFin oldVal) ms'.mach.data.regs ∧
      memAgrees32 (mem0.writeMasked32 addr newVal 0xF#4) ms'.mach.data.dmem ∧
      ms'.mach.data.csrs = { ms.mach.data.csrs with mip := env.extMip ms.tick } ∧
      ms'.mach.pc = Int64.ofBitVec ((pc + 4#32).zeroExtend 64) := by
  dsimp only; refine ⟨hwIsIoRange_eq_zero_of_inM2 hAddrM2,
    amoAlu_eq_kraken_amoOp w amo rd rs1 rs2 oldVal (regs0 rs2.toFin) hDec, ?_⟩
  let addr := regs0 rs1.toFin; let newVal := amo.eval oldVal (regs0 rs2.toFin)
  have hVaLo2 : addr.extractLsb' 0 2 = 0#2 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]; exact hAddrAl4)
  have hAlW32 : isAligned .W32 addr = true := by simp [isAligned, hVaLo2]
  have hWaEq : addr &&& ~~~3#32 = addr := wordAlign32_of_aligned addr hAddrAl4
  obtain ⟨iLd, hLoadInt, hFmtEq⟩ :=
    (lsu_load_eq_kraken ms.mach.data.dmem addr oldVal (by rw [hWaEq]; exact hMapped)).2.2.2.2 hAlW32
  have hOldValEq : BitVec.ofInt 32 iLd = oldVal := by
    rw [lsuLoadFormat_spec oldVal (addr.extractLsb' 0 2) 2#3 (Or.inr (Or.inr (Or.inl rfl)))
      (by simp [rv32IsMisalignedSpec, hVaLo2])] at hFmtEq
    simpa [rv32LoadFormatSpec, BitVec.signExtend_eq] using hFmtEq.symm
  have hStoreEq : Mem.storeInt ms.mach.data.dmem addr 4 newVal.toInt =
      applyMaskedWord32 ms.mach.data.dmem addr newVal 0xF#4 := by
    have h2 := ((lsu_store_eq_kraken ms.mach.data.dmem addr newVal
      (by rw [hWaEq, hMapped]; rfl)).2.2 hAlW32).2
    rw [lsuStoreAlign_spec, lsuByteMask_spec, hVaLo2, hWaEq] at h2
    simpa [rv32StoreAlignSpec, rv32ByteMaskSpec, BitVec.setWidth_eq] using h2.symm
  let mach' : MachineState 32 :=
    ⟨{ regs := ms.mach.data.regs.set rd oldVal,
       dmem := applyMaskedWord32 ms.mach.data.dmem addr newVal 0xF#4,
       csrs := { ms.mach.data.csrs with mip := env.extMip ms.tick } },
     Int64.ofBitVec ((pc + 4#32).zeroExtend 64)⟩
  refine ⟨{ mach := mach', mmioLog := ms.mmioLog, tick := ms.tick + 1 }, ?_, rfl, rfl,
    regsAgree32_set' hRegs rd oldVal, memAgrees32_applyMaskedWord32_full hMem addr newVal, rfl, rfl⟩
  refine mmioByteStep_of_fetch32_exact hM2Img hPcEq hAl2 hLo h4 hImgW hDec ?_
  unfold execDecoded Instr.interp; dsimp only [Config.rv32imacM, Config.bits, Xlen.bits]
  letI : Kraken.Labels := ⟨fun _ => none⟩
  dsimp only [Operation.interp, MachineData.load, MachineData.store, MachineData.setReg,
    withExtMip, MemWidth.bytes]
  simp only [hRegs rs1, hRegs rs2, hAlW32, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    all_require_read, all_require_write, hLoadInt, hOldValEq, BitVec.setWidth_eq,
    BitVec.signExtend_eq, hStoreEq, hPcEq, pc64_setWidth32, Kraken.Effects.All, mach', newVal, addr]
/-! ## 4. Pure RV32IM M2-Step Delegation Helper (`bao1x_rv32im_m2_refines_mmioStep`) -/
private theorem pcInImage_of_range {baseAddr pc : BitVec 32} {sz : Nat} {pc64 : Int64}
    (hM2 : InM2Aperture baseAddr sz) (hRange : AddrInRange baseAddr sz pc)
    (hPc : pc64 = Int64.ofBitVec (pc.zeroExtend 64)) : pcInImage baseAddr sz pc64 := by
  unfold pcInImage; rw [hPc, pc64_toNat]; have := hM2.no_wrap; exact ⟨by omega, hRange.1, hRange.2⟩
private theorem opInterp_rv32im_preserves_csrs [Kraken.Labels] (op : Operation) (p : Std.Rco Int64)
    (s : MachineData 32) (next : MachineData 32 → Effects 32)
    (jmp : Int64 → MachineData 32 → Effects 32) (P : MachineState 32 → Prop)
    (hNext : ∀ s', s'.csrs = s.csrs → (next s').All P →
      (next s').All (fun st => P st ∧ st.data.csrs = s.csrs))
    (hJmp : ∀ a s', s'.csrs = s.csrs → (jmp a s').All P →
      (jmp a s').All (fun st => P st ∧ st.data.csrs = s.csrs))
    (hAll : (Operation.interp .rv32im op p s next jmp).All P) :
    (Operation.interp .rv32im op p s next jmp).All (fun st => P st ∧ st.data.csrs = s.csrs) := by
  let Q := fun st : MachineState 32 => P st ∧ st.data.csrs = s.csrs
  have hLoad : ∀ (addr : BitVec 32) (mw : MemWidth) (ret : mw.type → MachineData 32 → Effects 32),
      (∀ v, (ret v s).All P → (ret v s).All Q) → (s.load addr mw ret).All P →
      (s.load addr mw ret).All Q := fun addr mw ret hR hA =>
    all_ite_branch False.elim (fun h => by
      simp only [all_require_read] at h ⊢
      cases hL : Mem.loadInt s.dmem addr mw.bytes with
      | none => rw [hL] at h; exact False.elim h | some _ => rw [hL] at h; exact hR _ h) hA
  have hStore : ∀ (addr : BitVec 32) {mw : MemWidth} (v : mw.type)
      (ret : MachineData 32 → Effects 32),
      (∀ s', s'.csrs = s.csrs → (ret s').All P → (ret s').All Q) → (s.store addr v ret).All P →
      (s.store addr v ret).All Q := fun addr _ _ ret hR hA =>
    all_ite_branch False.elim (fun h => by
      simp only [all_require_write] at h ⊢
      cases hL : Mem.loadInt s.dmem addr _ with
      | none => rw [hL] at h; exact False.elim h | some _ => rw [hL] at h; exact hR _ rfl h) hA
  match op, hAll with
  | .LUI .., h | .AUIPC .., h | .ADDI .., h | .SLTI .., h | .SLTIU .., h | .XORI .., h
  | .ORI .., h | .ANDI .., h | .ADD .., h | .SUB .., h | .SLL .., h | .SLT .., h | .SLTU .., h
  | .XOR .., h | .SRL .., h | .SRA .., h | .OR .., h | .AND .., h | .MUL .., h | .MULH .., h
  | .MULHSU .., h | .MULHU .., h | .DIV .., h | .DIVU .., h | .REM .., h | .REMU .., h
  | .FENCE .., h | .FENCE_I, h => exact hNext _ rfl h
  | .SLLI _ _ sh, h | .SRLI _ _ sh, h | .SRAI _ _ sh, h =>
    dsimp only [Operation.interp, MachineData.setReg] at h ⊢
    cases hSh : decide (sh < 32) <;> simp only [hSh] at h ⊢; · exact False.elim h
    · exact hNext _ rfl h
  | .JAL .., h => exact hJmp _ _ rfl h
  | .JALR .., h =>
    dsimp only [Operation.interp, MachineData.setReg] at h ⊢
    exact all_ite_branch False.elim (hJmp _ _ rfl) h
  | .BEQ .., h | .BNE .., h | .BLT .., h | .BGE .., h | .BLTU .., h | .BGEU .., h =>
    dsimp only [Operation.interp] at h ⊢; exact all_ite_branch (hJmp _ _ rfl) (hNext _ rfl) h
  | .LB .., h | .LH .., h | .LW .., h | .LBU .., h | .LHU .., h =>
    dsimp only [Operation.interp] at h ⊢; exact hLoad _ _ _ (fun _ x => hNext _ rfl x) h
  | .SB .., h | .SH .., h | .SW .., h =>
    dsimp only [Operation.interp] at h ⊢; exact hStore _ _ _ (fun _ hC x => hNext _ hC x) h
  | .LD .., h | .LWU .., h | .SD .., h | .ADDIW .., h | .SLLIW .., h | .SRLIW .., h
  | .SRAIW .., h | .ADDW .., h | .SUBW .., h | .SLLW .., h | .SRLW .., h | .SRAW .., h
  | .MULW .., h | .DIVW .., h | .DIVUW .., h | .REMW .., h | .REMUW .., h | .ECALL, h
  | .EBREAK, h | .LR_W .., h | .SC_W .., h | .AMO_W .., h | .CSRRW .., h | .CSRRS .., h
  | .CSRRC .., h | .CSRRWI .., h | .CSRRSI .., h | .CSRRCI .., h | .MRET, h | .WFI, h
  | .CFLUSH_D_L1, h => exact False.elim h
private theorem byteStep1_rv32im_lift_mmio (img : ByteArray) (baseAddr : BitVec 32)
    (env : MmioEnv 32) (ms : MmioState 32) (hIn : pcInImage baseAddr img.size ms.mach.pc)
    (hSafe : byteStep1 .rv32im img baseAddr (withExtMip env ms) (fun _ => True)) :
    ∃ ks0, byteStep1 .rv32im img baseAddr (withExtMip env ms) (fun s => s = ks0) ∧
      MmioByteStep .rv32imacM img baseAddr env ms
        { mach := ks0, mmioLog := ms.mmioLog, tick := ms.tick + 1 } ∧
      ks0.data.csrs = (withExtMip env ms).data.csrs := by
  let stIn := withExtMip env ms
  have hCsrSafe : byteStep1 .rv32im img baseAddr stIn (fun s => s.data.csrs = stIn.data.csrs) := by
    refine effects_all_mono (P := fun st' => True ∧ st'.data.csrs = stIn.data.csrs)
      (fun _ h' => h'.2) ?_
    unfold byteStep1 at hSafe; unfold stepB at hSafe ⊢
    simp only [Config.rv32im, Config.bits, Config.ialign, Xlen.bits, stIn, withExtMip, hIn,
      Bool.false_eq_true, ↓reduceIte] at hSafe ⊢
    generalize ms.mach.pc.toUInt64.toNat - baseAddr.toNat = off at hSafe ⊢
    refine all_ite_false False.elim hSafe fun _ h => all_ite_false False.elim h fun _ h =>
      all_ite_false False.elim h fun _ h => all_ite_false False.elim h fun _ h => ?_
    cases hdec : decode32 .RV32 (readU32LE img off) with
    | none => rw [hdec] at h; exact False.elim h
    | some ins =>
      rw [hdec] at h; dsimp only [execDecoded, Instr.interp] at h ⊢
      letI : Kraken.Labels := ⟨fun _ => none⟩
      exact opInterp_rv32im_preserves_csrs ins.op _ stIn.data _ _ (fun _ => True)
        (fun _ hC x => ⟨x, hC⟩) (fun _ _ hC x => all_ite_false False.elim x (fun _ y => ⟨y, hC⟩)) h
  have hDet1 := CT.stepB_deterministic .rv32im img baseAddr stIn
  obtain ⟨ks0, hEval0, hCsr0⟩ := (CT.effects_all_iff_eval_of_deterministic _ hDet1 _).mp hCsrSafe
  have hExact1 : byteStep1 .rv32im img baseAddr stIn (fun s => s = ks0) :=
    (CT.effects_all_iff_eval_of_deterministic _ hDet1 _).mpr ⟨ks0, hEval0, rfl⟩
  obtain ⟨ksM, hMmioEq, hEqM⟩ := evalEffectsMmio_of_all Config.rv32imacM.priv env stIn ms.tick
    ms.mmioLog (unalignedCauseOfStep .rv32imacM img baseAddr stIn.pc)
    (byteStep1_mono_config rv32im_sub_rv32imacM hExact1)
    (CT.stepB_deterministic .rv32imacM img baseAddr stIn)
  subst hEqM; exact ⟨ksM, hExact1, ⟨hIn, by dsimp only; rw [hMmioEq]⟩, hCsr0⟩
/-- **Headline 4 (M3 Bare-RV32IM `ialign = 4` M2 Delegation to `MmioByteStep .rv32imacM`):** lifts
M3's `instExec_refines_kraken_byteStep1` (`Config.rv32im`, 4-byte aligned, no RVC) via
`byteStep1_mono_config` + `evalEffectsMmio_of_all`. -/
public theorem bao1x_rv32im_m2_refines_mmioStep (img : ByteArray) (baseAddr pc inst : BitVec 32)
    (codeMem : PhysMem) (regs0 : Fin 32 → BitVec 32) (mem0 : PhysMem) (rd : Fin 32)
    (wbData nextPc : BitVec 32) (mem' : PhysMem) (env : MmioEnv 32) (ms : MmioState 32)
    (hImg : PhysMemHasBytes codeMem baseAddr img) (hM2 : InM2Aperture baseAddr img.size)
    (hFetch : codeMem.readWord32 pc = inst) (hRange : AddrInRange baseAddr img.size pc)
    (hAligned : pc.toNat % 4 = 0)
    (hExec : InstExecMatchesDatapath pc inst regs0 mem0 rd wbData nextPc mem')
    (hRegs : regsAgree32 regs0 ms.mach.data.regs) (hMem : memAgrees32 mem0 ms.mach.data.dmem)
    (hPc : ms.mach.pc = Int64.ofBitVec (pc.zeroExtend 64))
    (hSafe : Kraken.RISCV.byteStep1 .rv32im img baseAddr (withExtMip env ms) (fun _ => True)) :
    ∃ ms', Kraken.RISCV.MmioByteStep .rv32imacM img baseAddr env ms ms' ∧
      ms'.mmioLog = ms.mmioLog ∧ ms'.tick = ms.tick + 1 ∧
      regsAgree32 (regFileWrite regs0 rd wbData) ms'.mach.data.regs ∧
      memAgrees32 mem' ms'.mach.data.dmem ∧
      ms'.mach.data.csrs = { ms.mach.data.csrs with mip := env.extMip ms.tick } ∧
      ms'.mach.pc = Int64.ofBitVec (nextPc.zeroExtend 64) := by
  obtain ⟨ks0, hExact1, hMmio, hCsr0⟩ :=
    byteStep1_rv32im_lift_mmio img baseAddr env ms (pcInImage_of_range hM2 hRange hPc) hSafe
  obtain ⟨ks1, hEq1, hRegs', hMem', hPc'⟩ := instExec_refines_kraken_byteStep1 img baseAddr pc inst
    codeMem regs0 mem0 rd wbData nextPc mem' (withExtMip env ms) (fun s => s = ks0) hImg hM2 hFetch
    hRange hAligned hExec hRegs hMem hPc hExact1
  subst hEq1; exact ⟨{ mach := ks1, mmioLog := ms.mmioLog, tick := ms.tick + 1 },
    hMmio, rfl, rfl, hRegs', hMem', hCsr0, hPc'⟩
/-- **Live `CoreBusStep` RV32IM Commit Delegation:** lifts M3's `coreBusStep_commit_refines_kraken`
into `MmioByteStep .rv32imacM` preserving `Bao1xKrakenRel`, `mmioLog`, and `csrs`. -/
public theorem coreBusStep_rv32im_m2_refines_mmioStep (img : ByteArray) (baseAddr : BitVec 32)
    (s s' : CoreBridge.CoreWithRams) (busEnv busEnv' : Bao1xBusEnvState)
    (inp : Core.CpuAclkIn.interp) (g g' : PipeGhost) (mEnv : MmioEnv 32) (ms : MmioState 32)
    (hM2 : InM2Aperture baseAddr img.size) (hInv : PipeGhostInv img baseAddr s busEnv g)
    (hInv' : PipeGhostInv img baseAddr s' busEnv' g') (hStep : CoreBusStep s busEnv inp s' busEnv')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hCommit : qget((coreWbCommit s.1) .fire) = 1#1)
    (hDecNoExc : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      IsBareMModeRv32imInst qget((icDecode (cpuICache s.1)) .fetchData))
    (hHadExc' : qget((cpuCsrTrap s'.1) .micro.excPipe.hadException) = 0#1)
    (hExcValids' : qget((cpuCsrTrap s'.1) .micro.excPipe.excValids) = 0#4)
    (hRange : AddrInRange baseAddr img.size (absPc s.1)) (hRel : Bao1xKrakenRel s busEnv g ms.mach)
    (hSafe : Kraken.RISCV.byteStep1 .rv32im img baseAddr (withExtMip mEnv ms) (fun _ => True)) :
    ∃ ms', Kraken.RISCV.MmioByteStep .rv32imacM img baseAddr mEnv ms ms' ∧
      ms'.mmioLog = ms.mmioLog ∧ ms'.tick = ms.tick + 1 ∧
      ms'.mach.data.csrs = { ms.mach.data.csrs with mip := mEnv.extMip ms.tick } ∧
      Bao1xKrakenRel s' busEnv' g' ms'.mach := by
  obtain ⟨ks0, hExact1, hMmio, hCsr0⟩ :=
    byteStep1_rv32im_lift_mmio img baseAddr mEnv ms (pcInImage_of_range hM2 hRange hRel.pcEq) hSafe
  obtain ⟨ks1, hEq1, hRel'⟩ := coreBusStep_commit_refines_kraken_byteStep1 img baseAddr s s'
    busEnv busEnv' inp g g' (withExtMip mEnv ms) (fun x => x = ks0) hM2 hInv hInv' hStep hNoRst
    hDbgIdle hCommit hDecNoExc hHadExc' hExcValids' hRange
    { regsEq := hRel.regsEq, memEq := hRel.memEq, pcEq := hRel.pcEq, x0Zero := hRel.x0Zero } hExact1
  subst hEq1; exact ⟨{ mach := ks1, mmioLog := ms.mmioLog, tick := ms.tick + 1 },
    hMmio, rfl, rfl, hCsr0, hRel'⟩
/-! ## 5. Axiom Hygiene Audit (`<= std3`) -/
/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_rvc_fetch_refines_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1x_rvc_fetch_refines_kraken
/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_rv32_jalr_datapath_eq_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1x_rv32_jalr_datapath_eq_kraken
/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_rvc_spanning32_stitch'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1x_rvc_spanning32_stitch
/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_cacheFlush_refines_kraken_nop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1x_cacheFlush_refines_kraken_nop
/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_amoM2_refines_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1x_amoM2_refines_kraken
/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_rv32im_m2_refines_mmioStep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1x_rv32im_m2_refines_mmioStep
/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.coreBusStep_rv32im_m2_refines_mmioStep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coreBusStep_rv32im_m2_refines_mmioStep
end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
