/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.CoreSubrNttFull
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Complete End-to-End Forward `.L_ntt_poly_a` Proof (`MlKem3Prod.CoreSubrNttExec`)

Composes `CoreSubrNttFull`'s verified pre-bias, radix-8 step, and Pass 3 loops into the
complete pure `CoreIoExec` theorem `ntt_poly_a_exec` (`0x2e8..0x436 + subrOff → ra`) and
instantiates `c1_ntt_poly_a_exec` (Core 1) and `c2_ntt_poly_a_exec` (Core 2).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

private theorem evalBioBlockSafe_cons_rw {cid : CoreId} {minStore pc sz : Nat} {op : Operation}
    {rest : List (Nat × Operation × Nat)} {c₀ c₁ c₂ : BioCoreState}
    {sh₀ sh₁ sh₂ : BioSharedState}
    (hpc : c₀.pc = BitVec.ofNat 32 pc)
    (h1 : evalBioOpSafe cid minStore op sz { c₀ with pc := BitVec.ofNat 32 pc } sh₀ =
      some (c₁, sh₁))
    (h2 : evalBioBlockSafe cid minStore rest c₁ sh₁ = some (c₂, sh₂)) :
    evalBioBlockSafe cid minStore ((pc, op, sz) :: rest) c₀ sh₀ = some (c₂, sh₂) := by
  have heq : { c₀ with pc := BitVec.ofNat 32 pc } = c₀ := by cases c₀; simp_all
  rw [heq] at h1
  exact evalBioBlockSafe_cons hpc h1 h2

private theorem bv32_shift_add {off : Nat} (hoff : off % 2 = 0) (hlt : off < 0x100)
    (a sz : Nat) (ha : a < 0x450 ∧ a % 2 = 0 ∧ sz < 64 ∧ sz % 2 = 0) :
    (BitVec.ofNat 32 (a + off) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 ((a + sz) + off) :=
  bv32_shift_pc_add a off sz ha.2.1 hoff ha.2.2.2 (by omega)

private theorem roBase_add {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    (a b : Nat) (_hab : a + b < 400) :
    cfg.roBase + BitVec.ofNat 32 a + BitVec.ofNat 32 b =
      cfg.roBase + BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := hok.roBaseEq; have h2 := hok.maxBytesEq; have h3 := hok.imemLenLt
  unfold imemWordsOfImage at h3
  rw [List.length_append, packHalfwordsToWords32_length] at h3
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

local macro "bio_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    apply evalBioBlockSafe_cons_rw
    · first | rfl | assumption
    · conv =>
        lhs
        dsimp only [evalBioOpSafe, evalBioOp]
        try simp (disch := decide) only [
          bioGetReg, bioSetReg, Reg.toNat, BioRegs.get, BioRegs.set, reduceCtorEq,
          ↓reduceIte, BitVec.add_zero, BitVec.zero_add,
          $ts,*, Int64.toBitVec_ofNat, BitVec.reduceSetWidth,
          Nat.reduceAdd, Nat.reduceLT, Nat.reduceMod]
      try rfl))

local macro "bio_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    repeat bio_step [$ts,*]
    try exact evalBioBlockSafe_nil _ _ _ _))

@[expose] public section

/-! ## 1. Static Check Bundle for `.L_ntt_poly_a` -/

def nttProOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x2e8 + o, .SW .x1 ⟨.x2, .int64 24⟩, 2), (0x2ea + o, .SW .x8 ⟨.x2, .int64 56⟩, 2),
   (0x2ec + o, .SW .x4 ⟨.x2, .int64 48⟩, 2), (0x2ee + o, .ADDI .x10 .x2 (.int64 64), 2),
   (0x2f0 + o, .ADDI .x11 .x10 (.int64 256), 4), (0x2f4 + o, .LW .x27 ⟨.x8, .int64 28⟩, 4)]

noncomputable def nttP1SetupOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x304 + o, .ADDI .x12 .x8 (.int64 50), 4), (0x308 + o, .ADDI .x11 .x9 (.int64 0), 4),
   (0x30c + o, .SW .x12 ⟨.x2, .int64 32⟩, 2), (0x30e + o, .ADDI .x12 .x12 (.int64 2), 2),
   (0x310 + o, .SW .x12 ⟨.x2, .int64 36⟩, 2), (0x312 + o, .ADDI .x12 .x12 (.int64 4), 2),
   (0x314 + o, .SW .x12 ⟨.x2, .int64 40⟩, 2), (0x316 + o, .ADDI .x10 .x2 (.int64 64), 2),
   (0x318 + o, .ADDI .x12 .x10 (.int64 64), 4), (0x31c + o, .SW .x12 ⟨.x2, .int64 44⟩, 4)]

noncomputable def nttP2SetupOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x364 + o, .LW .x8 ⟨.x2, .int64 56⟩, 4), (0x368 + o, .ADDI .x12 .x8 (.int64 64), 4),
   (0x36c + o, .ADDI .x10 .x2 (.int64 64), 2), (0x36e + o, .SW .x12 ⟨.x2, .int64 32⟩, 2),
   (0x370 + o, .ADDI .x12 .x8 (.int64 80), 4), (0x374 + o, .SW .x12 ⟨.x2, .int64 36⟩, 4),
   (0x378 + o, .ADDI .x12 .x8 (.int64 112), 4), (0x37c + o, .SW .x12 ⟨.x2, .int64 40⟩, 4)]

noncomputable def nttP2HeadOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x380 + o, .ADDI .x8 .x10 (.int64 8), 4), (0x384 + o, .SW .x8 ⟨.x2, .int64 44⟩, 4)]

noncomputable def nttP2TailOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x3c4 + o, .ADDI .x10 .x10 (.int64 56), 4),
   (0x3c8 + o, .LW .x8 ⟨.x2, .int64 32⟩, 2), (0x3ca + o, .ADDI .x8 .x8 (.int64 2), 2),
     (0x3cc + o, .SW .x8 ⟨.x2, .int64 32⟩, 2),
   (0x3ce + o, .LW .x8 ⟨.x2, .int64 36⟩, 2), (0x3d0 + o, .ADDI .x8 .x8 (.int64 4), 2),
     (0x3d2 + o, .SW .x8 ⟨.x2, .int64 36⟩, 2),
   (0x3d4 + o, .LW .x8 ⟨.x2, .int64 40⟩, 2), (0x3d6 + o, .ADDI .x8 .x8 (.int64 8), 2),
     (0x3d8 + o, .SW .x8 ⟨.x2, .int64 40⟩, 2),
   (0x3da + o, .ADDI .x8 .x2 (.int64 576), 2), (0x3dc + o, .BNE .x10 .x8 (.int64 (-92)), 4)]

noncomputable def nttP3SetupOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x3e0 + o, .LW .x8 ⟨.x2, .int64 56⟩, 2), (0x3e2 + o, .ADDI .x10 .x2 (.int64 64), 2),
   (0x3e4 + o, .ADDI .x4 .x8 (.int64 176), 4), (0x3e8 + o, .ADDI .x5 .x2 (.int64 576), 4)]

noncomputable def nttEpiOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x42c + o, .LW .x8 ⟨.x2, .int64 56⟩, 4), (0x430 + o, .LW .x4 ⟨.x2, .int64 48⟩, 2),
   (0x432 + o, .ADD .x9 .x0 .x11, 2), (0x434 + o, .LW .x1 ⟨.x2, .int64 24⟩, 2),
   (0x436 + o, .JALR .x0 .x1 (.int64 0), 2)]

/-- Bundled static instruction decode check for `.L_radix8_ct` + `.L_ntt_poly_a`. -/
def nttFullStaticOk (cfg : MlKemCoreCfg) : Prop :=
  let hws := imgHwChunks cfg.img; let m := cfg.maxBytes; let o := cfg.subrOff
  checkBioBlock hws m (swarPlOps o) = true ∧
  checkBioBlock hws m [(0x1fc + o, .SW .x1 ⟨.x2, .int64 28⟩, 2),
    (0x1fe + o, .LW .x4 ⟨.x2, .int64 32⟩, 2)] = true ∧
  (checkBioBlock hws m [(0x200 + o, .LHU .x27 ⟨.x4, .int64 0⟩, 4),
    (0x204 + o, .LW .x8 ⟨.x2, .int64 48⟩, 4), (0x208 + o, .MUL .x27 .x27 .x8, 4)] = true ∧
   checkBioBlock hws m [(0x23c + o, .LHU .x27 ⟨.x4, .int64 0⟩, 4),
     (0x240 + o, .LW .x8 ⟨.x2, .int64 48⟩, 4), (0x244 + o, .MUL .x27 .x27 .x8, 4)] = true ∧
   checkBioBlock hws m [(0x260 + o, .LHU .x27 ⟨.x4, .int64 2⟩, 4),
     (0x264 + o, .LW .x8 ⟨.x2, .int64 48⟩, 4), (0x268 + o, .MUL .x27 .x27 .x8, 4)] = true ∧
   checkBioBlock hws m [(0x284 + o, .LHU .x27 ⟨.x4, .int64 0⟩, 4),
     (0x288 + o, .LW .x8 ⟨.x2, .int64 48⟩, 4), (0x28c + o, .MUL .x27 .x27 .x8, 4)] = true ∧
   checkBioBlock hws m [(0x29c + o, .LHU .x27 ⟨.x4, .int64 2⟩, 4),
     (0x2a0 + o, .LW .x8 ⟨.x2, .int64 48⟩, 4), (0x2a4 + o, .MUL .x27 .x27 .x8, 4)] = true ∧
   checkBioBlock hws m [(0x2b4 + o, .LHU .x27 ⟨.x4, .int64 4⟩, 4),
     (0x2b8 + o, .LW .x8 ⟨.x2, .int64 48⟩, 4), (0x2bc + o, .MUL .x27 .x27 .x8, 4)] = true ∧
   checkBioBlock hws m [(0x2cc + o, .LHU .x27 ⟨.x4, .int64 6⟩, 4),
     (0x2d0 + o, .LW .x8 ⟨.x2, .int64 48⟩, 4), (0x2d4 + o, .MUL .x27 .x27 .x8, 4)] = true) ∧
  (checkBioBlock hws m [(0x20c + o, .ADD .x9 .x0 .x5, 2), (0x20e + o, .JAL .x1 (.int64 (-50)), 2)] =
    true ∧
   checkBioBlock hws m [(0x210 + o, .SUB .x5 .x12 .x8, 4), (0x214 + o, .ADD .x12 .x12 .x8, 4)] =
     true ∧
   checkBioBlock hws m [(0x218 + o, .ADD .x9 .x0 .x6, 2), (0x21a + o, .JAL .x1 (.int64 (-62)), 2)] =
     true ∧
   checkBioBlock hws m [(0x21c + o, .SUB .x6 .x13 .x8, 4), (0x220 + o, .ADDI .x9 .x7 (.int64 0), 4),
     (0x224 + o, .ADD .x13 .x13 .x8, 2), (0x226 + o, .JAL .x1 (.int64 (-74)), 2)] = true ∧
   checkBioBlock hws m [(0x228 + o, .SUB .x7 .x14 .x8, 4),
     (0x22c + o, .ADDI .x9 .x26 (.int64 0), 4), (0x230 + o, .ADD .x14 .x14 .x8, 2),
       (0x232 + o, .JAL .x1 (.int64 (-86)), 2)] = true ∧
   checkBioBlock hws m [(0x234 + o, .SUB .x26 .x15 .x8, 4),
     (0x238 + o, .LW .x4 ⟨.x2, .int64 36⟩, 2), (0x23a + o, .ADD .x15 .x15 .x8, 2)] = true) ∧
  (checkBioBlock hws m [(0x248 + o, .ADD .x9 .x0 .x14, 2),
    (0x24a + o, .JAL .x1 (.int64 (-110)), 2)] = true ∧
   checkBioBlock hws m [(0x24c + o, .SUB .x14 .x12 .x8, 4), (0x250 + o, .ADD .x12 .x12 .x8, 4)] =
     true ∧
   checkBioBlock hws m [(0x254 + o, .ADD .x9 .x0 .x15, 2),
     (0x256 + o, .JAL .x1 (.int64 (-122)), 2)] = true ∧
   checkBioBlock hws m [(0x258 + o, .SUB .x15 .x13 .x8, 4), (0x25c + o, .ADD .x13 .x13 .x8, 4)] =
     true ∧
   checkBioBlock hws m [(0x26c + o, .ADD .x9 .x0 .x7, 2),
     (0x26e + o, .JAL .x1 (.int64 (-146)), 2)] = true ∧
   checkBioBlock hws m [(0x270 + o, .SUB .x7 .x5 .x8, 4), (0x274 + o, .ADD .x5 .x5 .x8, 4)] = true ∧
   checkBioBlock hws m [(0x278 + o, .ADD .x9 .x0 .x26, 2),
     (0x27a + o, .JAL .x1 (.int64 (-158)), 2)] = true ∧
   checkBioBlock hws m [(0x27c + o, .SUB .x26 .x6 .x8, 4), (0x280 + o, .LW .x4 ⟨.x2, .int64 40⟩, 2),
     (0x282 + o, .ADD .x6 .x6 .x8, 2)] = true) ∧
  (checkBioBlock hws m [(0x290 + o, .ADD .x9 .x0 .x13, 2),
    (0x292 + o, .JAL .x1 (.int64 (-182)), 2)] = true ∧
   checkBioBlock hws m [(0x294 + o, .SUB .x13 .x12 .x8, 4), (0x298 + o, .ADD .x12 .x12 .x8, 4)] =
     true ∧
   checkBioBlock hws m [(0x2a8 + o, .ADD .x9 .x0 .x15, 2),
     (0x2aa + o, .JAL .x1 (.int64 (-206)), 2)] = true ∧
   checkBioBlock hws m [(0x2ac + o, .SUB .x15 .x14 .x8, 4), (0x2b0 + o, .ADD .x14 .x14 .x8, 4)] =
     true ∧
   checkBioBlock hws m [(0x2c0 + o, .ADD .x9 .x0 .x6, 2),
     (0x2c2 + o, .JAL .x1 (.int64 (-230)), 2)] = true ∧
   checkBioBlock hws m [(0x2c4 + o, .SUB .x6 .x5 .x8, 4), (0x2c8 + o, .ADD .x5 .x5 .x8, 4)] = true ∧
   checkBioBlock hws m [(0x2d8 + o, .ADD .x9 .x0 .x26, 2),
     (0x2da + o, .JAL .x1 (.int64 (-254)), 2)] = true ∧
   checkBioBlock hws m [(0x2dc + o, .SUB .x26 .x7 .x8, 4), (0x2e0 + o, .ADD .x7 .x7 .x8, 4)] =
     true) ∧
  checkBioBlock hws m [(0x2e4 + o, .LW .x1 ⟨.x2, .int64 28⟩, 2),
    (0x2e6 + o, .JALR .x0 .x1 (.int64 0), 2)] = true ∧
  -- Prologue & prebias
  checkBioBlock hws m (nttProOps o) = true ∧
  checkBioBlock hws m (nttPrebiasOps o) = true ∧
  -- Pass 1 setup + body
  checkBioBlock hws m (nttP1SetupOps o) = true ∧
  (checkBioBlock hws m
    [(0x320 + o, .LW .x12 ⟨.x10, .int64 0⟩, 2), (0x322 + o, .LW .x13 ⟨.x10, .int64 64⟩, 2),
     (0x324 + o, .LW .x14 ⟨.x10, .int64 128⟩, 4), (0x328 + o, .LW .x15 ⟨.x10, .int64 192⟩, 4),
     (0x32c + o, .LW .x5 ⟨.x10, .int64 256⟩, 4), (0x330 + o, .LW .x6 ⟨.x10, .int64 320⟩, 4),
     (0x334 + o, .LW .x7 ⟨.x10, .int64 384⟩, 4), (0x338 + o, .LW .x26 ⟨.x10, .int64 448⟩, 4),
     (0x33c + o, .JAL .x1 (.int64 (-320)), 4)] = true ∧
   checkBioBlock hws m
    [(0x340 + o, .SW .x12 ⟨.x10, .int64 0⟩, 2), (0x342 + o, .SW .x13 ⟨.x10, .int64 64⟩, 2),
     (0x344 + o, .SW .x14 ⟨.x10, .int64 128⟩, 4), (0x348 + o, .SW .x15 ⟨.x10, .int64 192⟩, 4),
     (0x34c + o, .SW .x5 ⟨.x10, .int64 256⟩, 4), (0x350 + o, .SW .x6 ⟨.x10, .int64 320⟩, 4),
     (0x354 + o, .SW .x7 ⟨.x10, .int64 384⟩, 4), (0x358 + o, .SW .x26 ⟨.x10, .int64 448⟩, 4),
     (0x35c + o, .ADDI .x10 .x10 (.int64 4), 2), (0x35e + o, .LW .x8 ⟨.x2, .int64 44⟩, 2),
     (0x360 + o, .BNE .x10 .x8 (.int64 (-64)), 4)] = true) ∧
  -- Pass 2 setup + outer + inner
  checkBioBlock hws m (nttP2SetupOps o) = true ∧
  checkBioBlock hws m (nttP2HeadOps o) = true ∧
  (checkBioBlock hws m
    [(0x388 + o, .LW .x12 ⟨.x10, .int64 0⟩, 2), (0x38a + o, .LW .x13 ⟨.x10, .int64 8⟩, 2),
     (0x38c + o, .LW .x14 ⟨.x10, .int64 16⟩, 2), (0x38e + o, .LW .x15 ⟨.x10, .int64 24⟩, 2),
     (0x390 + o, .LW .x5 ⟨.x10, .int64 32⟩, 4), (0x394 + o, .LW .x6 ⟨.x10, .int64 40⟩, 4),
     (0x398 + o, .LW .x7 ⟨.x10, .int64 48⟩, 4), (0x39c + o, .LW .x26 ⟨.x10, .int64 56⟩, 4),
     (0x3a0 + o, .JAL .x1 (.int64 (-420)), 4)] = true ∧
   checkBioBlock hws m
    [(0x3a4 + o, .SW .x12 ⟨.x10, .int64 0⟩, 2), (0x3a6 + o, .SW .x13 ⟨.x10, .int64 8⟩, 2),
     (0x3a8 + o, .SW .x14 ⟨.x10, .int64 16⟩, 2), (0x3aa + o, .SW .x15 ⟨.x10, .int64 24⟩, 2),
     (0x3ac + o, .SW .x5 ⟨.x10, .int64 32⟩, 4), (0x3b0 + o, .SW .x6 ⟨.x10, .int64 40⟩, 4),
     (0x3b4 + o, .SW .x7 ⟨.x10, .int64 48⟩, 4), (0x3b8 + o, .SW .x26 ⟨.x10, .int64 56⟩, 4),
     (0x3bc + o, .ADDI .x10 .x10 (.int64 4), 2), (0x3be + o, .LW .x8 ⟨.x2, .int64 44⟩, 2),
     (0x3c0 + o, .BNE .x10 .x8 (.int64 (-56)), 4)] = true) ∧
  checkBioBlock hws m (nttP2TailOps o) = true ∧
  -- Pass 3 setup + body + epilogue
  checkBioBlock hws m (nttP3SetupOps o) = true ∧
  checkBioBlock hws m (nttPass3HeadOps o) = true ∧
  checkBioBlock hws m [(0x3f0 + o, .LHU .x27 ⟨.x4, .int64 0⟩, 4),
    (0x3f4 + o, .LW .x8 ⟨.x2, .int64 48⟩, 4), (0x3f8 + o, .MUL .x27 .x27 .x8, 4)] = true ∧
  checkBioBlock hws m (nttPass3BodyOps o) = true ∧
  checkBioBlock hws m (nttEpiOps o) = true

theorem c1_nttFullStaticOk : nttFullStaticOk c1Cfg := by
  unfold nttFullStaticOk
  repeat (first | refine And.intro ?_ ?_ | decide)

theorem c2_nttFullStaticOk : nttFullStaticOk c2Cfg := by
  unfold nttFullStaticOk
  repeat (first | refine And.intro ?_ ?_ | decide)

/-! ## 2. Complete End-to-End Pure `CoreIoExec` for `.L_ntt_poly_a` -/

private theorem ntt_pass1_loop_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {vecBuf : List (BitVec 32)} (hoffLt : cfg.subrOff < 0x100)
    (hStatic : nttFullStaticOk cfg) :
    ∀ (j : Nat) (_hj : j ≤ 16) (cJ : BioCoreState) (shJ : BioSharedState)
      (curPA : List (BitVec 32)),
      cJ.pc = BitVec.ofNat 32 (0x320 + cfg.subrOff) →
      cJ.trapped = false → cJ.pendingWb = none →
      cJ.regs.X2 = spInit → cJ.regs.X3 = BitVec.ofNat 32 mlkemQ →
      cJ.regs.X10 = polyABase + BitVec.ofNat 32 (4 * j) → cJ.regs.X11 = mlkemMask16Bv →
      bioReadWord32 cfg.cid shJ (spInit + 32#32) = cfg.roBase + 50#32 →
      bioReadWord32 cfg.cid shJ (spInit + 36#32) = cfg.roBase + 52#32 →
      bioReadWord32 cfg.cid shJ (spInit + 40#32) = cfg.roBase + 56#32 →
      bioReadWord32 cfg.cid shJ (spInit + 44#32) = polyABase + 64#32 →
      bioReadWord32 cfg.cid shJ (spInit + 48#32) = mlkemQInv32Bv →
      ImemMatchesImage (shJ.imems.get cfg.cid) cfg.img → curPA.length = 128 →
      readBioWords cfg.cid shJ polyABase 128 = curPA →
      readBioWords cfg.cid shJ vecBufBase 128 = vecBuf →
      ∃ (cE : BioCoreState) (shE : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
        (∀ clks, clks.length = nSteps → CoreIoExec cfg.cid cJ shJ clks cE shE [] pcs) ∧
        (j < 16 → cE.pc = BitVec.ofNat 32 (0x364 + cfg.subrOff)) ∧
        cE.trapped = false ∧ cE.pendingWb = none ∧
        cE.regs.X2 = spInit ∧ cE.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
        cE.regs.X11 = mlkemMask16Bv ∧
        ImemMatchesImage (shE.imems.get cfg.cid) cfg.img ∧
        (∀ so : Nat, so < 64 → so % 4 = 0 → so ≠ 28 →
          bioReadWord32 cfg.cid shE (spInit + BitVec.ofNat 32 so) =
            bioReadWord32 cfg.cid shJ (spInit + BitVec.ofNat 32 so)) ∧
        readBioWords cfg.cid shE polyABase 128 =
          (List.range' j (16 - j)).foldl (fun pa i =>
            applyRadix8At pa i 16 (nttZu 1) (nttZu 2) (nttZu 3) (nttZu 4) (nttZu 5)
              (nttZu 6) (nttZu 7)) curPA ∧
        readBioWords cfg.cid shE vecBufBase 128 = vecBuf := by
  rcases hStatic with ⟨hChkSwar, hChkRPro, hChkRZ, hChkRL0, hChkRL1, hChkRL2, hChkREpi,
    _, _, _, hChkP1B, _, _, _, _, _, _, _, _, _⟩
  intro j hj
  induction hrem : 16 - j generalizing j with
  | zero =>
    intro cJ shJ curPA _ hntJ hnpJ hx2J hx3J _ hx11J _ _ _ _ _ himJ _ hpaJ hvbJ
    exact ⟨cJ, shJ, [], 0,
      (fun clks hcl => by cases clks with | nil => exact .refl _ _ _ | cons _ _ => cases hcl),
      fun h => absurd h (by omega), hntJ, hnpJ, hx2J, hx3J, hx11J, himJ,
      fun _ _ _ _ => rfl, hpaJ, hvbJ⟩
  | succ r ih =>
    intro cJ shJ curPA hpcJ hntJ hnpJ hx2J hx3J hx10J hx11J h32 h36 h40 h44 h48 himJ hcurL
      hpaJ hvbJ
    obtain ⟨cM, shM, _, _, hStep, hpcM, hntM, hnpM, hx2M, hx3M, hx10M, hx11M,
      himM, hSpM, hpaM, hvbM⟩ :=
      ntt_r8_step_exec hok (pcLoad := 0x320) (stride := 16) (base := j) (limit := 16)
        (idx0 := 1) (idx1 := 2) (idx2 := 4) (sz0 := 2) (sz1 := 2) (sz2 := 4) (sz3 := 4)
        (by omega) (by omega) (by decide) (.inl rfl) (.inl rfl) (.inr rfl) (.inr rfl)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hoffLt
        hpcJ hntJ hnpJ hx2J hx3J hx10J hx11J h32 h36 h40 h44 h48 himJ hcurL hpaJ hvbJ
        hChkP1B hChkSwar hChkRPro hChkRZ hChkRL0 hChkRL1 hChkRL2 hChkREpi
    cases r with
    | zero =>
      have hj15 : j = 15 := by omega
      subst hj15
      exact ⟨cM, shM, _, _, hStep, fun _ => by simpa using hpcM, hntM, hnpM, hx2M, hx3M, hx11M,
        himM, hSpM, hpaM, hvbM⟩
    | succ r' =>
      have hj1Lt : j + 1 < 16 := by omega
      obtain ⟨cE, shE, _, _, hRest, hpcE, hntE, hnpE, hx2E, hx3E, hx11E, himE, hSpE,
        hpaE, hvbE⟩ :=
        ih (j + 1) (by omega) (by omega) cM shM _ (by simpa [hj1Lt] using hpcM) hntM hnpM hx2M
          hx3M hx10M hx11M ((hSpM 32 (by omega) (by decide) (by omega)).trans h32)
          ((hSpM 36 (by omega) (by decide) (by omega)).trans h36)
          ((hSpM 40 (by omega) (by decide) (by omega)).trans h40)
          ((hSpM 44 (by omega) (by decide) (by omega)).trans h44)
          ((hSpM 48 (by omega) (by decide) (by omega)).trans h48)
          himM (by rw [applyRadix8At_length, hcurL]) hpaM hvbM
      have hSeq := coreIoExec_seq hStep hRest
      refine ⟨cE, shE, _, _,
        (fun clks hcl => by have h := hSeq clks hcl; rw [List.append_nil] at h; exact h),
        fun _ => hpcE hj1Lt, hntE, hnpE, hx2E, hx3E, hx11E, himE,
        fun so hso hs4 hne => (hSpE so hso hs4 hne).trans (hSpM so hso hs4 hne), ?_, hvbE⟩
      rw [hpaE]
      conv => rhs; rw [List.range'_succ, List.foldl_cons]

private theorem ntt_pass2_loop_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {vecBuf : List (BitVec 32)} (hoffLt : cfg.subrOff < 0x100)
    (hStatic : nttFullStaticOk cfg) :
    ∀ (b : Nat) (_hb : b ≤ 8) (cB : BioCoreState) (shB : BioSharedState)
      (curPA : List (BitVec 32)),
      cB.pc = BitVec.ofNat 32 (0x380 + cfg.subrOff) →
      cB.trapped = false → cB.pendingWb = none →
      cB.regs.X2 = spInit → cB.regs.X3 = BitVec.ofNat 32 mlkemQ →
      cB.regs.X10 = polyABase + BitVec.ofNat 32 (64 * b) → cB.regs.X11 = mlkemMask16Bv →
      bioReadWord32 cfg.cid shB (spInit + 32#32) =
        cfg.roBase + BitVec.ofNat 32 (48 + 2 * (8 + b)) →
      bioReadWord32 cfg.cid shB (spInit + 36#32) =
        cfg.roBase + BitVec.ofNat 32 (48 + 2 * (16 + 2 * b)) →
      bioReadWord32 cfg.cid shB (spInit + 40#32) =
        cfg.roBase + BitVec.ofNat 32 (48 + 2 * (32 + 4 * b)) →
      bioReadWord32 cfg.cid shB (spInit + 48#32) = mlkemQInv32Bv →
      ImemMatchesImage (shB.imems.get cfg.cid) cfg.img → curPA.length = 128 →
      readBioWords cfg.cid shB polyABase 128 = curPA →
      readBioWords cfg.cid shB vecBufBase 128 = vecBuf →
      ∃ (cE : BioCoreState) (shE : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
        (∀ clks, clks.length = nSteps → CoreIoExec cfg.cid cB shB clks cE shE [] pcs) ∧
        (b < 8 → cE.pc = BitVec.ofNat 32 (0x3e0 + cfg.subrOff)) ∧
        cE.trapped = false ∧ cE.pendingWb = none ∧
        cE.regs.X2 = spInit ∧ cE.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
        cE.regs.X11 = mlkemMask16Bv ∧
        ImemMatchesImage (shE.imems.get cfg.cid) cfg.img ∧
        (∀ so : Nat, so ∈ ([0, 8, 24, 48, 56] : List Nat) →
          bioReadWord32 cfg.cid shE (spInit + BitVec.ofNat 32 so) =
            bioReadWord32 cfg.cid shB (spInit + BitVec.ofNat 32 so)) ∧
        readBioWords cfg.cid shE polyABase 128 =
          (List.range' b (8 - b)).foldl (fun pa i =>
            let z0 := nttZu (8 + i)
            let z1a := nttZu (16 + 2 * i); let z1b := nttZu (17 + 2 * i)
            let z2a := nttZu (32 + 4 * i); let z2b := nttZu (33 + 4 * i)
            let z2c := nttZu (34 + 4 * i); let z2d := nttZu (35 + 4 * i)
            applyRadix8At (applyRadix8At pa (16 * i) 2 z0 z1a z1b z2a z2b z2c z2d)
              (16 * i + 1) 2 z0 z1a z1b z2a z2b z2c z2d) curPA ∧
        readBioWords cfg.cid shE vecBufBase 128 = vecBuf := by
  rcases hStatic with ⟨hChkSwar, hChkRPro, hChkRZ, hChkRL0, hChkRL1, hChkRL2, hChkREpi,
    _, _, _, _, _, hChkP2H, hChkP2B, hChkP2T, _, _, _, _, _⟩
  have hse := hok.subrOffEven
  have hShift := bv32_shift_add hse hoffLt
  have hRoAdd := roBase_add hok
  intro b hb
  induction hrem : 8 - b generalizing b with
  | zero =>
    intro cB shB curPA _ hntB hnpB hx2B hx3B _ hx11B _ _ _ _ himB _ hpaB hvbB
    exact ⟨cB, shB, [], 0,
      (fun clks hcl => by cases clks with | nil => exact .refl _ _ _ | cons _ _ => cases hcl),
      fun h => absurd h (by omega), hntB, hnpB, hx2B, hx3B, hx11B, himB, fun _ _ => rfl, hpaB,
      hvbB⟩
  | succ r ih =>
    intro cB shB curPA hpcB hntB hnpB hx2B hx3B hx10B hx11B h32 h36 h40 h48 himB hcurL hpaB hvbB
    have hbLt : b < 8 := by omega
    have hAdd8 : polyABase + BitVec.ofNat 32 (64 * b) + 8#32 =
        polyABase + BitVec.ofNat 32 (4 * (16 * b + 2)) := by
      apply BitVec.eq_of_toNat_eq
      simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    let limBv := polyABase + BitVec.ofNat 32 (4 * (16 * b + 2))
    let shH := bioWriteWord32 cfg.cid shB (spInit + BitVec.ofNat 32 44) limBv
    have hFH := stack_writeWord_frame (sh := shB) 44 limBv (by omega) (by decide) hpaB hvbB
    let cH2 : BioCoreState :=
      { cB with pc := BitVec.ofNat 32 (0x388 + cfg.subrOff),
                regs := { cB.regs with X8 := limBv } }
    have hHEv : evalBioBlockSafe cfg.cid spInit.toNat (nttP2HeadOps cfg.subrOff) cB shB =
        some (cH2, shH) := by
      dsimp only [nttP2HeadOps]
      bio_run [hShift, hpcB, hx2B, hx10B, hAdd8,
        show spInit.toNat ≤ (spInit + 44#32).toNat by decide,
        show (spInit + 44#32).toNat < 0x1000 by decide]
      simp only [evalBioBlockSafe, cH2, limBv, shH, hx2B, hx10B]
    have ⟨hH, _, _, himH⟩ :=
      coreIoExec_bioBlock hok _ (c₀ := cB) (sh₀ := shB) hntB hnpB himB hChkP2H hHEv
    obtain ⟨cI1, shI1, _, _, hI0, hpcI1, hntI1, hnpI1, hx2I1, hx3I1, hx10I1, hx11I1,
      himI1, hSpI1, hpaI1, hvbI1⟩ :=
      ntt_r8_step_exec hok (pcLoad := 0x388) (stride := 2) (base := 16 * b) (limit := 16 * b + 2)
        (idx0 := 8 + b) (idx1 := 16 + 2 * b) (idx2 := 32 + 4 * b)
        (sz0 := 2) (sz1 := 2) (sz2 := 2) (sz3 := 2)
        (by omega) (by omega) (by decide) (.inl rfl) (.inl rfl) (.inl rfl) (.inl rfl)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hoffLt
        (c₀ := cH2) (sh₀ := shH) rfl hntB hnpB hx2B hx3B
        (by simpa [cH2, show 4 * (16 * b) = 64 * b by omega] using hx10B) hx11B
        ((hFH.2.1 32 (by omega) (by decide) (by omega)).trans h32)
        ((hFH.2.1 36 (by omega) (by decide) (by omega)).trans h36)
        ((hFH.2.1 40 (by omega) (by decide) (by omega)).trans h40) hFH.1
        ((hFH.2.1 48 (by omega) (by decide) (by omega)).trans h48)
        himH hcurL hFH.2.2.1 hFH.2.2.2 hChkP2B hChkSwar hChkRPro hChkRZ hChkRL0 hChkRL1 hChkRL2
        hChkREpi
    obtain ⟨cI2, shI2, _, _, hI1, hpcI2, hntI2, hnpI2, hx2I2, hx3I2, hx10I2, hx11I2,
      himI2, hSpI2, hpaI2, hvbI2⟩ :=
      ntt_r8_step_exec hok (pcLoad := 0x388) (stride := 2) (base := 16 * b + 1)
        (limit := 16 * b + 2) (idx0 := 8 + b) (idx1 := 16 + 2 * b) (idx2 := 32 + 4 * b)
        (sz0 := 2) (sz1 := 2) (sz2 := 2) (sz3 := 2)
        (by omega) (by omega) (by decide) (.inl rfl) (.inl rfl) (.inl rfl) (.inl rfl)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hoffLt
        (c₀ := cI1) (sh₀ := shI1) (by simpa [show 16 * b + 1 < 16 * b + 2 by omega] using hpcI1)
        hntI1 hnpI1 hx2I1 hx3I1 hx10I1 hx11I1
        ((hSpI1 32 (by omega) (by decide) (by omega)).trans
          ((hFH.2.1 32 (by omega) (by decide) (by omega)).trans h32))
        ((hSpI1 36 (by omega) (by decide) (by omega)).trans
          ((hFH.2.1 36 (by omega) (by decide) (by omega)).trans h36))
        ((hSpI1 40 (by omega) (by decide) (by omega)).trans
          ((hFH.2.1 40 (by omega) (by decide) (by omega)).trans h40))
        ((hSpI1 44 (by omega) (by decide) (by omega)).trans hFH.1)
        ((hSpI1 48 (by omega) (by decide) (by omega)).trans
          ((hFH.2.1 48 (by omega) (by decide) (by omega)).trans h48))
        himI1 (by rw [applyRadix8At_length, hcurL]) hpaI1 hvbI1
        hChkP2B hChkSwar hChkRPro hChkRZ hChkRL0 hChkRL1 hChkRL2 hChkREpi
    have hpc3c4 : cI2.pc = BitVec.ofNat 32 (0x3c4 + cfg.subrOff) := by
      simpa [show ¬ (16 * b + 1 + 1 < 16 * b + 2) by omega] using hpcI2
    have hAdd56 : polyABase + BitVec.ofNat 32 (4 * (16 * b + 1 + 1)) + 56#32 =
        polyABase + BitVec.ofNat 32 (64 * (b + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hBneB : (polyABase + BitVec.ofNat 32 (64 * (b + 1)) != vecBufBase) =
        decide (b + 1 < 8) := by
      by_cases hlt : b + 1 < 8
      · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
        intro h
        have h1 := congrArg BitVec.toNat h
        simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
        omega
      · have hb7 : b = 7 := by omega
        subst hb7
        decide
    let z0N := cfg.roBase + BitVec.ofNat 32 (48 + 2 * (8 + (b + 1)))
    let z1N := cfg.roBase + BitVec.ofNat 32 (48 + 2 * (16 + 2 * (b + 1)))
    let z2N := cfg.roBase + BitVec.ofNat 32 (48 + 2 * (32 + 4 * (b + 1)))
    have hSpI2_all : ∀ so, so < 64 → so % 4 = 0 → so ≠ 28 → so ≠ 44 →
        bioReadWord32 cfg.cid shI2 (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid shB (spInit + BitVec.ofNat 32 so) :=
      fun so hso hs4 hne28 hne44 => (hSpI2 so hso hs4 hne28).trans
        ((hSpI1 so hso hs4 hne28).trans (hFH.2.1 so hso hs4 hne44))
    let shT1 := bioWriteWord32 cfg.cid shI2 (spInit + BitVec.ofNat 32 32) z0N
    let shT2 := bioWriteWord32 cfg.cid shT1 (spInit + BitVec.ofNat 32 36) z1N
    let shT3 := bioWriteWord32 cfg.cid shT2 (spInit + BitVec.ofNat 32 40) z2N
    have hT1 := stack_writeWord_frame (sh := shI2) 32 z0N (by omega) (by decide) hpaI2 hvbI2
    have hT2 := stack_writeWord_frame (sh := shT1) 36 z1N (by omega) (by decide) hT1.2.2.1 hT1.2.2.2
    have hT3 := stack_writeWord_frame (sh := shT2) 40 z2N (by omega) (by decide) hT2.2.2.1 hT2.2.2.2
    have hBackT : (BitVec.ofNat 32 (0x3dc + cfg.subrOff) + (-92 : Int64).toBitVec.setWidth 32) &&&
        ~~~1#32 = BitVec.ofNat 32 (0x380 + cfg.subrOff) :=
      bv32_shift_pc_sub 0x3dc cfg.subrOff 92 (by omega) (by decide) hse (by decide) (by omega)
    let nextPc := BitVec.ofNat 32 (if b + 1 < 8 then 0x380 + cfg.subrOff else 0x3e0 + cfg.subrOff)
    let x10N := polyABase + BitVec.ofNat 32 (64 * (b + 1))
    let cT12 : BioCoreState :=
      { cI2 with pc := nextPc, regs := { cI2.regs with X8 := vecBufBase, X10 := x10N } }
    have hTEv : evalBioBlockSafe cfg.cid spInit.toNat (nttP2TailOps cfg.subrOff) cI2 shI2 =
        some (cT12, shT3) := by
      dsimp only [nttP2TailOps]
      bio_run [hShift, hpc3c4, hx2I2, hx10I2, hAdd56, hBneB, hBackT,
        show bioReadWord32 cfg.cid shI2 (spInit + 32#32) =
            cfg.roBase + BitVec.ofNat 32 (48 + 2 * (8 + b)) from
          (hSpI2_all 32 (by omega) (by decide) (by omega) (by omega)).trans h32,
        show bioWriteWord32 cfg.cid shI2 (spInit + 32#32) z0N = shT1 from rfl,
        show bioReadWord32 cfg.cid shT1 (spInit + 36#32) =
            cfg.roBase + BitVec.ofNat 32 (48 + 2 * (16 + 2 * b)) from
          (hT1.2.1 36 (by omega) (by decide) (by omega)).trans
            ((hSpI2_all 36 (by omega) (by decide) (by omega) (by omega)).trans h36),
        show bioWriteWord32 cfg.cid shT1 (spInit + 36#32) z1N = shT2 from rfl,
        show bioReadWord32 cfg.cid shT2 (spInit + 40#32) =
            cfg.roBase + BitVec.ofNat 32 (48 + 2 * (32 + 4 * b)) from
          (hT2.2.1 40 (by omega) (by decide) (by omega)).trans
            ((hT1.2.1 40 (by omega) (by decide) (by omega)).trans
              ((hSpI2_all 40 (by omega) (by decide) (by omega) (by omega)).trans h40)),
        show cfg.roBase + BitVec.ofNat 32 (48 + 2 * (8 + b)) + 2#32 = z0N by
          rw [hRoAdd _ 2 (by omega), show 48 + 2 * (8 + b) + 2 = 48 + 2 * (8 + (b + 1)) by omega],
        show cfg.roBase + BitVec.ofNat 32 (48 + 2 * (16 + 2 * b)) + 4#32 = z1N by
          rw [hRoAdd _ 4 (by omega), show 48 + 2 * (16 + 2 * b) + 4 =
            48 + 2 * (16 + 2 * (b + 1)) by omega],
        show cfg.roBase + BitVec.ofNat 32 (48 + 2 * (32 + 4 * b)) + 8#32 = z2N by
          rw [hRoAdd _ 8 (by omega), show 48 + 2 * (32 + 4 * b) + 8 =
            48 + 2 * (32 + 4 * (b + 1)) by omega],
        show spInit.toNat ≤ (spInit + 32#32).toNat by decide,
        show (spInit + 32#32).toNat < 0x1000 by decide,
        show spInit.toNat ≤ (spInit + 36#32).toNat by decide,
        show (spInit + 36#32).toNat < 0x1000 by decide,
        show spInit.toNat ≤ (spInit + 40#32).toNat by decide,
        show (spInit + 40#32).toNat < 0x1000 by decide,
        show spInit + 576#32 = vecBufBase by decide]
      dsimp only [evalBioBlockSafe, cT12, nextPc, x10N, shT3, shT2, shT1]
      by_cases hlt : b + 1 < 8 <;> simp [hlt, hx2I2]
    have ⟨hT, _, _, himT⟩ :=
      coreIoExec_bioBlock hok _ (c₀ := cI2) (sh₀ := shI2) hntI2 hnpI2 himI2 hChkP2T hTEv
    have hSpT : ∀ so, so ∈ ([0, 8, 24, 48, 56] : List Nat) →
        bioReadWord32 cfg.cid shT3 (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid shB (spInit + BitVec.ofNat 32 so) := by
      intro so hso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hso
      rcases hso with rfl | rfl | rfl | rfl | rfl
      · exact (hT3.2.1 0 (by decide) (by decide) (by decide)).trans
          ((hT2.2.1 0 (by decide) (by decide) (by decide)).trans
            ((hT1.2.1 0 (by decide) (by decide) (by decide)).trans
              (hSpI2_all 0 (by decide) (by decide) (by decide) (by decide))))
      · exact (hT3.2.1 8 (by decide) (by decide) (by decide)).trans
          ((hT2.2.1 8 (by decide) (by decide) (by decide)).trans
            ((hT1.2.1 8 (by decide) (by decide) (by decide)).trans
              (hSpI2_all 8 (by decide) (by decide) (by decide) (by decide))))
      · exact (hT3.2.1 24 (by decide) (by decide) (by decide)).trans
          ((hT2.2.1 24 (by decide) (by decide) (by decide)).trans
            ((hT1.2.1 24 (by decide) (by decide) (by decide)).trans
              (hSpI2_all 24 (by decide) (by decide) (by decide) (by decide))))
      · exact (hT3.2.1 48 (by decide) (by decide) (by decide)).trans
          ((hT2.2.1 48 (by decide) (by decide) (by decide)).trans
            ((hT1.2.1 48 (by decide) (by decide) (by decide)).trans
              (hSpI2_all 48 (by decide) (by decide) (by decide) (by decide))))
      · exact (hT3.2.1 56 (by decide) (by decide) (by decide)).trans
          ((hT2.2.1 56 (by decide) (by decide) (by decide)).trans
            ((hT1.2.1 56 (by decide) (by decide) (by decide)).trans
              (hSpI2_all 56 (by decide) (by decide) (by decide) (by decide))))
    have hBlk := coreIoExec_seq (coreIoExec_seq (coreIoExec_seq hH hI0) hI1) hT
    have hPaEqB : readBioWords cfg.cid shT3 polyABase 128 =
        applyRadix8At (applyRadix8At curPA (16 * b) 2 (nttZu (8 + b)) (nttZu (16 + 2 * b))
            (nttZu (17 + 2 * b)) (nttZu (32 + 4 * b)) (nttZu (33 + 4 * b))
            (nttZu (34 + 4 * b)) (nttZu (35 + 4 * b)))
          (16 * b + 1) 2 (nttZu (8 + b)) (nttZu (16 + 2 * b)) (nttZu (17 + 2 * b))
          (nttZu (32 + 4 * b)) (nttZu (33 + 4 * b)) (nttZu (34 + 4 * b))
          (nttZu (35 + 4 * b)) := by
      simpa [show 16 + 2 * b + 1 = 17 + 2 * b by omega,
        show 32 + 4 * b + 1 = 33 + 4 * b by omega,
        show 32 + 4 * b + 2 = 34 + 4 * b by omega,
        show 32 + 4 * b + 3 = 35 + 4 * b by omega] using hT3.2.2.1
    cases r with
    | zero =>
      have hb7 : b = 7 := by omega
      subst hb7
      exact ⟨cT12, shT3, _, _,
        (fun clks hcl => by have h := hBlk clks hcl; simp only [List.append_nil] at h; exact h),
        fun _ => by simp [cT12, nextPc], hntI2, hnpI2, hx2I2, hx3I2, hx11I2, himT, hSpT, hPaEqB,
        hT3.2.2.2⟩
    | succ r' =>
      have hb1Lt : b + 1 < 8 := by omega
      obtain ⟨cE, shE, _, _, hRest, hpcE, hntE, hnpE, hx2E, hx3E, hx11E, himE, hSpE,
        hpaE, hvbE⟩ :=
        ih (b + 1) (by omega) (by omega) cT12 shT3 _ (by simp [cT12, nextPc, hb1Lt]) hntI2 hnpI2
          hx2I2 hx3I2 rfl hx11I2
          ((hT3.2.1 32 (by omega) (by decide) (by omega)).trans
            ((hT2.2.1 32 (by omega) (by decide) (by omega)).trans hT1.1))
          ((hT3.2.1 36 (by omega) (by decide) (by omega)).trans hT2.1) hT3.1
          ((hSpT 48 (by simp)).trans h48) himT
          (by rw [applyRadix8At_length, applyRadix8At_length, hcurL]) hPaEqB hT3.2.2.2
      have hSeq := coreIoExec_seq hBlk hRest
      refine ⟨cE, shE, _, _,
        (fun clks hcl => by have h := hSeq clks hcl; simp only [List.append_nil] at h; exact h),
        fun _ => hpcE hb1Lt, hntE, hnpE, hx2E, hx3E, hx11E, himE,
        fun so hso => (hSpE so hso).trans (hSpT so hso), ?_, hvbE⟩
      rw [hpaE]
      conv => rhs; rw [List.range'_succ, List.foldl_cons]

private theorem ntt_pass1_setup_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {cPb : BioCoreState} {shPb : BioSharedState} {curPA vecBuf : List (BitVec 32)}
    (hoffLt : cfg.subrOff < 0x100)
    (hpc : cPb.pc = BitVec.ofNat 32 (0x304 + cfg.subrOff))
    (hnt : cPb.trapped = false) (hnp : cPb.pendingWb = none)
    (hx2 : cPb.regs.X2 = spInit) (hx8 : cPb.regs.X8 = cfg.roBase)
    (hx9 : cPb.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (shPb.imems.get cfg.cid) cfg.img)
    (hpa : readBioWords cfg.cid shPb polyABase 128 = curPA)
    (hvb : readBioWords cfg.cid shPb vecBufBase 128 = vecBuf)
    (hChkP1S : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (nttP1SetupOps cfg.subrOff) =
      true) :
    ∃ (cP1_0 : BioCoreState) (shP1 : BioSharedState) (pcs : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = 10 →
        CoreIoExec cfg.cid cPb shPb clks cP1_0 shP1 [] pcs) ∧
      cP1_0.pc = BitVec.ofNat 32 (0x320 + cfg.subrOff) ∧
      cP1_0.trapped = false ∧ cP1_0.pendingWb = none ∧
      cP1_0.regs.X2 = spInit ∧ cP1_0.regs.X3 = cPb.regs.X3 ∧
      cP1_0.regs.X10 = polyABase ∧ cP1_0.regs.X11 = mlkemMask16Bv ∧
      ImemMatchesImage (shP1.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid shP1 (spInit + 32#32) = cfg.roBase + 50#32 ∧
      bioReadWord32 cfg.cid shP1 (spInit + 36#32) = cfg.roBase + 52#32 ∧
      bioReadWord32 cfg.cid shP1 (spInit + 40#32) = cfg.roBase + 56#32 ∧
      bioReadWord32 cfg.cid shP1 (spInit + 44#32) = polyABase + 64#32 ∧
      (∀ so : Nat, so ∈ ([0, 8, 24, 48, 56] : List Nat) →
        bioReadWord32 cfg.cid shP1 (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid shPb (spInit + BitVec.ofNat 32 so)) ∧
      readBioWords cfg.cid shP1 polyABase 128 = curPA ∧
      readBioWords cfg.cid shP1 vecBufBase 128 = vecBuf := by
  have hse := hok.subrOffEven
  have hShift := bv32_shift_add hse hoffLt
  have hRoAdd := roBase_add hok
  let shP1a := bioWriteWord32 cfg.cid shPb (spInit + BitVec.ofNat 32 32) (cfg.roBase + 50#32)
  let shP1b := bioWriteWord32 cfg.cid shP1a (spInit + BitVec.ofNat 32 36) (cfg.roBase + 52#32)
  let shP1c := bioWriteWord32 cfg.cid shP1b (spInit + BitVec.ofNat 32 40) (cfg.roBase + 56#32)
  let shP1  := bioWriteWord32 cfg.cid shP1c (spInit + BitVec.ofNat 32 44) (polyABase + 64#32)
  have hP1a := stack_writeWord_frame (sh := shPb) 32 (cfg.roBase + 50#32) (by omega) (by decide)
    hpa hvb
  have hP1b := stack_writeWord_frame (sh := shP1a) 36 (cfg.roBase + 52#32) (by omega) (by decide)
    hP1a.2.2.1 hP1a.2.2.2
  have hP1c := stack_writeWord_frame (sh := shP1b) 40 (cfg.roBase + 56#32) (by omega) (by decide)
    hP1b.2.2.1 hP1b.2.2.2
  have hP1d := stack_writeWord_frame (sh := shP1c) 44 (polyABase + 64#32) (by omega) (by decide)
    hP1c.2.2.1 hP1c.2.2.2
  let cP1_0 : BioCoreState :=
    { cPb with pc := BitVec.ofNat 32 (0x320 + cfg.subrOff),
               regs := { cPb.regs with X10 := polyABase, X11 := mlkemMask16Bv,
                                       X12 := polyABase + 64#32 } }
  have hP1SEv : evalBioBlockSafe cfg.cid spInit.toNat (nttP1SetupOps cfg.subrOff) cPb shPb =
      some (cP1_0, shP1) := by
    dsimp only [nttP1SetupOps]
    bio_run [hShift, hx2, hx8, hx9, hRoAdd 50 2 (by omega), hRoAdd 52 4 (by omega),
      show spInit.toNat ≤ (spInit + 32#32).toNat by decide,
      show (spInit + 32#32).toNat < 0x1000 by decide,
      show spInit.toNat ≤ (spInit + 36#32).toNat by decide,
      show (spInit + 36#32).toNat < 0x1000 by decide,
      show spInit.toNat ≤ (spInit + 40#32).toNat by decide,
      show (spInit + 40#32).toNat < 0x1000 by decide,
      show spInit.toNat ≤ (spInit + 44#32).toNat by decide,
      show (spInit + 44#32).toNat < 0x1000 by decide,
      show spInit + 64#32 = polyABase by decide]
    simp only [evalBioBlockSafe, cP1_0, shP1, shP1c, shP1b, shP1a, hx2, hx8, hx9]
  have ⟨hP1S, _, _, himP1⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := cPb) (sh₀ := shPb) hnt hnp him hChkP1S hP1SEv
  refine ⟨cP1_0, shP1, _, hP1S, rfl, hnt, hnp, hx2, rfl, rfl, rfl, himP1,
    (hP1d.2.1 32 (by omega) (by decide) (by omega)).trans
      ((hP1c.2.1 32 (by omega) (by decide) (by omega)).trans
        ((hP1b.2.1 32 (by omega) (by decide) (by omega)).trans hP1a.1)),
    (hP1d.2.1 36 (by omega) (by decide) (by omega)).trans
      ((hP1c.2.1 36 (by omega) (by decide) (by omega)).trans hP1b.1),
    (hP1d.2.1 40 (by omega) (by decide) (by omega)).trans hP1c.1,
    hP1d.1, ?_, hP1d.2.2.1, hP1d.2.2.2⟩
  intro so hso
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hso
  rcases hso with rfl | rfl | rfl | rfl | rfl <;>
    exact (hP1d.2.1 _ (by decide) (by decide) (by decide)).trans
      ((hP1c.2.1 _ (by decide) (by decide) (by decide)).trans
        ((hP1b.2.1 _ (by decide) (by decide) (by decide)).trans
          (hP1a.2.1 _ (by decide) (by decide) (by decide))))

private theorem ntt_pass2_setup_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {cP1E : BioCoreState} {shP1E : BioSharedState} {curPA vecBuf : List (BitVec 32)}
    (hoffLt : cfg.subrOff < 0x100)
    (hpc : cP1E.pc = BitVec.ofNat 32 (0x364 + cfg.subrOff))
    (hnt : cP1E.trapped = false) (hnp : cP1E.pendingWb = none)
    (hx2 : cP1E.regs.X2 = spInit)
    (hsp56 : bioReadWord32 cfg.cid shP1E (spInit + 56#32) = cfg.roBase)
    (him : ImemMatchesImage (shP1E.imems.get cfg.cid) cfg.img)
    (hpa : readBioWords cfg.cid shP1E polyABase 128 = curPA)
    (hvb : readBioWords cfg.cid shP1E vecBufBase 128 = vecBuf)
    (hChkP2S : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (nttP2SetupOps cfg.subrOff) =
      true) :
    ∃ (cP2_0 : BioCoreState) (shP2 : BioSharedState) (pcs : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = 8 →
        CoreIoExec cfg.cid cP1E shP1E clks cP2_0 shP2 [] pcs) ∧
      cP2_0.pc = BitVec.ofNat 32 (0x380 + cfg.subrOff) ∧
      cP2_0.trapped = false ∧ cP2_0.pendingWb = none ∧
      cP2_0.regs.X2 = spInit ∧ cP2_0.regs.X3 = cP1E.regs.X3 ∧
      cP2_0.regs.X10 = polyABase ∧ cP2_0.regs.X11 = cP1E.regs.X11 ∧
      ImemMatchesImage (shP2.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid shP2 (spInit + 32#32) = cfg.roBase + 64#32 ∧
      bioReadWord32 cfg.cid shP2 (spInit + 36#32) = cfg.roBase + 80#32 ∧
      bioReadWord32 cfg.cid shP2 (spInit + 40#32) = cfg.roBase + 112#32 ∧
      (∀ so : Nat, so ∈ ([0, 8, 24, 48, 56] : List Nat) →
        bioReadWord32 cfg.cid shP2 (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid shP1E (spInit + BitVec.ofNat 32 so)) ∧
      readBioWords cfg.cid shP2 polyABase 128 = curPA ∧
      readBioWords cfg.cid shP2 vecBufBase 128 = vecBuf := by
  have hse := hok.subrOffEven
  have hShift := bv32_shift_add hse hoffLt
  let shP2a := bioWriteWord32 cfg.cid shP1E (spInit + BitVec.ofNat 32 32) (cfg.roBase + 64#32)
  let shP2b := bioWriteWord32 cfg.cid shP2a (spInit + BitVec.ofNat 32 36) (cfg.roBase + 80#32)
  let shP2  := bioWriteWord32 cfg.cid shP2b (spInit + BitVec.ofNat 32 40) (cfg.roBase + 112#32)
  have hP2a := stack_writeWord_frame (sh := shP1E) 32 (cfg.roBase + 64#32) (by omega) (by decide)
    hpa hvb
  have hP2b := stack_writeWord_frame (sh := shP2a) 36 (cfg.roBase + 80#32) (by omega) (by decide)
    hP2a.2.2.1 hP2a.2.2.2
  have hP2c := stack_writeWord_frame (sh := shP2b) 40 (cfg.roBase + 112#32) (by omega) (by decide)
    hP2b.2.2.1 hP2b.2.2.2
  let cP2_0 : BioCoreState :=
    { cP1E with pc := BitVec.ofNat 32 (0x380 + cfg.subrOff),
                regs := { cP1E.regs with X8 := cfg.roBase, X10 := polyABase,
                                         X12 := cfg.roBase + 112#32 } }
  have hP2SEv : evalBioBlockSafe cfg.cid spInit.toNat (nttP2SetupOps cfg.subrOff) cP1E shP1E =
      some (cP2_0, shP2) := by
    dsimp only [nttP2SetupOps]
    bio_run [hShift, hx2, hsp56,
      show spInit.toNat ≤ (spInit + 32#32).toNat by decide,
      show (spInit + 32#32).toNat < 0x1000 by decide,
      show spInit.toNat ≤ (spInit + 36#32).toNat by decide,
      show (spInit + 36#32).toNat < 0x1000 by decide,
      show spInit.toNat ≤ (spInit + 40#32).toNat by decide,
      show (spInit + 40#32).toNat < 0x1000 by decide,
      show spInit + 64#32 = polyABase by decide]
    simp only [evalBioBlockSafe, cP2_0, shP2, shP2b, shP2a, hx2]
  have ⟨hP2S, _, _, himP2⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := cP1E) (sh₀ := shP1E) hnt hnp him hChkP2S hP2SEv
  refine ⟨cP2_0, shP2, _, hP2S, rfl, hnt, hnp, hx2, rfl, rfl, rfl, himP2,
    (hP2c.2.1 32 (by omega) (by decide) (by omega)).trans
      ((hP2b.2.1 32 (by omega) (by decide) (by omega)).trans hP2a.1),
    (hP2c.2.1 36 (by omega) (by decide) (by omega)).trans hP2b.1,
    hP2c.1, ?_, hP2c.2.2.1, hP2c.2.2.2⟩
  intro so hso
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hso
  rcases hso with rfl | rfl | rfl | rfl | rfl <;>
    exact (hP2c.2.1 _ (by decide) (by decide) (by decide)).trans
      ((hP2b.2.1 _ (by decide) (by decide) (by decide)).trans
        (hP2a.2.1 _ (by decide) (by decide) (by decide)))

/-- **Complete End-to-End Pure `CoreIoExec` for `.L_ntt_poly_a`** (`0x2e8..0x436 + subrOff → ra`,
ZERO FIFO IO!) on BOTH Core 1 and Core 2: updates `POLY_A ↦ fwNttPolyA polyA`, restores
`(x1, x4, x8, x9)`, and preserves `sp[0]`, `sp[8]`, `VEC_BUF`, and `ImemMatchesImage`! -/
theorem ntt_poly_a_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {polyA vecBuf : List (BitVec 32)}
    (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x2e8 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hStatic : nttFullStaticOk cfg) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      bioReadWord32 cfg.cid sh₁ (spInit + 8#32) = bioReadWord32 cfg.cid sh₀ (spInit + 8#32) ∧
      readBioWords cfg.cid sh₁ polyABase 128 = fwNttPolyA polyA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  have ⟨_, _, _, _, _, _, _, hChkPro, hChkPre, hChkP1S, _, hChkP2S, _, _, _,
    hChkP3S, hChkP3H, hChkP3Z, hChkP3B, hChkEpi⟩ := hStatic
  have hse := hok.subrOffEven
  have hShift := bv32_shift_add hse hoffLt
  -- Prologue: save ra -> sp[24], roBase -> sp[56], qinv -> sp[48], load QQ7
  have hQQ7_0 : bioReadWord32 cfg.cid sh₀ (cfg.roBase + 28#32) = 0x5b075b07#32 :=
    (rodata_word_eq hok him 7 (by omega)).trans (show mlkemConstsWords[7] = 0x5b075b07#32 by decide)
  have hRoBound : cfg.roBase.toNat + 48 ≤ spInit.toNat := by
    have h1 := hok.roBaseEq; have h2 := hok.maxBytesEq; have h3 := hok.imemLenLt
    have h4 := hok.roLen
    unfold imemWordsOfImage at h3
    rw [List.length_append, packHalfwordsToWords32_length] at h3
    omega
  obtain ⟨qinv, hqinv⟩ : ∃ x : BitVec 32, mlkemQInv32Bv = x := ⟨_, rfl⟩
  obtain ⟨qq7, hqq7⟩ : ∃ x : BitVec 32, (0x5b075b07#32 : BitVec 32) = x := ⟨_, rfl⟩
  let shA1 := bioWriteWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 24) c₀.regs.X1
  let shA2 := bioWriteWord32 cfg.cid shA1 (spInit + BitVec.ofNat 32 56) cfg.roBase
  let shA3 := bioWriteWord32 cfg.cid shA2 (spInit + BitVec.ofNat 32 48) qinv
  have hA1 := stack_writeWord_frame (sh := sh₀) 24 c₀.regs.X1 (by omega) (by decide) hpa hvb
  have hA2 :=
    stack_writeWord_frame (sh := shA1) 56 cfg.roBase (by omega) (by decide) hA1.2.2.1 hA1.2.2.2
  have hA3 := stack_writeWord_frame (sh := shA2) 48 qinv (by omega) (by decide) hA2.2.2.1 hA2.2.2.2
  have hRoNeSp : ∀ off : Nat, off < 64 → (spInit + BitVec.ofNat 32 off).toNat / 4 ≠
    (cfg.roBase + 28#32).toNat / 4 := by
    intro off hoff
    have hsp : (spInit + BitVec.ofNat 32 off).toNat = spInit.toNat + off := by
      simp [spInit, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hro : (cfg.roBase + 28#32).toNat = cfg.roBase.toNat + 28 := by
      have : spInit.toNat = 0xbc0 := by decide
      simp only [BitVec.toNat_add, show (28#32 : BitVec 32).toNat = 28 from rfl]
      omega
    omega
  have hQQ7_3 : bioReadWord32 cfg.cid shA3 (cfg.roBase + 28#32) = qq7 := by
    have hroLt : (cfg.roBase + 28#32).toNat < 0x1000 := by
      have : spInit.toNat = 0xbc0 := by decide
      simp only [BitVec.toNat_add, show (28#32 : BitVec 32).toNat = 28 from rfl]
      omega
    rw [bioReadWord32_bioWriteWord32_ne cfg.cid shA2 _ _ _ (by decide) hroLt
      (hRoNeSp 48 (by omega)),
      bioReadWord32_bioWriteWord32_ne cfg.cid shA1 _ _ _ (by decide) hroLt (hRoNeSp 56 (by omega)),
      bioReadWord32_bioWriteWord32_ne cfg.cid sh₀ _ _ _ (by decide) hroLt (hRoNeSp 24 (by omega)),
      hQQ7_0, hqq7]
  let cA6 : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x2f8 + cfg.subrOff),
              regs := { c₀.regs with X10 := polyABase, X11 := polyABase + 256#32 },
              eventMask := qq7 }
  have hProEv : evalBioBlockSafe cfg.cid spInit.toNat (nttProOps cfg.subrOff) c₀ sh₀ =
    some (cA6, shA3) := by
    dsimp only [nttProOps]
    bio_run [hShift, hx2, hx4.trans hqinv, hx8,
      show bioWriteWord32 cfg.cid sh₀ (spInit + 24#32) c₀.regs.X1 = shA1 from rfl,
      show bioWriteWord32 cfg.cid shA1 (spInit + 56#32) cfg.roBase = shA2 from rfl,
      show bioWriteWord32 cfg.cid shA2 (spInit + 48#32) qinv = shA3 from rfl,
      hQQ7_3,
      show spInit.toNat ≤ (spInit + 24#32).toNat by decide,
      show (spInit + 24#32).toNat < 0x1000 by decide,
      show spInit.toNat ≤ (spInit + 56#32).toNat by decide,
      show (spInit + 56#32).toNat < 0x1000 by decide,
      show spInit.toNat ≤ (spInit + 48#32).toNat by decide,
      show (spInit + 48#32).toNat < 0x1000 by decide,
      show spInit + 64#32 = polyABase by decide]
    simp only [evalBioBlockSafe, cA6, shA3, shA2, shA1, hx2, hx4, hqinv, hx8]
  have ⟨hPro, _, _, himA3⟩ := coreIoExec_bioBlock hok _ hnt hnp him hChkPro hProEv
  -- Pre-bias loop
  obtain ⟨cPb, shPb, _, _, hPb, hpcPb, hntPb, hnpPb, hx2Pb, hx3Pb, hx8Pb, hx9Pb,
    himPb, hSpPb, hpaPb, hvbPb⟩ :=
    ntt_prebias_loop_exec hok 0 (by omega) (c₀ := cA6) (sh₀ := shA3) hoffLt rfl hnt hnp hx2 hx3
      hx8 hx9 (by simp [cA6]) rfl (by simpa [cA6] using hqq7.symm)
      himA3 hpaL hA3.2.2.1 hA3.2.2.2 hChkPre
  have hpaPb' : readBioWords cfg.cid shPb polyABase 128 = nttPrebiasSpec polyA := by
    rw [hpaPb]
    unfold nttPrebiasSpec
    rw [Nat.sub_zero, ← List.range_eq_range']
  have hSpA3_0 : bioReadWord32 cfg.cid shA3 spInit = bioReadWord32 cfg.cid sh₀ spInit :=
    (hA3.2.1 0 (by omega) (by decide) (by omega)).trans
      ((hA2.2.1 0 (by omega) (by decide) (by omega)).trans
        (hA1.2.1 0 (by omega) (by decide) (by omega)))
  have hSpA3_8 : bioReadWord32 cfg.cid shA3 (spInit + 8#32) =
    bioReadWord32 cfg.cid sh₀ (spInit + 8#32) :=
    (hA3.2.1 8 (by omega) (by decide) (by omega)).trans
      ((hA2.2.1 8 (by omega) (by decide) (by omega)).trans
        (hA1.2.1 8 (by omega) (by decide) (by omega)))
  have hSpA3_24 : bioReadWord32 cfg.cid shA3 (spInit + 24#32) = c₀.regs.X1 :=
    (hA3.2.1 24 (by omega) (by decide) (by omega)).trans
      ((hA2.2.1 24 (by omega) (by decide) (by omega)).trans hA1.1)
  have hSpA3_56 : bioReadWord32 cfg.cid shA3 (spInit + 56#32) = cfg.roBase :=
    (hA3.2.1 56 (by omega) (by decide) (by omega)).trans hA2.1
  have hSpA3_48 : bioReadWord32 cfg.cid shA3 (spInit + 48#32) = mlkemQInv32Bv :=
    hA3.1.trans hqinv.symm
  -- Pass 1 setup (`0x304..0x31c`)
  have hPbLen : (nttPrebiasSpec polyA).length = 128 := by
    have hf : ∀ (l : List Nat) (init : List (BitVec 32)),
        (l.foldl (fun pa j => pa.set j (pa.getD j 0#32 + 0x5b075b07#32)) init).length =
          init.length := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons _ _ ih => intro init; simp only [List.foldl_cons, ih, List.length_set]
    unfold nttPrebiasSpec
    rw [hf, hpaL]
  obtain ⟨paPb, hpaPbDef⟩ : ∃ x, nttPrebiasSpec polyA = x := ⟨_, rfl⟩
  rw [hpaPbDef] at hpaPb' hPbLen
  obtain ⟨cP1_0, shP1, _, hP1S, hpcP1_0, hntP1_0, hnpP1_0, hx2P1_0, hx3P1_0, hx10P1_0, hx11P1_0,
    himP1, hP1_32, hP1_36, hP1_40, hP1_44, hSpP1S, hpaP1_0, hvbP1_0⟩ :=
    ntt_pass1_setup_exec hok hoffLt (hpcPb (by omega)) hntPb hnpPb hx2Pb hx8Pb hx9Pb himPb hpaPb'
      hvbPb hChkP1S
  -- Pass 1 loop (16 iterations at 0x320, stride 16, limit 16)
  have hP1Loop := ntt_pass1_loop_exec hok (vecBuf := vecBuf) hoffLt hStatic
  obtain ⟨cP1E, shP1E, _, _, hP1Exec, hpcP1E, hntP1E, hnpP1E, hx2P1E, hx3P1E, hx11P1E,
    himP1E, hSpP1E, hpaP1E, hvbP1E⟩ :=
    hP1Loop 0 (by omega) cP1_0 shP1 paPb hpcP1_0 hntP1_0 hnpP1_0 hx2P1_0 (hx3P1_0.trans hx3Pb)
      (by simpa using hx10P1_0) hx11P1_0 hP1_32 hP1_36 hP1_40 hP1_44
      ((hSpP1S 48 (by simp)).trans ((hSpPb 48 (by omega) (by decide)).trans hSpA3_48))
      himP1 hPbLen hpaP1_0 hvbP1_0
  obtain ⟨paP1, hpaP1Def⟩ : ∃ x, nttPass1Spec paPb = x := ⟨_, rfl⟩
  have hpaP1E' : readBioWords cfg.cid shP1E polyABase 128 = paP1 := by
    rw [hpaP1E, ← hpaP1Def]
    unfold nttPass1Spec
    rw [Nat.sub_zero, ← List.range_eq_range']
  have hSpKeep1 : ∀ so : Nat, so ∈ ([0, 8, 24, 48, 56] : List Nat) →
      bioReadWord32 cfg.cid shP1E (spInit + BitVec.ofNat 32 so) =
        bioReadWord32 cfg.cid shA3 (spInit + BitVec.ofNat 32 so) := by
    intro so hso
    have h1 := hSpP1S so hso
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hso
    rcases hso with rfl | rfl | rfl | rfl | rfl <;>
      exact (hSpP1E _ (by decide) (by decide) (by decide)).trans
        (h1.trans (hSpPb _ (by decide) (by decide)))
  -- Pass 2 setup (`0x364..0x37c`)
  obtain ⟨cP2_0, shP2, _, hP2S, hpcP2_0, hntP2_0, hnpP2_0, hx2P2_0, hx3P2_0, hx10P2_0, hx11P2_0,
    himP2, hP2_32, hP2_36, hP2_40, hSpP2S, hpaP2_0, hvbP2_0⟩ :=
    ntt_pass2_setup_exec hok hoffLt (hpcP1E (by omega)) hntP1E hnpP1E hx2P1E
      ((hSpKeep1 56 (by simp)).trans hSpA3_56) himP1E hpaP1E' hvbP1E hChkP2S
  -- Pass 2 outer loop (8 blocks `b = 0..7`, each doing 2 radix-8 calls at stride 2!)
  have hP2Loop := ntt_pass2_loop_exec hok (vecBuf := vecBuf) hoffLt hStatic
  have hP1Len : paP1.length = 128 := by
    rw [← hpaP1Def]
    have hf : ∀ (l : List Nat) (init : List (BitVec 32)),
        (l.foldl (fun pa j => applyRadix8At pa j 16 (nttZu 1) (nttZu 2) (nttZu 3) (nttZu 4)
          (nttZu 5) (nttZu 6) (nttZu 7)) init).length = init.length := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons _ _ ih => intro init; simp only [List.foldl_cons, ih, applyRadix8At_length]
    unfold nttPass1Spec
    rw [hf, hPbLen]
  obtain ⟨cP2E, shP2E, _, _, hP2Exec, hpcP2E, hntP2E, hnpP2E, hx2P2E, hx3P2E, hx11P2E,
    himP2E, hSpP2E, hpaP2E, hvbP2E⟩ :=
    hP2Loop 0 (by omega) cP2_0 shP2 paP1 hpcP2_0 hntP2_0 hnpP2_0
      hx2P2_0 (hx3P2_0.trans hx3P1E) (by simpa using hx10P2_0) (hx11P2_0.trans hx11P1E)
      hP2_32 hP2_36 hP2_40
      ((hSpP2S 48 (by simp)).trans ((hSpKeep1 48 (by simp)).trans hSpA3_48))
      himP2 hP1Len hpaP2_0 hvbP2_0
  obtain ⟨paP2, hpaP2Def⟩ : ∃ x, nttPass2Spec paP1 = x := ⟨_, rfl⟩
  have hpaP2E' : readBioWords cfg.cid shP2E polyABase 128 = paP2 := by
    rw [hpaP2E, ← hpaP2Def]
    unfold nttPass2Spec
    rw [Nat.sub_zero, ← List.range_eq_range']
  have hSpKeep2 : ∀ so : Nat, so ∈ ([0, 8, 24, 48, 56] : List Nat) →
      bioReadWord32 cfg.cid shP2E (spInit + BitVec.ofNat 32 so) =
        bioReadWord32 cfg.cid shA3 (spInit + BitVec.ofNat 32 so) :=
    fun so hso => (hSpP2E so hso).trans ((hSpP2S so hso).trans (hSpKeep1 so hso))
  -- Pass 3 setup (`0x3e0..0x3e8`), loop (`0x3ec..0x428`), and epilogue (`0x42c..0x436`)
  let cP3_0 : BioCoreState :=
    { cP2E with pc := BitVec.ofNat 32 (0x3ec + cfg.subrOff),
                regs := { cP2E.regs with X4 := cfg.roBase + 176#32, X5 := vecBufBase,
                                         X8 := cfg.roBase, X10 := polyABase } }
  have hP3SEv : evalBioBlockSafe cfg.cid spInit.toNat (nttP3SetupOps cfg.subrOff) cP2E shP2E =
    some (cP3_0, shP2E) := by
    dsimp only [nttP3SetupOps]
    have hpcP2 := hpcP2E (by omega)
    bio_run [hShift, hpcP2, hx2P2E, (hSpKeep2 56 (by simp)).trans hSpA3_56,
      show spInit + 64#32 = polyABase by decide, show spInit + 576#32 = vecBufBase by decide]
    simp only [evalBioBlockSafe, cP3_0, hx2P2E]
  have ⟨hP3S, _, _, _⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := cP2E) (sh₀ := shP2E) hntP2E hnpP2E himP2E hChkP3S hP3SEv
  have hP2Len : paP2.length = 128 := by
    rw [← hpaP2Def]
    have hf : ∀ (l : List Nat) (init : List (BitVec 32)),
        (l.foldl (fun pa b =>
          let z0 := nttZu (8 + b)
          let z1a := nttZu (16 + 2 * b); let z1b := nttZu (17 + 2 * b)
          let z2a := nttZu (32 + 4 * b); let z2b := nttZu (33 + 4 * b)
          let z2c := nttZu (34 + 4 * b); let z2d := nttZu (35 + 4 * b)
          applyRadix8At (applyRadix8At pa (16 * b) 2 z0 z1a z1b z2a z2b z2c z2d)
            (16 * b + 1) 2 z0 z1a z1b z2a z2b z2c z2d) init).length = init.length := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons _ _ ih => intro init; simp only [List.foldl_cons, ih, applyRadix8At_length]
    unfold nttPass2Spec
    rw [hf, hP1Len]
  obtain ⟨cP3E, sh₁, _, _, hP3Exec, hpcP3E, hntP3E, hnpP3E, hx2P3E, hx3P3E, hx11P3E,
    him₁, hSpP3E, hpa₁, hvb₁⟩ :=
    ntt_pass3_loop_exec hok 0 (by omega) (c₀ := cP3_0) (sh₀ := shP2E) hoffLt rfl hntP2E hnpP2E
      hx2P2E hx3P2E rfl rfl (by simp [cP3_0]) hx11P2E ((hSpKeep2 48 (by simp)).trans hSpA3_48)
      himP2E hP2Len hpaP2E' hvbP2E hChkP3H hChkP3Z hChkP3B
  have hpaFin : readBioWords cfg.cid sh₁ polyABase 128 = fwNttPolyA polyA := by
    rw [hpa₁]
    unfold fwNttPolyA nttPass3Spec
    rw [hpaPbDef, hpaP1Def, hpaP2Def, Nat.sub_zero, ← List.range_eq_range']
  -- Epilogue (`0x42c..0x436`): restore x8, x4, x9, x1; jr x1
  let c₁ : BioCoreState :=
    { cP3E with pc := c₀.regs.X1 &&& ~~~1#32,
                regs := { cP3E.regs with X1 := c₀.regs.X1, X4 := qinv,
                                         X8 := cfg.roBase, X9 := mlkemMask16Bv } }
  have hEpiEv : evalBioBlockSafe cfg.cid spInit.toNat (nttEpiOps cfg.subrOff) cP3E sh₁ =
    some (c₁, sh₁) := by
    dsimp only [nttEpiOps]
    have hpcP3 := hpcP3E (by omega)
    bio_run [hShift, hpcP3, hx2P3E, hx11P3E,
      (hSpP3E 56 (by omega) (by decide)).trans ((hSpKeep2 56 (by simp)).trans hSpA3_56),
      ((hSpP3E 48 (by omega) (by decide)).trans ((hSpKeep2 48
        (by simp)).trans hSpA3_48)).trans hqinv,
      (hSpP3E 24 (by omega) (by decide)).trans ((hSpKeep2 24 (by simp)).trans hSpA3_24)]
    simp only [evalBioBlockSafe, c₁, hx2P3E, hx11P3E]
  have ⟨hEpi, _, _, _⟩ :=
    coreIoExec_bioBlock hok _ (c₀ := cP3E) (sh₀ := sh₁) hntP3E hnpP3E him₁ hChkEpi hEpiEv
  have hAll := coreIoExec_seq (coreIoExec_seq (coreIoExec_seq (coreIoExec_seq (coreIoExec_seq
    (coreIoExec_seq (coreIoExec_seq hPro hPb) hP1S) hP1Exec) hP2S) hP2Exec) hP3S)
    (coreIoExec_seq hP3Exec hEpi)
  have hsp0Fin : bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit :=
    (hSpP3E 0 (by omega) (by decide)).trans ((hSpKeep2 0 (by simp)).trans hSpA3_0)
  have hsp8Fin : bioReadWord32 cfg.cid sh₁ (spInit + 8#32) =
    bioReadWord32 cfg.cid sh₀ (spInit + 8#32) :=
    (hSpP3E 8 (by omega) (by decide)).trans ((hSpKeep2 8 (by simp)).trans hSpA3_8)
  exact ⟨c₁, sh₁, _, _,
    (fun clks hcl => by have h := hAll clks hcl; simp only [List.append_nil] at h; exact h),
    rfl, hntP3E, hnpP3E, hx2P3E, hx3P3E, hqinv.symm, rfl, rfl, him₁, hsp0Fin, hsp8Fin, hpaFin, hvb₁⟩

theorem c1_ntt_poly_a_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
  {polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = BitVec.ofNat 32 0x2e8) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c1RodataBase) (hx9 : c₀.regs.X9 =
      mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img) (hpaL : polyA.length = 128)
    (hpa : readBioWords c1Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c1Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec c1Cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = c1RodataBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get c1Cfg.cid) c1Cfg.img ∧
      bioReadWord32 c1Cfg.cid sh₁ spInit = bioReadWord32 c1Cfg.cid sh₀ spInit ∧
      bioReadWord32 c1Cfg.cid sh₁ (spInit + 8#32) = bioReadWord32 c1Cfg.cid sh₀ (spInit + 8#32) ∧
      readBioWords c1Cfg.cid sh₁ polyABase 128 = fwNttPolyA polyA ∧
      readBioWords c1Cfg.cid sh₁ vecBufBase 128 = vecBuf :=
  ntt_poly_a_exec c1Cfg_ok (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hpaL hpa hvb
    c1_nttFullStaticOk

theorem c2_ntt_poly_a_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
  {polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = BitVec.ofNat 32 (0x2e8 + 0x18)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase) (hx9 : c₀.regs.X9 =
      mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img) (hpaL : polyA.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec c2Cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = c2RodataBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get c2Cfg.cid) c2Cfg.img ∧
      bioReadWord32 c2Cfg.cid sh₁ spInit = bioReadWord32 c2Cfg.cid sh₀ spInit ∧
      bioReadWord32 c2Cfg.cid sh₁ (spInit + 8#32) = bioReadWord32 c2Cfg.cid sh₀ (spInit + 8#32) ∧
      readBioWords c2Cfg.cid sh₁ polyABase 128 = fwNttPolyA polyA ∧
      readBioWords c2Cfg.cid sh₁ vecBufBase 128 = vecBuf :=
  ntt_poly_a_exec c2Cfg_ok (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hpaL hpa hvb
    c2_nttFullStaticOk

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
