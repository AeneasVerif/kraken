/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.KahnExecSafeGcd

/-!
# Full 3-Core Execution Composition (`X25519_3Bio.KahnExec`)

Composes `KahnExecLadder` (255-round Montgomery ladder) and `KahnExecSafeGcd` (20-round SafeGCD
for both `z % p25519 ≠ 0` and `z % p25519 = 0`) into `x25519_3core_full_exec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Crypto.X25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 4. Full End-to-End 3-Core Execution Bundle (`x25519_3core_full_exec`) -/

@[expose] public section

/-- Complete execution bundle for `x25519_3bio` (Stage A + Stage B + Ladder255 + SafeGCD20 +
Freeze + Finish + Stage C + Park) for a fixed `(kW, uW, bio0, clk0)`. -/
structure FullExecData where
  x1W : List (BitVec 32)
  rds : Fin 255 → LadderRoundData
  sgFin : SgFinishBundle

/-- Core 0 Stage B event list built from `clk0` and `FullExecData`. -/
noncomputable def c0StageBEvsOf (clk0 : BitVec 30) (d : FullExecData) :
    List (BitVec 32 × CommEvent) :=
  c0StageBInitEvs clk0 d.x1W ++
  (List.ofFn fun i : Fin 255 =>
    let r := d.rds i
    c0LadderRoundEvs r.mask (ladderEvBit i.1) (ladderWaitObs i.1) r.x2W r.x3W r.z2New
      r.aW r.bW r.eW r.t2W (c0LadderTailKind i.1)).flatten ++
  c0FinalSwapSgInitEvs d.sgFin.finalMask d.sgFin.x2W d.sgFin.x3W d.sgFin.gW ++
  (List.ofFn fun i : Fin 19 =>
    let s := d.sgFin.sgFull i
    c0SgRoundFullEvs (19 - i.1) s.u s.v s.q s.r s.f0' s.g0').flatten ++
  c0SgRoundLastEvs d.sgFin.uLast d.sgFin.vLast d.sgFin.fSign ++
  c0StageBFinishEvs d.sgFin.zInv d.sgFin.outW 0#32

/-- Core 1 post-startup event list built from `FullExecData`. -/
noncomputable def c1PostEvsOf (d : FullExecData) : List (BitVec 32 × CommEvent) :=
  (List.ofFn fun i : Fin 255 =>
    let r := d.rds i
    c1LadderRoundEvs r.mask r.x3W r.x2W r.x3New r.z2W r.z3W r.z2New r.aW r.daW
      r.cbW r.t2W r.eW).flatten ++
  (c1FinalSwapEvs d.sgFin.finalMask d.sgFin.x3W d.sgFin.x2W d.sgFin.z3W d.sgFin.z2Fin ++
    c1SgInitEvs (d.sgFin.gW.getD 0 0#32)) ++
  (List.ofFn fun i : Fin 19 =>
    let s := d.sgFin.sgFull i
    c1SgRoundFullEvs s.u s.v s.q s.r s.f0' s.g0').flatten ++
  c1SgRoundLastEvs d.sgFin.uLast d.sgFin.vLast

/-- Core 2 post-startup event list built from `FullExecData`. -/
noncomputable def c2PostEvsOf (d : FullExecData) : List (BitVec 32 × CommEvent) :=
  (List.ofFn fun i : Fin 255 =>
    let r := d.rds i
    c2LadderRoundEvs r.mask (ladderEvBit i.1) r.z3W r.x3New r.z2W r.bW r.cbW r.daW).flatten ++
  (c2FinalSwapFreezeEvs d.sgFin.finalMask d.sgFin.z3W d.sgFin.z2Fin d.sgFin.gW ++ c2SgInitEvs) ++
  (List.ofFn fun p : Fin 9 =>
    let s0 := d.sgFin.sgFull ⟨2 * p.1, by omega⟩
    let s1 := d.sgFin.sgFull ⟨2 * p.1 + 1, by omega⟩
    c2SgPairFullEvs s0.u s0.v s0.q s0.r s1.u s1.v s1.q s1.r).flatten ++
  (let s18 := d.sgFin.sgFull ⟨18, by decide⟩
   c2SgPairLastEvs s18.u s18.v s18.q s18.r d.sgFin.uLast d.sgFin.vLast) ++
  c2FinishOutEvs d.sgFin.fSign d.sgFin.zInv d.sgFin.outW d.sgFin.outCanon

end

private theorem cswap_mod_helper {a b : List (BitVec 32)} {sw x y : Nat}
    (ha : a.length = 8) (hb : b.length = 8) (hsw : sw < 2)
    (hmx : limbs32Val a % p25519 = x % p25519)
    (hmy : limbs32Val b % p25519 = y % p25519) :
    limbs32Val (List.zipWith (fun u v => u ^^^ ((v ^^^ u) &&& (0#32 - BitVec.ofNat 32 sw))) a b) %
        p25519 =
      (cswapNat sw x y).1 % p25519 := by
  rw [zipWith_cswap_eq ha hb hsw]
  have h01 : sw = 0 ∨ sw = 1 := by omega
  rcases h01 with rfl | rfl
  · exact hmx
  · exact hmy

public section

/-- **Master Per-Core Execution Composition (`x25519_3core_full_exec`):**
Given any 8-word `(kW, uW)` and ready 3-core `bio0`, constructs:
1. `clk0`-independent startup prefixes for C0 (`StageA`), C1 (`Start`), C2 (`Start`), and
2. For every `clk0 : BitVec 30`, a complete `FullExecData` bundle executing C0 through Stage B +
   arbitrary-`clk1` Stage C halt, C1 & C2 to permanent park, with
   `d.sgFin.outCanon = VexPerspective.x25519SpecWords kW uW`. -/
theorem x25519_3core_full_exec {kW uW : List (BitVec 32)} {bio0 : BioSystem}
    (hkLen : kW.length = 8) (huLen : uW.length = 8)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0) :
    let x1W := clearTopBitWords uW
    ∃ (c0A c1A c2A : BioCoreState) (im0A im1A im2A : Imem),
      CoreExec c0Img 0 (c0StageAEvs kW uW) (bio0.cores.get 0) (bio0.shared.imems.get 0) c0A im0A ∧
      CoreExec c1Img 1 (c1StartToLoopEvs 1#32 x1W) (bio0.cores.get 1) (bio0.shared.imems.get 1) c1A
        im1A ∧
      CoreExec c2Img 2 (c2StartToLoopEvs x1W) (bio0.cores.get 2) (bio0.shared.imems.get 2) c2A im2A
        ∧
      ∀ clk0 : BitVec 30,
        ∃ (d : FullExecData) (c0B c1End c2End : BioCoreState) (im0B im1End im2End : Imem),
          d.x1W = x1W ∧
          (∀ i : Fin 255,
            (d.rds i).x2W.length = 8 ∧ (d.rds i).x3W.length = 8 ∧ (d.rds i).z2W.length = 8 ∧
            (d.rds i).z3W.length = 8 ∧ (d.rds i).x3New.length = 8 ∧ (d.rds i).z2New.length = 8 ∧
            (d.rds i).aW.length = 8 ∧ (d.rds i).bW.length = 8 ∧ (d.rds i).eW.length = 8 ∧
            (d.rds i).t2W.length = 8 ∧ (d.rds i).daW.length = 8 ∧ (d.rds i).cbW.length = 8) ∧
          d.sgFin.x2W.length = 8 ∧ d.sgFin.x3W.length = 8 ∧ d.sgFin.z2W.length = 8 ∧
          d.sgFin.z3W.length = 8 ∧ d.sgFin.z2Fin.length = 8 ∧ d.sgFin.gW.length = 8 ∧
          d.sgFin.zInv.length = 8 ∧ d.sgFin.outW.length = 8 ∧ d.sgFin.outCanon.length = 8 ∧
          d.sgFin.outCanon = x25519SpecWords kW uW ∧
          CoreExec c0Img 0 (c0StageBEvsOf clk0 d) c0A im0A c0B im0B ∧
          CoreExec c1Img 1 (c1PostEvsOf d) c1A im1A c1End im1End ∧
          CoreExec c2Img 2 (c2PostEvsOf d) c2A im2A c2End im2End ∧
          c1Img.Loaded im1End ∧ CorePark 1 c1End im1End ∧ c1End.pc = 0x0f58#32 ∧
          c2Img.Loaded im2End ∧ CorePark 2 c2End im2End ∧ c2End.pc = 0x0e24#32 ∧
          ∀ clk1 : BitVec 30,
            ∃ c0End : BioCoreState,
              CoreExec c0Img 0 (c0StageCEvs clk0 clk1) c0B im0B c0End im0B ∧
              c0Img.Loaded im0B ∧ c0End.trapped = true := by
  have ⟨hld0, hld1, hld2⟩ := (targetImemsLoaded_x25519_3bio_iff bio0.shared.imems).mp
    hReady.2.2.2.2.2.2
  have hc0R := hReady.2.1 0 (by decide)
  have hc1R := hReady.2.1 1 (by decide)
  have hc2R := hReady.2.1 2 (by decide)
  let x1W := clearTopBitWords uW
  have hx1Len : x1W.length = 8 := clearTopBitWords_length huLen
  obtain ⟨c0A, im0A, he0A, hld0A, ht0A, hp0A, hpc0A, hsp0A, hK0A, hU0A⟩ :=
    c0_stageA_exec hld0 hc0R.2.1 hc0R.2.2.1 hc0R.1 hkLen huLen
  obtain ⟨c1A, im1A, he1A, hld1A, ht1A, hp1A, hpc1A, hsp1A, hX3_1A, hZ2_1A, hIt1A⟩ :=
    c1_start_to_loop_exec (obs := 1#32) hld1 hc1R.2.1 hc1R.2.2.1 hc1R.1 hx1Len
  obtain ⟨c2A, im2A, he2A, hld2A, ht2A, hp2A, hpc2A, hsp2A, hZ3_2A, hX1_2A, hIt2A, hEv2A⟩ :=
    c2_start_to_loop_exec hld2 hc2R.2.1 hc2R.2.2.1 hc2R.1 hx1Len
  refine ⟨c0A, c1A, c2A, im0A, im1A, im2A, he0A, he1A, he2A, fun clk0 => ?_⟩
  -- Stage B init on Core 0
  obtain ⟨c0L0, im0L0, he0BInit, hld0L0, ht0L0, hp0L0, hpc0L0, hsp0L0, hX2_L0,
    hKL0, hKwL0, hInL0, hSwL0, hKpL0, hCycL0, hEvL0⟩ :=
    c0_stageB_init_exec (clk0 := clk0) hld0A ht0A hp0A hpc0A hsp0A
  rw [hU0A] at he0BInit
  rw [hK0A] at hKL0 hKwL0
  -- 255-round Montgomery ladder across Cores 0, 1, 2
  obtain ⟨rds, c0F, c1F, c2F, im0F, im1F, im2F, hRdLens, he0L, he1L, he2L,
    hld0F, hld1F, hld2F, ht0F, hp0F, hsp0F, hpc0F, ht1F, hp1F, hsp1F, hpc1F,
    ht2F, hp2F, hsp2F, hpc2F, _, hSwF, hCycF, _, _, _, _, _, _, hStSwF,
    hModX2F, hModZ2F, hModX3F, hModZ3F⟩ :=
    ladder_prefix_exec hkLen huLen hld0L0 hld1A hld2A ht0L0 hp0L0 hpc0L0 hsp0L0
      ht1A hp1A hpc1A hsp1A ht2A hp2A hpc2A hsp2A hX2_L0 hKL0 hKwL0 hInL0 hSwL0 hKpL0 hCycL0 hEvL0
      hX3_1A hZ2_1A hIt1A hZ3_2A hX1_2A hIt2A hEv2A 255 (Nat.le_refl 255)
  simp only [↓reduceIte] at hpc0F hpc1F hpc2F
  have hStEq : ladderPrefix (clampScalarNat (limbs32Val kW)) (decodeUNat (limbs32Val uW)) 255
      ⟨1, 0, decodeUNat (limbs32Val uW), 1, 0⟩ =
      ladderLoop (clampScalarNat (limbs32Val kW)) (decodeUNat (limbs32Val uW)) 255
        ⟨1, 0, decodeUNat (limbs32Val uW), 1, 0⟩ := ladderPrefix_255_eq ..
  generalize hStDef : ladderLoop (clampScalarNat (limbs32Val kW)) (decodeUNat (limbs32Val uW)) 255
      ⟨1, 0, decodeUNat (limbs32Val uW), 1, 0⟩ = stF at hStEq
  rw [hStEq] at hSwF hStSwF hModX2F hModZ2F hModX3F hModZ3F
  -- Final swap + SafeGCD init on Cores 1, 2, 0
  let finalMask := 0#32 - BitVec.ofNat 32 stF.swap
  let x2W := readWords im0F 0x0f6c#32 8
  let x3W := readWords im1F 0x0f9c#32 8
  let z2W := readWords im1F (0x0f9c#32 + 32#32) 8
  let z3W := readWords im2F 0x0f78#32 8
  have hx2Len : x2W.length = 8 := readWords_length ..
  have hx3Len : x3W.length = 8 := readWords_length ..
  have hz2Len : z2W.length = 8 := readWords_length ..
  have hz3Len : z3W.length = 8 := readWords_length ..
  let z2Fin := List.zipWith (fun a b => a ^^^ ((b ^^^ a) &&& finalMask)) z2W z3W
  have hz2FinLen : z2Fin.length = 8 := by simp [z2Fin, hz2Len, hz3Len]
  obtain ⟨c1S0, he1Fsw, ht1S0, hp1S0, hpc1S0, hsp1S0⟩ :=
    c1_final_swap_exec (finalMask := finalMask) (x2W := x2W) (z3W := z3W)
      hld1F ht1F hp1F hpc1F hsp1F hx2Len hz3Len
  obtain ⟨gW, c2S0, im2S0, hgLen, hgVal, he2Fsw, hld2S0, ht2S0, hp2S0, hpc2S0, hsp2S0⟩ :=
    c2_final_swap_freeze_exec (finalMask := finalMask) (z2Fin := z2Fin)
      hld2F ht2F hp2F hpc2F hsp2F hz2FinLen
  obtain ⟨c2S1, im2S1, he2SgInit, hld2S1, ht2S1, hp2S1, hpc2S1, hsp2S1, hD2S, hE2S,
    hBd2S, hBe2S, hIt2S⟩ := c2_sg_init_exec hld2S0 ht2S0 hp2S0 hpc2S0 hsp2S0
  obtain ⟨c0S1, im0S1, he0Fsw, hld0S1, ht0S1, hp0S1, hpc0S1, hsp0S1, hX2Fin, hCycS1,
    hIt0S1, hF0S1, hG0S1⟩ :=
    c0_final_swap_sg_init_exec (swapFinal := BitVec.ofNat 32 stF.swap) (x3W := x3W) (gW := gW)
      hld0F ht0F hp0F hpc0F hsp0F hSwF hx3Len hgLen
  rw [hCycF] at hCycS1
  obtain ⟨c1S1, im1S1, he1SgInit, hld1S1, ht1S1, hp1S1, hpc1S1, hsp1S1, hM1S, hF1S, hG1S, hIt1S⟩ :=
    c1_sg_init_exec (g0 := gW.getD 0 0#32) hld1F ht1S0 hp1S0 hpc1S0 hsp1S0
  have hX2FinMod : limbs32Val (List.zipWith (fun a b => a ^^^ ((b ^^^ a) &&& finalMask)) x2W x3W) %
      p25519 = (cswapNat stF.swap stF.x2 stF.x3).1 % p25519 :=
    cswap_mod_helper hx2Len hx3Len hStSwF hModX2F hModX3F
  have hZ2FinMod : limbs32Val z2Fin % p25519 = (cswapNat stF.swap stF.z2 stF.z3).1 % p25519 :=
    cswap_mod_helper hz2Len hz3Len hStSwF hModZ2F hModZ3F
  have hg0Mod : ((gW.getD 0 0#32).toNat : Int) % (2 ^ 30 : Int) =
      (limbs32Val gW : Int) % (2 ^ 30 : Int) := by
    rcases gW with _ | ⟨g0, rest⟩
    · simp at hgLen
    · simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, limbs32Val]
      have h32 : (2 ^ 32 : Int) = 2 ^ 30 * 4 := by decide
      rw [Int.natCast_add, Int.natCast_mul, show ((2 ^ 32 : Nat) : Int) = 2 ^ 32 by decide,
        h32, Int.mul_assoc, Int.add_mul_emod_self_left]
  let x2Fin := List.zipWith (fun a b => a ^^^ ((b ^^^ a) &&& finalMask)) x2W x3W
  let zTarget := (cswapNat stF.swap stF.z2 stF.z3).1
  have hgValEq : limbs32Val gW = zTarget % p25519 := hgVal.trans hZ2FinMod
  -- 20-round SafeGCD (split on `zTarget % p25519 = 0` vs `≠ 0`) + Finish
  have hSgAndFinish :
      ∃ (sgFull : Fin 19 → SgFullRoundData) (uLast vLast fSign : BitVec 32)
        (zInv outW outCanon : List (BitVec 32))
        (c0B c1End c2End : BioCoreState) (im0B im1End im2End : Imem),
        zInv.length = 8 ∧ outW.length = 8 ∧ outCanon.length = 8 ∧
        outCanon = x25519SpecWords kW uW ∧
        CoreExec c0Img 0
          (((List.ofFn fun i : Fin 19 =>
            let s := sgFull i
            c0SgRoundFullEvs (19 - i.1) s.u s.v s.q s.r s.f0' s.g0').flatten ++
            c0SgRoundLastEvs uLast vLast fSign) ++
            c0StageBFinishEvs zInv outW 0#32) c0S1 im0S1 c0B im0B ∧
        CoreExec c1Img 1
          ((List.ofFn fun i : Fin 19 =>
            let s := sgFull i
            c1SgRoundFullEvs s.u s.v s.q s.r s.f0' s.g0').flatten ++
            c1SgRoundLastEvs uLast vLast) c1S1 im1S1 c1End im1End ∧
        CoreExec c2Img 2
          (((List.ofFn fun p : Fin 9 =>
            let s0 := sgFull ⟨2 * p.1, by omega⟩
            let s1 := sgFull ⟨2 * p.1 + 1, by omega⟩
            c2SgPairFullEvs s0.u s0.v s0.q s0.r s1.u s1.v s1.q s1.r).flatten ++
            (let s18 := sgFull ⟨18, by decide⟩
             c2SgPairLastEvs s18.u s18.v s18.q s18.r uLast vLast)) ++
            c2FinishOutEvs fSign zInv outW outCanon) c2S1 im2S1 c2End im2End ∧
        c0Img.Loaded im0B ∧ c0B.trapped = false ∧ c0B.pendingWb = none ∧
        c0B.pc = 0x0eec#32 ∧ c0B.regs.X2 = 0x0f6c#32 ∧
        im0B.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) = 0#2 ++ clk0 ∧
        c1Img.Loaded im1End ∧ CorePark 1 c1End im1End ∧ c1End.pc = 0x0f58#32 ∧
        c2Img.Loaded im2End ∧ CorePark 2 c2End im2End ∧ c2End.pc = 0x0e24#32 := by
    by_cases hz0 : zTarget % p25519 = 0
    · obtain ⟨sgFull, uLast, vLast, fSign, c0Sg, c1End, c2Sg, im0Sg, im1End, im2Sg,
        he0Sg, he1Sg, he2Sg, hld0Sg, hld1End, hld2Sg, ht0Sg, hp0Sg, hpc0Sg, hsp0Sg,
        hX2Sg, hCycSg, ht1End, hp1End, hpc1End, ht2Sg, hp2Sg, hpc2Sg, hsp2Sg, hD2Zero⟩ :=
        sg_19_rounds_zero hld0S1 hld1S1 hld2S1 ht0S1 hp0S1 hpc0S1 hsp0S1 hX2Fin hCycS1 hIt0S1 hF0S1
          (by rw [hG0S1, hgValEq, hz0]; rfl) ht1S1 hp1S1 hpc1S1 hsp1S1 hIt1S hM1S hF1S
          (by rw [hG1S, hg0Mod, hgValEq, hz0]; rfl)
          ht2S1 hp2S1 hpc2S1 hsp2S1 hD2S hE2S hBd2S hBe2S hIt2S
      -- Finish: break `zInv` / `outW` cycle via `c2_finish_zInv_eq`
      obtain ⟨zInv, _, _, _, hzInvLen, _, hzInvVal, _, he2Dum, _, _, _, _, _⟩ :=
        c2_finish_out_exec (fSign := fSign) (outIn := z8) hld2Sg ht2Sg hp2Sg hpc2Sg hsp2Sg rfl
      obtain ⟨outW, c0B, im0B, houtLen, houtMod, he0Fin, hld0B, ht0B, hp0B, hpc0B, hsp0B, hCycB⟩ :=
        c0_stageB_finish_exec (zInv := zInv) (ack := 0#32) hld0Sg ht0Sg hp0Sg hpc0Sg hsp0Sg hzInvLen
      obtain ⟨zInv', outCanon, c2End, im2End, hzInvLen', houtCanLen, _, houtCanVal, he2Fin,
        hld2End, ht2End, hp2End, hpc2End, _⟩ :=
        c2_finish_out_exec (fSign := fSign) (outIn := outW) hld2Sg ht2Sg hp2Sg hpc2Sg hsp2Sg houtLen
      have hzInvEq : zInv' = zInv := c2_finish_zInv_eq he2Fin he2Dum hzInvLen' hzInvLen
      rw [hzInvEq] at he2Fin
      have hOutSpec : outCanon = x25519SpecWords kW uW := by
        apply words8_eq_x25519SpecWords houtCanLen
        have hzInvMod0 : limbs32Val zInv % p25519 = 0 := by
          rw [hzInvVal, hD2Zero]
          split
          · exact Nat.mod_self p25519
          · rfl
        have hOut0 : limbs32Val outCanon = 0 := by
          rw [houtCanVal, houtMod, Nat.mul_mod, hzInvMod0, Nat.mul_zero, Nat.zero_mod]
        have hSpec0 : x25519Nat (limbs32Val kW) (limbs32Val uW) = 0 := by
          have hFe0 : feInvChain zTarget = 0 := by
            rw [← feInvChain_mod zTarget, hz0, feInvChain_zero_eq]
          rw [x25519Nat_eq_feMul hStDef]
          dsimp only [feMul, zTarget] at hFe0 ⊢
          rw [hFe0, Nat.mul_zero, Nat.zero_mod]
        exact hOut0.trans hSpec0.symm
      refine ⟨sgFull, uLast, vLast, fSign, zInv, outW, outCanon, c0B, c1End, c2End,
        im0B, im1End, im2End, hzInvLen, houtLen, houtCanLen, hOutSpec,
        he0Sg.trans he0Fin, he1Sg, he2Sg.trans he2Fin,
        hld0B, ht0B, hp0B, hpc0B, hsp0B, hCycB.trans hCycSg,
        hld1End, c1_park_exec hld1End ht1End hp1End hpc1End, hpc1End,
        hld2End, c2_park_exec hld2End ht2End hp2End hpc2End, hpc2End⟩
    · obtain ⟨sgFull, uLast, vLast, fSign, c0Sg, c1End, c2Sg, im0Sg, im1End, im2Sg,
        he0Sg, he1Sg, he2Sg, hld0Sg, hld1End, hld2Sg, ht0Sg, hp0Sg, hpc0Sg, hsp0Sg,
        hX2Sg, hCycSg, ht1End, hp1End, hpc1End, ht2Sg, hp2Sg, hpc2Sg, hsp2Sg,
        hD590Mod, hfSignSpec⟩ :=
        sg_19_rounds_nonzero hz0 hld0S1 hld1S1 hld2S1 ht0S1 hp0S1 hpc0S1 hsp0S1 hX2Fin hCycS1 hIt0S1
          hF0S1 (by rw [hG0S1, hgValEq]) ht1S1 hp1S1 hpc1S1 hsp1S1 hIt1S hM1S hF1S
          (by rw [hG1S, hg0Mod, hgValEq]) ht2S1 hp2S1 hpc2S1 hsp2S1 hD2S hE2S hBd2S hBe2S hIt2S
      obtain ⟨zInv, _, _, _, hzInvLen, _, hzInvVal, _, he2Dum, _, _, _, _, _⟩ :=
        c2_finish_out_exec (fSign := fSign) (outIn := z8) hld2Sg ht2Sg hp2Sg hpc2Sg hsp2Sg rfl
      obtain ⟨outW, c0B, im0B, houtLen, houtMod, he0Fin, hld0B, ht0B, hp0B, hpc0B, hsp0B, hCycB⟩ :=
        c0_stageB_finish_exec (zInv := zInv) (ack := 0#32) hld0Sg ht0Sg hp0Sg hpc0Sg hsp0Sg hzInvLen
      obtain ⟨zInv', outCanon, c2End, im2End, hzInvLen', houtCanLen, _, houtCanVal, he2Fin,
        hld2End, ht2End, hp2End, hpc2End, _⟩ :=
        c2_finish_out_exec (fSign := fSign) (outIn := outW) hld2Sg ht2Sg hp2Sg hpc2Sg hsp2Sg houtLen
      have hzInvEq : zInv' = zInv := c2_finish_zInv_eq he2Fin he2Dum hzInvLen' hzInvLen
      rw [hzInvEq] at he2Fin
      have hOutSpec : outCanon = x25519SpecWords kW uW := by
        apply words8_eq_x25519SpecWords houtCanLen
        have hzInvMod : limbs32Val zInv % p25519 = feInvChain (zTarget % p25519) := by
          rw [hzInvVal]
          exact sg590_cneg_eq_feInvChain (Nat.mod_lt _ p25519_pos3) hD590Mod hfSignSpec
        have hFeMod : feInvChain (zTarget % p25519) = feInvChain zTarget := feInvChain_mod zTarget
        rw [houtCanVal, houtMod, hX2Sg, Nat.mul_mod, hX2FinMod, hzInvMod, hFeMod,
          x25519Nat_eq_feMul hStDef]
        dsimp only [feMul, zTarget]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      refine ⟨sgFull, uLast, vLast, fSign, zInv, outW, outCanon, c0B, c1End, c2End,
        im0B, im1End, im2End, hzInvLen, houtLen, houtCanLen, hOutSpec,
        he0Sg.trans he0Fin, he1Sg, he2Sg.trans he2Fin,
        hld0B, ht0B, hp0B, hpc0B, hsp0B, hCycB.trans hCycSg,
        hld1End, c1_park_exec hld1End ht1End hp1End hpc1End, hpc1End,
        hld2End, c2_park_exec hld2End ht2End hp2End hpc2End, hpc2End⟩
  obtain ⟨sgFull, uLast, vLast, fSign, zInv, outW, outCanon, c0B, c1End, c2End,
    im0B, im1End, im2End, hzInvLen, houtLen, houtCanLen, hOutSpec, he0Rest, he1Rest, he2Rest,
    hld0B, ht0B, hp0B, hpc0B, hsp0B, hCycB, hld1End, hpk1, hpc1End, hld2End, hpk2, hpc2End⟩ :=
    hSgAndFinish
  let d : FullExecData :=
    ⟨x1W, rds, ⟨finalMask, x2W, x3W, z2W, z3W, z2Fin, gW, sgFull, uLast, vLast, fSign,
      zInv, outW, outCanon⟩⟩
  refine ⟨d, c0B, c1End, c2End, im0B, im1End, im2End, rfl, hRdLens,
    hx2Len, hx3Len, hz2Len, hz3Len, hz2FinLen, hgLen, hzInvLen, houtLen, houtCanLen, hOutSpec,
    ?_, ?_, ?_, hld1End, hpk1, hpc1End, hld2End, hpk2, hpc2End, fun clk1 => ?_⟩
  · dsimp only [c0StageBEvsOf, d]
    have h0 := ((he0BInit.trans he0L).trans he0Fsw).trans he0Rest
    simpa only [List.append_assoc] using h0
  · dsimp only [c1PostEvsOf, d]
    have h1 := ((he1L.trans he1Fsw).trans he1SgInit).trans he1Rest
    simpa only [List.append_assoc] using h1
  · dsimp only [c2PostEvsOf, d]
    have h2 := ((he2L.trans he2Fsw).trans he2SgInit).trans he2Rest
    simpa only [List.append_assoc] using h2
  · obtain ⟨c0End, he0C, htr0End⟩ := c0_stageC_exec (clk0 := clk0) (clk1 := clk1)
      hld0B ht0B hp0B hpc0B hsp0B hCycB
    exact ⟨c0End, he0C, hld0B, htr0End⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
