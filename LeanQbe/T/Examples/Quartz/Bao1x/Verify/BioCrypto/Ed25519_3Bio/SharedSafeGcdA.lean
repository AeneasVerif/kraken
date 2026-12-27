/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SafeGcdMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedAddSubA
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Shared SafeGCD Subroutines Across Cores 0, 1, 2 (`Ed25519_3Bio.SharedSafeGcd`)

Zero-Kraken-TCB verified `CoreIoExec` specifications for ALL Phase-4 SafeGCD subroutines of
`ed25519_3core_common.inc`:
1. Core 0 `sg_update_de` (`0x04c0 -> ret`): single-pass `b30`-centered `(u*d + v*e) mod p25519`
   matching `SafeGcdMath.sgUpdateDeBv`.
2. Core 1 `sg_limb0_reg` (`0x0410 -> ret`): register-resident low-limb predictor `sgLimb0`.
3. Core 1 `sg_update_fg` (`0x0440 -> ret`) & `sg_update_fg8` (`0x043e -> ret`): `(n+1)`-limb
   on-the-fly right-shift-by-30 linear combination matching `SafeGcdMath.sgUpdateFg`.
4. Core 2 `divsteps_swar_half` (`0x0394 -> ret`) & `divsteps_n` (`0x0448 -> ret`): 2x-unrolled
   SWAR `divstep2` halves (10 or 15 steps) + 2x2 matrix product matching `divstepsN_bv32`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside)

@[expose] public section

/-! ## 1. Exact Pure-PC IO Traces for SafeGCD Subroutines -/

/-- Exact pure-PC trace of Core 0's `sg_update_de` (`0x04c0 -> ret`). -/
noncomputable def sgUpdateDeTr : List (BitVec 32 × BioIoOp) :=
  let init := [0x4c0, 0x4c4, 0x4c8, 0x4ca, 0x4cc]
  let p1 := [0x4ce, 0x4d0, 0x4d2, 0x4d6, 0x4da, 0x4de, 0x4e2, 0x4e4, 0x4e6, 0x4ea,
    0x4ec, 0x4ee, 0x4f2, 0x4f6, 0x4f8, 0x4fa, 0x4fc, 0x4fe, 0x502, 0x504, 0x506]
  let mid := [0x50a, 0x50e, 0x510, 0x512, 0x516, 0x518, 0x51c, 0x51e, 0x522, 0x526,
    0x528, 0x52a, 0x52c, 0x52e, 0x530, 0x534, 0x538, 0x53c]
  let p2 := [0x53e, 0x540, 0x542, 0x546, 0x548, 0x54a, 0x54e, 0x552, 0x554, 0x556,
    0x558, 0x55a]
  pureOffsTrace 0 (init ++ (List.replicate 8 p1).flatten ++ mid ++
    (List.replicate 8 p2).flatten ++ [0x55c])

/-- Exact pure-PC trace of Core 1's `sg_limb0_reg` (`0x0410 -> ret`). -/
noncomputable def sgLimb0RegTr : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace 0 [0x410, 0x414, 0x418, 0x41c, 0x420, 0x422, 0x424, 0x428,
    0x42c, 0x42e, 0x430, 0x434, 0x436, 0x438, 0x43a, 0x43c]

/-- Exact pure-PC trace of Core 1's `sg_update_fg` (`0x0440 -> ret`) for `n` (`n + 1` limbs). -/
noncomputable def sgUpdateFgTr (n : Nat) : List (BitVec 32 × BioIoOp) :=
  let init := [0x440, 0x442, 0x444, 0x446]
  let hd := [0x448, 0x44a, 0x44c, 0x450]
  let mulU := [0x454, 0x458]
  let mulS := [0x4a0, 0x4a4, 0x4a8]
  let join := [0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476,
    0x478, 0x47a, 0x47c]
  let st := [0x480, 0x484, 0x488, 0x48a]
  let tl := [0x48c, 0x490, 0x492]
  let iter0 := hd ++ mulU ++ join ++ tl
  let iterMid := hd ++ mulU ++ join ++ st ++ tl
  let iterTop := hd ++ mulS ++ join ++ st ++ tl
  let epi := [0x496, 0x498, 0x49c, 0x49e]
  pureOffsTrace 0 (init ++ iter0 ++ (List.replicate (n - 1) iterMid).flatten ++ iterTop ++ epi)

/-- Exact pure-PC trace of Core 1's `sg_update_fg8` (`0x043e -> ret`). -/
noncomputable def sgUpdateFg8Tr : List (BitVec 32 × BioIoOp) :=
  (0x43e#32, .pure) :: sgUpdateFgTr 8

/-- Exact pure-PC trace of one `DIVSTEP2_SWAR` copy starting at `0x3a4` or `0x3e0`. -/
noncomputable def swarStepOffs (base : Nat) : List Nat :=
  [base, base + 4, base + 8, base + 10, base + 12, base + 14, base + 16, base + 20,
   base + 22, base + 24, base + 28, base + 32, base + 36, base + 38, base + 40, base + 44,
   base + 46, base + 48, base + 52, base + 54, base + 56, base + 58]

/-- Exact pure-PC trace of Core 2's `divsteps_swar_half` (`0x0394 -> ret`) for `is10 : Bool`. -/
noncomputable def divstepsSwarHalfTr (is10 : Bool) : List (BitVec 32 × BioIoOp) :=
  let init := [0x394, 0x396, 0x398, 0x39a]
  let pair := swarStepOffs 0x3a4 ++ swarStepOffs 0x3e0 ++ [0x41c, 0x420]
  let loop :=
    if is10 then
      (List.replicate 5 pair).flatten
    else
      [0x39e, 0x3a0] ++ swarStepOffs 0x3e0 ++ [0x41c, 0x420] ++ (List.replicate 7 pair).flatten
  let unpack := [0x424, 0x426, 0x428, 0x42a, 0x42c, 0x42e, 0x430, 0x432, 0x434, 0x436,
    0x438, 0x43a, 0x43c, 0x440, 0x442, 0x444, 0x446]
  pureOffsTrace 0 (init ++ loop ++ unpack)

/-- Exact pure-PC trace of Core 2's `divsteps_n` (`0x0448 -> ret`) for `is10 : Bool`. -/
noncomputable def divstepsNTr (is10 : Bool) : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace 0 [0x448, 0x44a] ++ divstepsSwarHalfTr is10 ++
  pureOffsTrace 0 [0x44c, 0x44e, 0x450, 0x452, 0x454] ++ divstepsSwarHalfTr is10 ++
  pureOffsTrace 0 [0x456, 0x45a, 0x45e, 0x462, 0x466, 0x468, 0x46a, 0x46e,
    0x472, 0x476, 0x478, 0x47a, 0x47e, 0x480, 0x482, 0x484]

end

/-! ## 2. Shared Memory & BitVec Helpers -/

private abbrev c0S : Fin 3 := ⟨0, by decide⟩
private abbrev c1S : Fin 3 := ⟨1, by decide⟩
private abbrev c2S : Fin 3 := ⟨2, by decide⟩

private theorem rvMulhsu_eq_bv32Mulhsu (a b : BitVec 32) :
    Kraken.RISCV.rvMulhsu a b = bv32Mulhsu a b := rfl

private theorem rvMulh_eq_bv32Mulh (a b : BitVec 32) :
    Kraken.RISCV.rvMulh a b = bv32Mulh a b := rfl

private theorem imemAgreeOutside_mono {im0 im1 : Imem} {lo1 hi1 lo2 hi2 : Nat}
    (h : imemAgreeOutside im0 im1 lo1 hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    imemAgreeOutside im0 im1 lo2 hi2 :=
  fun w hw => h w (by omega)

private theorem readWords_writeWord_at7 (im : Imem) (base v : BitVec 32)
    (hAl : base.toNat % 4 = 0) (hHi : base.toNat + 32 ≤ 0x1000) :
    readWords (im.writeWord ((base + 28#32).extractLsb' 2 10) v) base 8 =
      (readWords im base 8).take 7 ++ [v] := by
  have hNe : ∀ k < 7,
      ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) ≠ (base + 28#32).extractLsb' 2 10 := by
    intro k hk heq
    have ht := congrArg BitVec.toNat heq
    have h1 : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have h2 : (base + 28#32).toNat = base.toNat + 28 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1, h2] at ht
    omega
  have h0 : base.extractLsb' 2 10 ≠ (base + 28#32).extractLsb' 2 10 := by
    simpa [BitVec.add_zero] using hNe 0 (by decide)
  have h1 : (base + 4#32).extractLsb' 2 10 ≠ (base + 28#32).extractLsb' 2 10 := hNe 1 (by decide)
  have h2 : (base + 4#32 + 4#32).extractLsb' 2 10 ≠ (base + 28#32).extractLsb' 2 10 := by
    simpa [BitVec.add_assoc] using hNe 2 (by decide)
  have h3 : (base + 4#32 + 4#32 + 4#32).extractLsb' 2 10 ≠ (base + 28#32).extractLsb' 2 10 := by
    simpa [BitVec.add_assoc] using hNe 3 (by decide)
  have h4 : (base + 4#32 + 4#32 + 4#32 + 4#32).extractLsb' 2 10 ≠
      (base + 28#32).extractLsb' 2 10 := by
    simpa [BitVec.add_assoc] using hNe 4 (by decide)
  have h5 : (base + 4#32 + 4#32 + 4#32 + 4#32 + 4#32).extractLsb' 2 10 ≠
      (base + 28#32).extractLsb' 2 10 := by
    simpa [BitVec.add_assoc] using hNe 5 (by decide)
  have h6 : (base + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32).extractLsb' 2 10 ≠
      (base + 28#32).extractLsb' 2 10 := by
    simpa [BitVec.add_assoc] using hNe 6 (by decide)
  have h7 : base + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 = base + 28#32 := by
    simp only [BitVec.add_assoc]
    congr 1
  simp only [readWords, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
    h7, WordMem.readWord_writeWord_same, WordMem.readWord_writeWord_ne im h0.symm,
    WordMem.readWord_writeWord_ne im h1.symm, WordMem.readWord_writeWord_ne im h2.symm,
    WordMem.readWord_writeWord_ne im h3.symm, WordMem.readWord_writeWord_ne im h4.symm,
    WordMem.readWord_writeWord_ne im h5.symm, WordMem.readWord_writeWord_ne im h6.symm]

private theorem sgDePass1_len (u v : BitVec 32) :
    ∀ (ds es : List (BitVec 32)) (acc : BitVec 32),
      ds.length = es.length → (sgDePass1 u v ds es acc).1.length = ds.length
  | [], [], _, _ => rfl
  | _ :: ds, _ :: es, acc, h => by
    simp only [sgDePass1, List.length_cons]
    exact congrArg Nat.succ (sgDePass1_len u v ds es _ (by simpa using h))
  | _ :: _, [], _, h | [], _ :: _, _, h => by cases h

/-! ## 3. Core 0 `sg_update_de` (`0x04c0 -> ret`) -/

private noncomputable def sgDeInitOps : List (Nat × MiniOp × Nat) :=
  [(0x4c0, .bin .add .x11 .x2 .x13, 4),
   (0x4c4, .imm .addi .x12 .x11 32, 4),
   (0x4c8, .imm .addi .x5 .x0 0, 2),
   (0x4ca, .imm .addi .x6 .x0 8, 2),
   (0x4cc, .bin .add .x7 .x0 .x10, 2)]

private noncomputable def sgDeP1AOps : List (Nat × MiniOp × Nat) :=
  [(0x4ce, .lw .x13 .x11 0, 2),
   (0x4d0, .lw .x14 .x12 0, 2),
   (0x4d2, .bin .mul .x15 .x8 .x13, 4),
   (0x4d6, .bin .mulhsu .x3 .x8 .x13, 4),
   (0x4da, .bin .mul .x13 .x9 .x14, 4),
   (0x4de, .bin .mulhsu .x4 .x9 .x14, 4)]

private noncomputable def sgDeP1BOps : List (Nat × MiniOp × Nat) :=
  [(0x4e2, .bin .add .x15 .x15 .x13, 2),
   (0x4e4, .imm .addi .x11 .x11 4, 2),
   (0x4e6, .bin .sltu .x13 .x15 .x13, 4),
   (0x4ea, .bin .add .x15 .x15 .x5, 2),
   (0x4ec, .imm .addi .x12 .x12 4, 2),
   (0x4ee, .bin .sltu .x14 .x15 .x5, 4)]

private noncomputable def sgDeP1COps : List (Nat × MiniOp × Nat) :=
  [(0x4f2, .imm .srai .x5 .x5 31, 4),
   (0x4f6, .bin .add .x3 .x3 .x4, 2),
   (0x4f8, .bin .add .x5 .x5 .x3, 2),
   (0x4fa, .bin .add .x5 .x5 .x13, 2),
   (0x4fc, .bin .add .x5 .x5 .x14, 2),
   (0x4fe, .sw .x15 .x7 0, 4),
   (0x502, .imm .addi .x7 .x7 4, 2),
   (0x504, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def sgDeMidAOps : List (Nat × MiniOp × Nat) :=
  [(0x50a, .imm .srli .x13 .x15 31, 4),
   (0x50e, .imm .slli .x5 .x5 1, 2),
   (0x510, .imm .addi .x12 .x0 8, 2),
   (0x512, .bin .or .x5 .x5 .x13, 4),
   (0x516, .imm .slli .x15 .x15 1, 2),
   (0x518, .imm .srli .x13 .x15 31, 4),
   (0x51c, .bin .add .x11 .x0 .x10, 2)]

private noncomputable def sgDeMidBOps : List (Nat × MiniOp × Nat) :=
  [(0x51e, .imm .xori .x13 .x13 1, 4),
   (0x522, .bin .sub .x5 .x5 .x13, 4),
   (0x526, .imm .srli .x15 .x15 1, 2),
   (0x528, .imm .slli .x13 .x13 31, 2),
   (0x52a, .bin .or .x15 .x15 .x13, 2),
   (0x52c, .sw .x15 .x10 28, 2)]

private noncomputable def sgDeMidCOps : List (Nat × MiniOp × Nat) :=
  [(0x52e, .imm .addi .x13 .x0 19, 2),
   (0x530, .bin .mul .x14 .x5 .x13, 4),
   (0x534, .bin .mulh .x15 .x5 .x13, 4),
   (0x538, .imm .srai .x3 .x15 31, 4),
   (0x53c, .imm .addi .x5 .x0 0, 2)]

private noncomputable def sgDeP2AOps : List (Nat × MiniOp × Nat) :=
  [(0x53e, .lw .x13 .x11 0, 2),
   (0x540, .bin .add .x13 .x13 .x14, 2),
   (0x542, .bin .sltu .x4 .x13 .x14, 4),
   (0x546, .bin .add .x13 .x13 .x5, 2),
   (0x548, .sw .x13 .x11 0, 2),
   (0x54a, .bin .sltu .x6 .x13 .x5, 4)]

private noncomputable def sgDeP2BOps : List (Nat × MiniOp × Nat) :=
  [(0x54e, .bin .add .x5 .x4 .x6, 4),
   (0x552, .bin .add .x14 .x0 .x15, 2),
   (0x554, .bin .add .x15 .x0 .x3, 2),
   (0x556, .imm .addi .x11 .x11 4, 2),
   (0x558, .imm .addi .x12 .x12 (-1), 2)]

private theorem sgDe_dec :
    decodeSLBlock c0S 0x4c0 5 = some sgDeInitOps ∧
    decodeSLBlock c0S 0x4ce 6 = some sgDeP1AOps ∧
    decodeSLBlock c0S 0x4e2 6 = some sgDeP1BOps ∧
    decodeSLBlock c0S 0x4f2 8 = some sgDeP1COps ∧
    checkBranchAt c0S 0x506 1 .x6 .x0 (-56) 4 = true ∧
    decodeSLBlock c0S 0x50a 7 = some sgDeMidAOps ∧
    decodeSLBlock c0S 0x51e 6 = some sgDeMidBOps ∧
    decodeSLBlock c0S 0x52e 5 = some sgDeMidCOps ∧
    decodeSLBlock c0S 0x53e 6 = some sgDeP2AOps ∧
    decodeSLBlock c0S 0x54e 5 = some sgDeP2BOps ∧
    checkBranchAt c0S 0x55a 1 .x12 .x0 (-28) 2 = true ∧
    checkRetAt c0S 0x55c = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem sgDeP1Step_exec (st : BioCoreState) (im : Imem) (cnt : Nat)
    (h1 : 1 ≤ cnt) (h8 : cnt ≤ 8)
    (hld : coreImemLoaded c0S im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x4ce#32) (hcnt : st.regs.X6 = BitVec.ofNat 32 cnt)
    (hD : isLocalWordAddr st.regs.X11) (hE : isLocalWordAddr st.regs.X12)
    (hO : isCoreStackAddr c0S st.regs.X7) :
    let di := im.readWord (st.regs.X11.extractLsb' 2 10)
    let ei := im.readWord (st.regs.X12.extractLsb' 2 10)
    let res := sgMacU st.regs.X8 st.regs.X9 di ei st.regs.X5
    CoreIoExec (activeCoreId c0S)
      (pureOffsTrace 0 [0x4ce, 0x4d0, 0x4d2, 0x4d6, 0x4da, 0x4de, 0x4e2, 0x4e4, 0x4e6, 0x4ea,
        0x4ec, 0x4ee, 0x4f2, 0x4f6, 0x4f8, 0x4fa, 0x4fc, 0x4fe, 0x502, 0x504, 0x506])
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = im.writeWord (st.regs.X7.extractLsb' 2 10) res.1 ∧
        coreImemLoaded c0S m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if cnt = 1 then 0x50a#32 else 0x4ce#32) ∧
        s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧
        s.regs.X5 = res.2 ∧ s.regs.X6 = BitVec.ofNat 32 (cnt - 1) ∧
        s.regs.X7 = st.regs.X7 + 4#32 ∧ s.regs.X8 = st.regs.X8 ∧ s.regs.X9 = st.regs.X9 ∧
        s.regs.X10 = st.regs.X10 ∧ s.regs.X11 = st.regs.X11 + 4#32 ∧
        s.regs.X12 = st.regs.X12 + 4#32 ∧ s.regs.X15 = res.1 ∧
        s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask) := by
  rcases st with ⟨pc0, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hcnt hD hE hO ⊢
  subst tr
  subst pw
  subst pc0
  subst y6
  let st0 : BioCoreState :=
    ⟨0x4ce#32, ⟨y1, y2, y3, y4, y5, BitVec.ofNat 32 cnt, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
      gm, em, false, none⟩
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have hA := coreIoExec_of_slBlock c0S 0x4ce 6 sgDeP1AOps st0 im [] sgDe_dec.2.1 hld rfl rfl rfl
    (by
      dsimp only [st0, sgDeP1AOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      simp only [h0, BitVec.add_zero]
      exact ⟨hD, hE, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st0, sgDeP1AOps, evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hA
  simp only [h0, BitVec.add_zero, rvMulhsu_eq_bv32Mulhsu,
    show (0x4ce#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 4#32 =
      0x4e2#32 by decide] at hA
  let di := im.readWord (y11.extractLsb' 2 10)
  let ei := im.readWord (y12.extractLsb' 2 10)
  let stA : BioCoreState :=
    ⟨0x4e2#32, ⟨y1, y2, bv32Mulhsu y8 di, bv32Mulhsu y9 ei, y5, BitVec.ofNat 32 cnt, y7, y8, y9,
      y10, y11, y12, y9 * ei, ei, y8 * di⟩, gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock c0S 0x4e2 6 sgDeP1BOps stA im [] sgDe_dec.2.2.1 hld rfl rfl rfl
    (by
      dsimp [stA, sgDeP1BOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [stA, sgDeP1BOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hB
  simp only [h4,
    show (0x4e2#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 =
      0x4f2#32 by decide] at hB
  let s1 := y8 * di + y9 * ei
  let k1 : BitVec 32 := if s1.ult (y9 * ei) then 1#32 else 0#32
  let s2 := s1 + y5
  let k2 : BitVec 32 := if s2.ult y5 then 1#32 else 0#32
  let stB : BioCoreState :=
    ⟨0x4f2#32, ⟨y1, y2, bv32Mulhsu y8 di, bv32Mulhsu y9 ei, y5, BitVec.ofNat 32 cnt, y7, y8, y9,
      y10, y11 + 4#32, y12 + 4#32, k1, k2, s2⟩, gm, em, false, none⟩
  have hC := coreIoExec_of_slBlock c0S 0x4f2 8 sgDeP1COps stB im [] sgDe_dec.2.2.2.1 hld rfl rfl rfl
    (by
      dsimp only [stB, sgDeP1COps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
      simp only [h0, BitVec.add_zero]
      exact ⟨trivial, trivial, trivial, trivial, trivial, hO, trivial, trivial, trivial⟩)
  dsimp only [stB, sgDeP1COps, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hC
  simp only [h0, h4, hm1, BitVec.add_zero, show (31 : Int64).toBitVec.toNat = 31 by decide,
    show (0x4f2#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 =
      0x506#32 by decide,
    bv32_ofNat_sub1 cnt h1 (by omega)] at hC
  let acc' := y5.sshiftRight 31 + (bv32Mulhsu y8 di + bv32Mulhsu y9 ei) + k1 + k2
  let stC : BioCoreState :=
    ⟨0x506#32, ⟨y1, y2, bv32Mulhsu y8 di + bv32Mulhsu y9 ei, bv32Mulhsu y9 ei, acc',
      BitVec.ofNat 32 (cnt - 1), y7 + 4#32, y8, y9, y10, y11 + 4#32, y12 + 4#32, k1, k2, s2⟩,
      gm, em, false, none⟩
  have hTr : pureOffsTrace 0 [0x4ce, 0x4d0, 0x4d2, 0x4d6, 0x4da, 0x4de, 0x4e2, 0x4e4, 0x4e6, 0x4ea,
        0x4ec, 0x4ee, 0x4f2, 0x4f6, 0x4f8, 0x4fa, 0x4fc, 0x4fe, 0x502, 0x504, 0x506] =
      pureOffsTrace 0 [0x4ce, 0x4d0, 0x4d2, 0x4d6, 0x4da, 0x4de] ++
      (pureOffsTrace 0 [0x4e2, 0x4e4, 0x4e6, 0x4ea, 0x4ec, 0x4ee] ++
       (pureOffsTrace 0 [0x4f2, 0x4f6, 0x4f8, 0x4fa, 0x4fc, 0x4fe, 0x502, 0x504] ++
        [(0x506#32, .pure)])) := rfl
  rw [hTr]
  refine hA.bind fun sA mA ⟨hsA, hmA, hldA, _, _⟩ => ?_
  have hsA' : sA = stA := hsA
  subst hsA'
  rw [hmA] at hldA ⊢
  refine hB.bind fun sB mB ⟨hsB, hmB, hldB, _, _⟩ => ?_
  have hsB' : sB = stB := hsB
  subst hsB'
  rw [hmB] at hldB ⊢
  refine hC.bind fun sC mC ⟨hsC, hmC, hldC, _, _⟩ => ?_
  have hsC' : sC = stC := hsC
  subst hsC'
  have hBr := coreIoExec_branch c0S 0x506 1 .x6 .x0 (-56) 4 0x4ce#32 0x50a#32 stC mC
    sgDe_dec.2.2.2.2.1 (by decide) (by decide) hldC rfl rfl rfl
  refine hBr.conseq (fun _ _ h => h) fun sF mF ⟨hsF, hmF, hldF, _, _⟩ => ?_
  rw [hsF, hmF]
  dsimp only [stC, branchTaken, X25519_1Bio.getSReg, BioRegs.get]
  have hpcCond : (if (BitVec.ofNat 32 (cnt - 1) != 0#32) = true then 0x4ce#32 else 0x50a#32) =
      if cnt = 1 then 0x50a#32 else 0x4ce#32 := by
    have hcc : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 ∨ cnt = 5 ∨ cnt = 6 ∨ cnt = 7 ∨ cnt = 8 := by
      omega
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨hmC, hmF ▸ hldF, rfl, rfl, hpcCond, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

private theorem sgDeP1Loop_exec :
    ∀ (k : Nat), 1 ≤ k → k ≤ 8 → ∀ (st : BioCoreState) (im : Imem)
      (ds es : List (BitVec 32)),
      ds.length = k → es.length = k →
      isLocalWordRange st.regs.X11 k → isLocalWordRange st.regs.X12 k →
      isCoreStackRange c0S st.regs.X7 k →
      (st.regs.X7 = st.regs.X11 ∨ rangesDisjoint st.regs.X7 (4 * k) st.regs.X11 (4 * k)) →
      (st.regs.X7 = st.regs.X12 ∨ rangesDisjoint st.regs.X7 (4 * k) st.regs.X12 (4 * k)) →
      readWords im st.regs.X11 k = ds → readWords im st.regs.X12 k = es →
      coreImemLoaded c0S im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x4ce#32 → st.regs.X6 = BitVec.ofNat 32 k →
      let res := sgDePass1 st.regs.X8 st.regs.X9 ds es st.regs.X5
      CoreIoExec (activeCoreId c0S)
        (pureOffsTrace 0 (List.replicate k
          [0x4ce, 0x4d0, 0x4d2, 0x4d6, 0x4da, 0x4de, 0x4e2, 0x4e4, 0x4e6, 0x4ea,
           0x4ec, 0x4ee, 0x4f2, 0x4f6, 0x4f8, 0x4fa, 0x4fc, 0x4fe, 0x502, 0x504, 0x506]).flatten)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          m = writeWords im st.regs.X7 res.1 ∧
          coreImemLoaded c0S m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x50a#32 ∧
          s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X5 = res.2 ∧ s.regs.X8 = st.regs.X8 ∧ s.regs.X9 = st.regs.X9 ∧
          s.regs.X10 = st.regs.X10 ∧ s.regs.X15 = res.1.getLastD 0#32 ∧
          s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask) := by
  intro k
  induction k with
  | zero =>
    intro hk
    omega
  | succ m ih =>
    intro hk hle st im ds es hdl hel hD hE hO hAlD hAlE hrD hrE hld hnt hnp hpc hcnt
    rcases ds with _ | ⟨di, dr⟩
    · cases hdl
    rcases es with _ | ⟨ei, er⟩
    · cases hel
    dsimp only [isLocalWordRange, isCoreStackRange, rangesDisjoint] at hD hE hO hAlD hAlE
    simp only [readWords, List.cons.injEq] at hrD hrE
    rcases hrD with ⟨hdi, hdr⟩
    rcases hrE with ⟨hei, her⟩
    have hStep := sgDeP1Step_exec st im (m + 1) hk hle hld hnt hnp hpc hcnt
      ⟨by omega, hD.1⟩ ⟨by omega, hE.1⟩ ⟨hO.1, by omega, hO.2.1⟩
    have hTrStep :
        pureOffsTrace 0 (List.replicate (m + 1)
          [0x4ce, 0x4d0, 0x4d2, 0x4d6, 0x4da, 0x4de, 0x4e2, 0x4e4, 0x4e6, 0x4ea,
           0x4ec, 0x4ee, 0x4f2, 0x4f6, 0x4f8, 0x4fa, 0x4fc, 0x4fe, 0x502, 0x504, 0x506]).flatten =
        pureOffsTrace 0 [0x4ce, 0x4d0, 0x4d2, 0x4d6, 0x4da, 0x4de, 0x4e2, 0x4e4, 0x4e6, 0x4ea,
          0x4ec, 0x4ee, 0x4f2, 0x4f6, 0x4f8, 0x4fa, 0x4fc, 0x4fe, 0x502, 0x504, 0x506] ++
        pureOffsTrace 0 (List.replicate m
          [0x4ce, 0x4d0, 0x4d2, 0x4d6, 0x4da, 0x4de, 0x4e2, 0x4e4, 0x4e6, 0x4ea,
           0x4ec, 0x4ee, 0x4f2, 0x4f6, 0x4f8, 0x4fa, 0x4fc, 0x4fe, 0x502, 0x504,
             0x506]).flatten := by
      simp [List.replicate_succ, pureOffsTrace]
    dsimp only
    rw [hTrStep]
    refine hStep.bind fun s1 m1 h1 => ?_
    rcases h1 with ⟨hm1, hld1, hnt1, hnp1, hpc1, h1_1, h2_1, h5_1, h6_1, h7_1, h8_1, h9_1,
      h10_1, h11_1, h12_1, h15_1, hgm1, hem1⟩
    rw [hdi, hei] at hm1 h5_1 h15_1
    cases m with
    | zero =>
      cases dr with
      | cons _ _ => simp at hdl
      | nil =>
        cases er with
        | cons _ _ => simp at hel
        | nil =>
          refine .nil fun s m ⟨hs, hm⟩ => ?_
          subst hs
          subst hm
          simp only [sgDePass1, writeWords, List.getLastD]
          exact ⟨hm1, hld1, hnt1, hnp1, by simpa using hpc1, h1_1, h2_1, h5_1, h8_1, h9_1,
            h10_1, h15_1, hgm1, hem1⟩
    | succ m' =>
      have hO4 : (st.regs.X7 + 4#32).toNat = st.regs.X7.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hD4 : (st.regs.X11 + 4#32).toNat = st.regs.X11.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hE4 : (st.regs.X12 + 4#32).toNat = st.regs.X12.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hReadNext : ∀ (p : BitVec 32) (xs : List (BitVec 32)),
          p.toNat % 4 = 0 → p.toNat + 4 * (m' + 1 + 1) ≤ 0x1000 →
          (st.regs.X7 = p ∨ st.regs.X7.toNat + 4 * (m' + 1 + 1) ≤ p.toNat ∨
            p.toNat + 4 * (m' + 1 + 1) ≤ st.regs.X7.toNat) →
          readWords im (p + 4#32) (m' + 1) = xs →
          readWords m1 (p + 4#32) (m' + 1) = xs := by
        intro p xs hpAl hpHi hAl hr
        have hp4 : (p + 4#32).toNat = p.toNat + 4 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [hm1, ← hr]
        apply readWords_eq_of_agreeOutside
          (lo := st.regs.X7.toNat / 4) (hi := st.regs.X7.toNat / 4 + 1)
        · exact imemAgreeOutside_writeWord
            (by
              simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              omega)
            (by
              simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              omega) _
        · omega
        · omega
        · rcases hAl with rfl | hd | hd
          · right
            omega
          · right
            omega
          · left
            omega
      have hRec := ih (by omega) (by omega) s1 m1 dr er (by simpa using hdl) (by simpa using hel)
        (by
          rw [h11_1]
          exact ⟨by omega, by omega⟩)
        (by
          rw [h12_1]
          exact ⟨by omega, by omega⟩)
        (by
          rw [h7_1]
          exact ⟨by omega, by omega, by omega⟩)
        (by
          rw [h7_1, h11_1]
          rcases hAlD with heq | hd | hd
          · left
            rw [heq]
          · right
            left
            omega
          · right
            right
            omega)
        (by
          rw [h7_1, h12_1]
          rcases hAlE with heq | hd | hd
          · left
            rw [heq]
          · right
            left
            omega
          · right
            right
            omega)
        (by
          rw [h11_1]
          exact hReadNext st.regs.X11 dr hD.1 hD.2 hAlD hdr)
        (by
          rw [h12_1]
          exact hReadNext st.regs.X12 er hE.1 hE.2 hAlE her)
        hld1 hnt1 hnp1 (by simpa using hpc1) (by simpa using h6_1)
      refine hRec.conseq (fun _ _ h => h) fun sF mF hF => ?_
      rcases hF with ⟨hmF, hldF, hntF, hnpF, hpcF, h1F, h2F, h5F, h8F, h9F, h10F, h15F,
        hgmF, hemF⟩
      rw [h7_1, h8_1, h9_1, h5_1, hm1] at hmF
      rw [h8_1, h9_1, h5_1] at h5F h15F
      simp only [sgDePass1, writeWords]
      have hLast : (sgDePass1 st.regs.X8 st.regs.X9 dr er (sgMacU st.regs.X8 st.regs.X9 di ei
        st.regs.X5).2).1.getLastD 0#32 =
          ((sgMacU st.regs.X8 st.regs.X9 di ei st.regs.X5).1 ::
            (sgDePass1 st.regs.X8 st.regs.X9 dr er (sgMacU st.regs.X8 st.regs.X9 di ei
              st.regs.X5).2).1).getLastD 0#32 := by
        cases dr with
        | nil => simp at hdl
        | cons _ _ =>
          cases er with
          | nil => simp at hel
          | cons _ _ => simp [sgDePass1, List.getLastD]
      exact ⟨hmF, hldF, hntF, hnpF, hpcF, h1F.trans h1_1, h2F.trans h2_1, h5F,
        h8F.trans h8_1, h9F.trans h9_1, h10F.trans h10_1, h15F.trans hLast,
        hgmF.trans hgm1, hemF.trans hem1⟩

private theorem sgDeP2Loop_exec :
    ∀ (k : Nat), 1 ≤ k → k ≤ 8 → ∀ (st : BioCoreState) (im : Imem)
      (xs : List (BitVec 32)),
      xs.length = k →
      isCoreStackRange c0S st.regs.X11 k →
      readWords im st.regs.X11 k = xs →
      coreImemLoaded c0S im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x53e#32 → st.regs.X12 = BitVec.ofNat 32 k →
      let ys :=
        if k = 1 then [st.regs.X14]
        else st.regs.X14 :: st.regs.X15 :: List.replicate (k - 2) st.regs.X3
      CoreIoExec (activeCoreId c0S)
        (pureOffsTrace 0 (List.replicate k
          [0x53e, 0x540, 0x542, 0x546, 0x548, 0x54a, 0x54e, 0x552, 0x554, 0x556,
           0x558, 0x55a]).flatten)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          m = writeWords im st.regs.X11 (sgDeAdd xs ys st.regs.X5) ∧
          coreImemLoaded c0S m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x55c#32 ∧
          s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X8 = st.regs.X8 ∧ s.regs.X9 = st.regs.X9 ∧
          s.regs.X10 = st.regs.X10 ∧ s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask) := by
  intro k
  induction k with
  | zero =>
    intro hk
    omega
  | succ m ih =>
    intro hk hle st im xs hxl hO hr hld hnt hnp hpc hcnt
    rcases xs with _ | ⟨xi, xr⟩
    · cases hxl
    rcases st with ⟨pc0, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
      gm, em, tr, pw⟩
    dsimp only [isCoreStackRange] at hO
    dsimp only at hr hnt hnp hpc hcnt ⊢
    subst tr
    subst pw
    subst pc0
    subst y12
    simp only [readWords, List.cons.injEq] at hr
    rcases hr with ⟨hxi, hxr⟩
    have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    let st0 : BioCoreState :=
      ⟨0x53e#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, BitVec.ofNat 32 (m + 1), y13,
        y14, y15⟩, gm, em, false, none⟩
    have hA := coreIoExec_of_slBlock c0S 0x53e 6 sgDeP2AOps st0 im [] sgDe_dec.2.2.2.2.2.2.2.2.1
      hld rfl rfl rfl
      (by
        dsimp only [st0, sgDeP2AOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
          X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3]
        simp only [h0, BitVec.add_zero]
        exact ⟨⟨by omega, hO.2.1⟩, trivial, trivial, trivial, ⟨hO.1, by omega, hO.2.1⟩, trivial,
          trivial⟩)
    dsimp only [st0, sgDeP2AOps, evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg,
      X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hA
    simp only [h0, BitVec.add_zero, hxi,
      show (0x53e#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 =
        0x54e#32 by decide] at hA
    let s1 := xi + y14
    let c1 : BitVec 32 := if s1.ult y14 then 1#32 else 0#32
    let s2 := s1 + y5
    let c2 : BitVec 32 := if s2.ult y5 then 1#32 else 0#32
    let stA : BioCoreState :=
      ⟨0x54e#32, ⟨y1, y2, y3, c1, y5, c2, y7, y8, y9, y10, y11, BitVec.ofNat 32 (m + 1), s2,
        y14, y15⟩, gm, em, false, none⟩
    have hTrStep :
        pureOffsTrace 0 (List.replicate (m + 1)
          [0x53e, 0x540, 0x542, 0x546, 0x548, 0x54a, 0x54e, 0x552, 0x554, 0x556,
           0x558, 0x55a]).flatten =
        pureOffsTrace 0 [0x53e, 0x540, 0x542, 0x546, 0x548, 0x54a] ++
        (pureOffsTrace 0 [0x54e, 0x552, 0x554, 0x556, 0x558] ++
         ([(0x55a#32, .pure)] ++
          pureOffsTrace 0 (List.replicate m
            [0x53e, 0x540, 0x542, 0x546, 0x548, 0x54a, 0x54e, 0x552, 0x554, 0x556,
             0x558, 0x55a]).flatten)) := by
      simp [List.replicate_succ, pureOffsTrace]
    rw [hTrStep]
    refine hA.bind fun sA mA ⟨hsA, hmA, hldA, _, _⟩ => ?_
    have hsA' : sA = stA := hsA
    subst hsA'
    have hB := coreIoExec_of_slBlock c0S 0x54e 5 sgDeP2BOps stA mA [] sgDe_dec.2.2.2.2.2.2.2.2.2.1
      hldA rfl rfl rfl
      (by
        dsimp [stA, sgDeP2BOps, SLBlockPre, MiniPre, execMini]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [stA, sgDeP2BOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
      X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hB
    simp only [h4, hm1, BitVec.zero_add,
      show (0x54e#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x55a#32 by decide,
      bv32_ofNat_sub1 (m + 1) hk (by omega), Nat.add_sub_cancel] at hB
    let stB : BioCoreState :=
      ⟨0x55a#32, ⟨y1, y2, y3, c1, c1 + c2, c2, y7, y8, y9, y10, y11 + 4#32, BitVec.ofNat 32 m, s2,
        y15, y3⟩, gm, em, false, none⟩
    refine hB.bind fun sB mB ⟨hsB, hmB, hldB, _, _⟩ => ?_
    have hsB' : sB = stB := hsB
    subst hsB'
    have hmB' : mB = im.writeWord (y11.extractLsb' 2 10) s2 := hmB.trans hmA
    have hBr := coreIoExec_branch c0S 0x55a 1 .x12 .x0 (-28) 2 0x53e#32 0x55c#32 stB mB
      sgDe_dec.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hldB rfl rfl rfl
    refine hBr.bind fun s2' m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
    dsimp only [stB, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs2
    have hm2' : m2 = im.writeWord (y11.extractLsb' 2 10) s2 := hm2.trans hmB'
    cases m with
    | zero =>
      cases xr with
      | cons _ _ => simp at hxl
      | nil =>
        have hs2z : s2' =
            ⟨0x55c#32, ⟨y1, y2, y3, c1, c1 + c2, c2, y7, y8, y9, y10, y11 + 4#32,
              BitVec.ofNat 32 0, s2, y15, y3⟩, gm, em, false, none⟩ := by
          simpa only [show (BitVec.ofNat 32 0 != 0#32) = false by decide, Bool.false_eq_true,
            ↓reduceIte] using hs2
        refine .nil fun s m ⟨hs, hm⟩ => ?_
        subst hs
        subst hm
        refine ⟨hm2', hld2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hs2z]
    | succ m' =>
      have hne0 : (BitVec.ofNat 32 (m' + 1) != 0#32) = true := by
        simp only [bne_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this
        omega
      have hs2s : s2' =
          ⟨0x53e#32, ⟨y1, y2, y3, c1, c1 + c2, c2, y7, y8, y9, y10, y11 + 4#32,
            BitVec.ofNat 32 (m' + 1), s2, y15, y3⟩, gm, em, false, none⟩ := by
        simpa only [hne0, ↓reduceIte] using hs2
      have hO4 : (y11 + 4#32).toNat = y11.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hRead' : readWords m2 (y11 + 4#32) (m' + 1) = xr := by
        rw [hm2', ← hxr]
        apply readWords_eq_of_agreeOutside
          (lo := y11.toNat / 4) (hi := y11.toNat / 4 + 1)
        · exact imemAgreeOutside_writeWord
            (by
              simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              omega)
            (by
              simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              omega) _
        · omega
        · omega
        · right
          omega
      have hRec := ih (by omega) (by omega) s2' m2 xr (by simpa using hxl)
        (by
          rw [hs2s]
          dsimp only [isCoreStackRange]
          exact ⟨by omega, by omega, by omega⟩)
        (by
          rw [hs2s]
          exact hRead') hld2 (by rw [hs2s]) (by rw [hs2s]) (by rw [hs2s]) (by rw [hs2s])
      refine hRec.conseq (fun _ _ h => h) fun sF mF hF => ?_
      rcases hF with ⟨hmF, hldF, hntF, hnpF, hpcF, h1F, h2F, h8F, h9F, h10F, hgmF, hemF⟩
      rw [hs2s] at hmF h1F h2F h8F h9F h10F hgmF hemF
      dsimp only at hmF h1F h2F h8F h9F h10F hgmF hemF
      rw [hm2'] at hmF
      have hYs :
          (if m' + 1 = 1 then [y15] else y15 :: y3 :: List.replicate (m' + 1 - 2) y3) =
          y15 :: List.replicate m' y3 := by
        cases m' with
        | zero => rfl
        | succ m'' => simp [List.replicate_succ]
      rw [hYs] at hmF
      have hIfNe : (m' + 1 + 1 = 1) = False := eq_false (by omega)
      simp only [hIfNe, ↓reduceIte, sgDeAdd, writeWords]
      exact ⟨hmF, hldF, hntF, hnpF, hpcF, h1F, h2F, h8F, h9F, h10F, hgmF, hemF⟩

@[expose] public section

/-- **Core 0 `sg_update_de` (`0x04c0 -> ret`):** computes `out = sgUpdateDeBv u v d e` at `a0`,
reading `d` at `sp + a3` and `e` at `sp + a3 + 32` (in-place safe when `a0 = sp + a3` or
disjoint from both `d` and `e`). Preserves `ra, sp, s0, s1, a0, x26, x27` and all IMEM outside
`a0[0..7]`. -/
theorem sg_update_de_exec (st0 : BioCoreState) (im0 : Imem) (d e : List (BitVec 32))
    (hload : coreImemLoaded ⟨0, by decide⟩ im0) (hnt : st0.trapped =
      false) (hnp : st0.pendingWb = none)
    (hpc : st0.pc = 0x4c0#32)
    (hD : isLocalWordRange (st0.regs.X2 + st0.regs.X13) 8)
    (hE : isLocalWordRange (st0.regs.X2 + st0.regs.X13 + 32#32) 8)
    (hO : isCoreStackRange ⟨0, by decide⟩ st0.regs.X10 8)
    (hAlD : st0.regs.X10 = st0.regs.X2 + st0.regs.X13 ∨
      rangesDisjoint st0.regs.X10 32 (st0.regs.X2 + st0.regs.X13) 32)
    (hAlE : st0.regs.X10 = st0.regs.X2 + st0.regs.X13 + 32#32 ∨
      rangesDisjoint st0.regs.X10 32 (st0.regs.X2 + st0.regs.X13 + 32#32) 32)
    (hrD : readWords im0 (st0.regs.X2 + st0.regs.X13) 8 = d)
    (hrE : readWords im0 (st0.regs.X2 + st0.regs.X13 + 32#32) 8 = e) :
    CoreIoExec (activeCoreId ⟨0, by decide⟩) sgUpdateDeTr
      (fun s m => s = st0 ∧ m = im0)
      (fun s m =>
        readWords m st0.regs.X10 8 = sgUpdateDeBv st0.regs.X8 st0.regs.X9 d e ∧
        imemAgreeOutside im0 m (st0.regs.X10.toNat / 4) (st0.regs.X10.toNat / 4 + 8) ∧
        coreImemLoaded ⟨0, by decide⟩ m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st0.regs.X1 &&& ~~~1#32 ∧
        s.regs.X1 = st0.regs.X1 ∧ s.regs.X2 = st0.regs.X2 ∧
        s.regs.X8 = st0.regs.X8 ∧ s.regs.X9 = st0.regs.X9 ∧
        s.regs.X10 = st0.regs.X10 ∧ s.gpioMask = st0.gpioMask ∧ s.eventMask = st0.eventMask) := by
  have hdLen : d.length = 8 := by rw [← hrD, readWords_length]
  have heLen : e.length = 8 := by rw [← hrE, readWords_length]
  rcases st0 with ⟨pc0, ⟨y1, sp, y3, y4, y5, y6, y7, u, v, dst, y11, y12, ofs, y14, y15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hD hE hO hAlD hAlE hrD hrE ⊢
  subst tr
  subst pw
  subst pc0
  let dPtr := sp + ofs
  let ePtr := dPtr + 32#32
  let st0 : BioCoreState :=
    ⟨0x4c0#32, ⟨y1, sp, y3, y4, y5, y6, y7, u, v, dst, y11, y12, ofs, y14, y15⟩, gm, em, false,
      none⟩
  have hInit := coreIoExec_of_slBlock c0S 0x4c0 5 sgDeInitOps st0 im0 [] sgDe_dec.1
    hload rfl rfl rfl
    (by
      dsimp [st0, sgDeInitOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st0, sgDeInitOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hInit
  simp only [show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 by decide,
    show (0x4c0#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 = 0x4ce#32 by decide,
    BitVec.zero_add] at hInit
  have hTr : sgUpdateDeTr =
      pureOffsTrace 0 [0x4c0, 0x4c4, 0x4c8, 0x4ca, 0x4cc] ++
      (pureOffsTrace 0 (List.replicate 8
          [0x4ce, 0x4d0, 0x4d2, 0x4d6, 0x4da, 0x4de, 0x4e2, 0x4e4, 0x4e6, 0x4ea,
           0x4ec, 0x4ee, 0x4f2, 0x4f6, 0x4f8, 0x4fa, 0x4fc, 0x4fe, 0x502, 0x504, 0x506]).flatten ++
       (pureOffsTrace 0 [0x50a, 0x50e, 0x510, 0x512, 0x516, 0x518, 0x51c] ++
        (pureOffsTrace 0 [0x51e, 0x522, 0x526, 0x528, 0x52a, 0x52c] ++
         (pureOffsTrace 0 [0x52e, 0x530, 0x534, 0x538, 0x53c] ++
          (pureOffsTrace 0 (List.replicate 8
              [0x53e, 0x540, 0x542, 0x546, 0x548, 0x54a, 0x54e, 0x552, 0x554, 0x556,
               0x558, 0x55a]).flatten ++
           [(0x55c#32, .pure)]))))) := by
    simp only [sgUpdateDeTr, pureOffsTrace, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append]
  rw [hTr]
  refine hInit.bind fun sI mI ⟨hsI, hmI, hldI, _, _⟩ => ?_
  rw [hmI] at hldI ⊢
  let stI : BioCoreState :=
    ⟨0x4ce#32, ⟨y1, sp, y3, y4, 0#32, 8#32, dst, u, v, dst, dPtr, ePtr, ofs, y14, y15⟩,
      gm, em, false, none⟩
  have hsI' : sI = stI := hsI
  subst hsI'
  have hP1 := sgDeP1Loop_exec 8 (by decide) (by decide) stI im0 d e hdLen heLen
    hD hE hO hAlD hAlE hrD hrE hldI rfl rfl rfl rfl
  refine hP1.bind fun sP1 mP1 h1 => ?_
  rcases h1 with ⟨hmP1, hldP1, hntP1, hnpP1, hpcP1, hp1x1, hp1x2, hp1x5, hp1x8, hp1x9, hp1x10,
    hp1x15, hp1gm, hp1em⟩
  dsimp only [stI] at hmP1 hp1x1 hp1x2 hp1x5 hp1x8 hp1x9 hp1x10 hp1x15 hp1gm hp1em
  rcases hp1Eq : sgDePass1 u v d e 0#32 with ⟨aRaw, t0⟩
  rw [hp1Eq] at hmP1 hp1x5 hp1x15
  have haLen : aRaw.length = 8 := by
    have := sgDePass1_len u v d e 0#32 (by omega)
    rw [hp1Eq, hdLen] at this
    exact this
  rcases aRaw with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases haLen
  have ha7 : sP1.regs.X15 = a7 := by simpa [List.getLastD] using hp1x15
  rcases sP1 with ⟨pcP1, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩,
    pgm, pem, ptr, ppw⟩
  dsimp only at hntP1 hnpP1 hpcP1 hp1x1 hp1x2 hp1x5 hp1x8 hp1x9 hp1x10 ha7 hp1gm hp1em ⊢
  subst ptr
  subst ppw
  subst pcP1
  subst p1
  subst p2
  subst p5
  subst p8
  subst p9
  subst p10
  subst p15
  subst pgm
  subst pem
  let stP1 : BioCoreState :=
    ⟨0x50a#32, ⟨y1, sp, p3, p4, t0, p6, p7, u, v, dst, p11, p12, p13, p14, a7⟩, gm, em, false, none⟩
  have hO28 : isCoreStackAddr c0S (dst + 28#32) := stackAddr_of_range hO ⟨7, by decide⟩
  have hMA := coreIoExec_of_slBlock c0S 0x50a 7 sgDeMidAOps stP1 mP1 [] sgDe_dec.2.2.2.2.2.1
    hldP1 rfl rfl rfl
    (by
      dsimp [stP1, sgDeMidAOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [stP1, sgDeMidAOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMA
  simp only [show (8 : Int64).toBitVec.setWidth 32 = 8#32 by decide,
    show (1 : Int64).toBitVec.toNat = 1 by decide,
    show (31 : Int64).toBitVec.toNat = 31 by decide,
    BitVec.zero_add,
    show (0x50a#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 4#32 + 2#32 =
      0x51e#32 by decide] at hMA
  refine hMA.bind fun sMA mMA ⟨hsMA, hmMA, hldMA, _, _⟩ => ?_
  rw [hmMA] at hldMA ⊢
  let q0 := (t0 <<< 1) ||| a7.ushiftRight 31
  let b30 := (a7 <<< 1).ushiftRight 31
  let stMA : BioCoreState :=
    ⟨0x51e#32, ⟨y1, sp, p3, p4, q0, p6, p7, u, v, dst, dst, 8#32, b30, p14, a7 <<< 1⟩,
      gm, em, false, none⟩
  have hsMA' : sMA = stMA := hsMA
  subst hsMA'
  have hMB := coreIoExec_of_slBlock c0S 0x51e 6 sgDeMidBOps stMA mP1 [] sgDe_dec.2.2.2.2.2.2.1
    hldMA rfl rfl rfl
    (by
      dsimp only [stMA, sgDeMidBOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
      simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 by decide]
      exact ⟨trivial, trivial, trivial, trivial, trivial, hO28, trivial⟩)
  dsimp only [stMA, sgDeMidBOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMB
  simp only [show (1 : Int64).toBitVec.setWidth 32 = 1#32 by decide,
    show (28 : Int64).toBitVec.setWidth 32 = 28#32 by decide,
    show (1 : Int64).toBitVec.toNat = 1 by decide,
    show (31 : Int64).toBitVec.toNat = 31 by decide,
    show (0x51e#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      0x52e#32 by decide] at hMB
  refine hMB.bind fun sMB mMB ⟨hsMB, hmMB, hldMB, _, _⟩ => ?_
  let addP := b30 ^^^ 1#32
  let q := q0 - addP
  let a7' := ((a7 <<< 1).ushiftRight 1) ||| (addP <<< 31)
  let stMB : BioCoreState :=
    ⟨0x52e#32, ⟨y1, sp, p3, p4, q, p6, p7, u, v, dst, dst, 8#32, addP <<< 31, p14, a7'⟩,
      gm, em, false, none⟩
  have hsMB' : sMB = stMB := hsMB
  subst hsMB'
  have hMC := coreIoExec_of_slBlock c0S 0x52e 5 sgDeMidCOps stMB mMB [] sgDe_dec.2.2.2.2.2.2.2.1
    hldMB rfl rfl rfl
    (by
      dsimp [stMB, sgDeMidCOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [stMB, sgDeMidCOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMC
  simp only [show (19 : Int64).toBitVec.setWidth 32 = 19#32 by decide,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
    show (31 : Int64).toBitVec.toNat = 31 by decide,
    BitVec.zero_add, rvMulh_eq_bv32Mulh,
    show (0x52e#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 = 0x53e#32 by decide] at hMC
  refine hMC.bind fun sMC mMC ⟨hsMC, hmMC, hldMC, _, _⟩ => ?_
  rw [hmMC] at hldMC ⊢
  let m0 := q * 19#32
  let m1 := bv32Mulh q 19#32
  let sg := m1.sshiftRight 31
  let stMC : BioCoreState :=
    ⟨0x53e#32, ⟨y1, sp, sg, p4, 0#32, p6, p7, u, v, dst, dst, 8#32, 19#32, m0, m1⟩,
      gm, em, false, none⟩
  have hsMC' : sMC = stMC := hsMC
  subst hsMC'
  have hReadMB : readWords mMB dst 8 = [a0, a1, a2, a3, a4, a5, a6, a7'] := by
    rw [hmMB, readWords_writeWord_at7 mP1 dst a7' hO.2.1 hO.2.2, hmP1]
    dsimp only
    have hr : readWords (writeWords im0 dst [a0, a1, a2, a3, a4, a5, a6, a7]) dst 8 =
        [a0, a1, a2, a3, a4, a5, a6, a7] :=
      readWords_writeWords_same im0 dst [a0, a1, a2, a3, a4, a5, a6, a7] hO.2.1 hO.2.2
    rw [hr]
    rfl
  have hP2 := sgDeP2Loop_exec 8 (by decide) (by decide) stMC mMB [a0, a1, a2, a3, a4, a5, a6, a7']
    rfl hO hReadMB hldMC rfl rfl rfl rfl
  refine hP2.bind fun sP2 mP2 h2 => ?_
  rcases h2 with ⟨hmP2, hldP2, hntP2, hnpP2, hpcP2, hp2x1, hp2x2, hp2x8, hp2x9, hp2x10,
    hp2gm, hp2em⟩
  dsimp only [stMC] at hmP2 hp2x1 hp2x2 hp2x8 hp2x9 hp2x10 hp2gm hp2em
  have hRet := coreIoExec_ret c0S 0x55c sP2 mP2 sgDe_dec.2.2.2.2.2.2.2.2.2.2.2
    hldP2 hntP2 hnpP2 hpcP2
  refine hRet.conseq (fun _ _ h => h) fun sF mF ⟨hsF, hmF, hldF, hntF, hnpF⟩ => ?_
  subst hsF
  rw [hmF] at hldF ⊢
  dsimp only [isCoreStackRange] at hO
  have hDeEq : sgUpdateDeBv u v d e =
      sgDeAdd [a0, a1, a2, a3, a4, a5, a6, a7'] [m0, m1, sg, sg, sg, sg, sg, sg] 0#32 := by
    unfold sgUpdateDeBv
    rw [hp1Eq]
  have hmP2' : mP2 = writeWords mMB dst (sgUpdateDeBv u v d e) := by
    rw [hmP2, hDeEq]
    rfl
  have hDeLen : (sgUpdateDeBv u v d e).length = 8 := by
    rw [hDeEq]
    rfl
  have hReadOut : readWords mP2 dst 8 = sgUpdateDeBv u v d e := by
    rw [hmP2']
    have hr := readWords_writeWords_same mMB dst (sgUpdateDeBv u v d e) hO.2.1
      (by
        rw [hDeLen]
        exact hO.2.2)
    simpa [hDeLen] using hr
  have hAg1 : imemAgreeOutside im0 mP1 (dst.toNat / 4) (dst.toNat / 4 + 8) := by
    rw [hmP1]
    dsimp only
    exact imemAgreeOutside_writeWords hO.2.1 (by omega)
      (by
        simp only [List.length_cons, List.length_nil]
        omega) hO.2.2
  have hAg2 : imemAgreeOutside mP1 mMB (dst.toNat / 4) (dst.toNat / 4 + 8) := by
    rw [hmMB]
    have hto : (dst + 28#32).toNat = dst.toNat + 28 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact imemAgreeOutside_writeWord
      (by
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hto]
        omega)
      (by
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hto]
        omega) _
  have hAg3 : imemAgreeOutside mMB mP2 (dst.toNat / 4) (dst.toNat / 4 + 8) := by
    rw [hmP2']
    exact imemAgreeOutside_writeWords hO.2.1 (by omega) (by
      rw [hDeLen]
      omega)
      (by
        rw [hDeLen]
        exact hO.2.2)
  exact ⟨hReadOut, imemAgreeOutside_trans hAg1 (imemAgreeOutside_trans hAg2 hAg3), hldF, hntF,
    hnpF, (by
      dsimp only
      rw [hp2x1]), hp2x1, hp2x2, hp2x8, hp2x9, hp2x10, hp2gm, hp2em⟩

end

/-! ## 4. Core 1 `sg_limb0_reg` (`0x0410 -> ret`), `sg_update_fg` (`0x0440`) -/
-- `sg_update_fg8` (`0x043e`)

private noncomputable def sgLimb0RegOps : List (Nat × MiniOp × Nat) :=
  [(0x410, .bin .mul .x15 .x8 .x5, 4),
   (0x414, .bin .mulhsu .x3 .x8 .x5, 4),
   (0x418, .bin .mul .x13 .x9 .x6, 4),
   (0x41c, .bin .mulhsu .x4 .x9 .x6, 4),
   (0x420, .bin .add .x15 .x15 .x13, 2),
   (0x422, .bin .add .x3 .x3 .x4, 2),
   (0x424, .bin .sltu .x13 .x15 .x13, 4),
   (0x428, .bin .mul .x14 .x8 .x7, 4),
   (0x42c, .bin .add .x3 .x3 .x13, 2),
   (0x42e, .bin .add .x14 .x14 .x3, 2),
   (0x430, .bin .mul .x13 .x9 .x10, 4),
   (0x434, .imm .srli .x15 .x15 30, 2),
   (0x436, .bin .add .x13 .x13 .x14, 2),
   (0x438, .imm .slli .x13 .x13 2, 2),
   (0x43a, .bin .or .x13 .x13 .x15, 2)]

private noncomputable def sgFgInitOps : List (Nat × MiniOp × Nat) :=
  [(0x440, .imm .addi .x11 .x2 80, 2),
   (0x442, .imm .addi .x12 .x2 116, 2),
   (0x444, .imm .addi .x5 .x0 0, 2),
   (0x446, .imm .addi .x7 .x0 (-1), 2)]

private noncomputable def sgFgHeadOps : List (Nat × MiniOp × Nat) :=
  [(0x448, .lw .x13 .x11 0, 2),
   (0x44a, .lw .x14 .x12 0, 2),
   (0x44c, .bin .mul .x15 .x8 .x13, 4)]

private noncomputable def sgFgMulUOps : List (Nat × MiniOp × Nat) :=
  [(0x454, .bin .mulhsu .x3 .x8 .x13, 4),
   (0x458, .bin .mulhsu .x4 .x9 .x14, 4)]

private noncomputable def sgFgMulSOps : List (Nat × MiniOp × Nat) :=
  [(0x4a0, .bin .mulh .x3 .x8 .x13, 4),
   (0x4a4, .bin .mulh .x4 .x9 .x14, 4)]

private noncomputable def sgFgJoinAOps : List (Nat × MiniOp × Nat) :=
  [(0x45c, .bin .mul .x13 .x9 .x14, 4),
   (0x460, .bin .add .x15 .x15 .x13, 2),
   (0x462, .imm .addi .x11 .x11 4, 2),
   (0x464, .bin .sltu .x13 .x15 .x13, 4),
   (0x468, .bin .add .x15 .x15 .x5, 2),
   (0x46a, .imm .addi .x12 .x12 4, 2),
   (0x46c, .bin .sltu .x14 .x15 .x5, 4)]

private noncomputable def sgFgJoinBOps : List (Nat × MiniOp × Nat) :=
  [(0x470, .imm .srai .x5 .x5 31, 4),
   (0x474, .bin .add .x3 .x3 .x4, 2),
   (0x476, .bin .add .x5 .x5 .x3, 2),
   (0x478, .bin .add .x5 .x5 .x13, 2),
   (0x47a, .bin .add .x5 .x5 .x14, 2)]

private noncomputable def sgFgStoreOps : List (Nat × MiniOp × Nat) :=
  [(0x480, .imm .slli .x13 .x15 2, 4),
   (0x484, .bin .or .x13 .x13 .x7, 4),
   (0x488, .sw .x13 .x10 0, 2),
   (0x48a, .imm .addi .x10 .x10 4, 2)]

private noncomputable def sgFgTailOps : List (Nat × MiniOp × Nat) :=
  [(0x48c, .imm .srli .x7 .x15 30, 4),
   (0x490, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def sgFgEpiOps : List (Nat × MiniOp × Nat) :=
  [(0x496, .imm .slli .x5 .x5 2, 2),
   (0x498, .bin .or .x15 .x7 .x5, 4),
   (0x49c, .sw .x15 .x10 0, 2)]

private theorem sgC1_dec :
    decodeSLBlock c1S 0x410 15 = some sgLimb0RegOps ∧
    checkRetAt c1S 0x43c = true ∧
    decodeSLBlock c1S 0x43e 1 = some [(0x43e, .imm .addi .x6 .x0 8, 2)] ∧
    decodeSLBlock c1S 0x440 4 = some sgFgInitOps ∧
    decodeSLBlock c1S 0x448 3 = some sgFgHeadOps ∧
    checkBranchAt c1S 0x450 0 .x6 .x0 80 4 = true ∧
    decodeSLBlock c1S 0x454 2 = some sgFgMulUOps ∧
    decodeSLBlock c1S 0x4a0 2 = some sgFgMulSOps ∧
    checkJalAt c1S 0x4a8 .x0 (-76) 2 = true ∧
    decodeSLBlock c1S 0x45c 7 = some sgFgJoinAOps ∧
    decodeSLBlock c1S 0x470 5 = some sgFgJoinBOps ∧
    checkBranchAt c1S 0x47c 2 .x7 .x0 16 4 = true ∧
    decodeSLBlock c1S 0x480 4 = some sgFgStoreOps ∧
    decodeSLBlock c1S 0x48c 2 = some sgFgTailOps ∧
    checkBranchAt c1S 0x492 3 .x6 .x0 (-74) 4 = true ∧
    decodeSLBlock c1S 0x496 3 = some sgFgEpiOps ∧
    checkRetAt c1S 0x49e = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel⟩

@[expose] public section

/-- **Core 1 `sg_limb0_reg` (`0x0410 -> ret`):** computes `a3 = sgLimb0 s0 s1 t0 t2 t1 a0`
with zero memory accesses, preserving `ra, sp, t0, t1, t2, s0, s1, a0, a1, a2, x26, x27, im0`. -/
theorem sg_limb0_reg_exec (st0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded ⟨1, by decide⟩ im0) (hnt : st0.trapped = false)
    (hnp : st0.pendingWb = none) (hpc : st0.pc = 0x410#32) :
    CoreIoExec (activeCoreId ⟨1, by decide⟩) sgLimb0RegTr
      (fun s m => s = st0 ∧ m = im0)
      (fun s m =>
        m = im0 ∧ coreImemLoaded ⟨1, by decide⟩ m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st0.regs.X1 &&& ~~~1#32 ∧
        s.regs.X1 = st0.regs.X1 ∧ s.regs.X2 = st0.regs.X2 ∧
        s.regs.X5 = st0.regs.X5 ∧ s.regs.X6 = st0.regs.X6 ∧ s.regs.X7 = st0.regs.X7 ∧
        s.regs.X8 = st0.regs.X8 ∧ s.regs.X9 = st0.regs.X9 ∧
        s.regs.X10 = st0.regs.X10 ∧ s.regs.X11 = st0.regs.X11 ∧ s.regs.X12 = st0.regs.X12 ∧
        s.regs.X13 = sgLimb0 st0.regs.X8 st0.regs.X9 st0.regs.X5 st0.regs.X7
          st0.regs.X6 st0.regs.X10 ∧
        s.gpioMask = st0.gpioMask ∧ s.eventMask = st0.eventMask) := by
  rcases st0 with ⟨pc0, ⟨y1, y2, y3, y4, f0, g0, f1, u, v, g1, y11, y12, y13, y14, y15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢
  subst tr
  subst pw
  subst pc0
  let st0 : BioCoreState :=
    ⟨0x410#32, ⟨y1, y2, y3, y4, f0, g0, f1, u, v, g1, y11, y12, y13, y14, y15⟩, gm, em, false, none⟩
  have hBlk := coreIoExec_of_slBlock c1S 0x410 15 sgLimb0RegOps st0 im0 [] sgC1_dec.1
    hload rfl rfl rfl
    (by
      dsimp [st0, sgLimb0RegOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st0, sgLimb0RegOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hBlk
  simp only [rvMulhsu_eq_bv32Mulhsu,
    show (30 : Int64).toBitVec.toNat = 30 by decide,
    show (2 : Int64).toBitVec.toNat = 2 by decide,
    show (0x410#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 +
      2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x43c#32 by decide] at hBlk
  have hTr : sgLimb0RegTr =
      pureOffsTrace 0 [0x410, 0x414, 0x418, 0x41c, 0x420, 0x422, 0x424, 0x428,
        0x42c, 0x42e, 0x430, 0x434, 0x436, 0x438, 0x43a] ++ [(0x43c#32, .pure)] := rfl
  rw [hTr]
  refine hBlk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  have hpc1 : s1.pc = 0x43c#32 := by rw [hs1]
  have hRet := coreIoExec_ret c1S 0x43c s1 m1 sgC1_dec.2.1 hld1 hnt1 hnp1 hpc1
  refine hRet.conseq (fun _ _ h => h) fun sF mF ⟨hsF, hmF, hldF, hntF, hnpF⟩ => ?_
  subst hsF
  subst hmF
  rw [hm1] at hldF ⊢
  rw [hs1]
  dsimp only
  have hOut : ((v * g1 + (u * f1 + (bv32Mulhsu u f0 + bv32Mulhsu v g0 +
      if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32))) <<< 2) |||
      (u * f0 + v * g0).ushiftRight 30 = sgLimb0 u v f0 f1 g0 g1 := by
    unfold sgLimb0
    dsimp only
    congr 2
    rw [BitVec.add_comm (v * g1), BitVec.add_assoc (u * f1), BitVec.add_comm _ (v * g1),
      ← BitVec.add_assoc]
  exact ⟨rfl, hldF, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hOut,
    rfl, rfl⟩

end

private theorem sgFgIter_exec (st : BioCoreState) (im : Imem) (cnt : Nat) (isFirst : Bool)
    (h8 : cnt ≤ 8)
    (hld : coreImemLoaded c1S im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x448#32) (hcnt : st.regs.X6 = BitVec.ofNat 32 cnt)
    (hFirst : isFirst = true → st.regs.X7 = 0xffffffff#32)
    (hNonFirst : isFirst = false → st.regs.X7.toNat < 4)
    (hF : isLocalWordAddr st.regs.X11) (hG : isLocalWordAddr st.regs.X12)
    (hO : isFirst = false → isCoreStackAddr c1S st.regs.X10) :
    let fi := im.readWord (st.regs.X11.extractLsb' 2 10)
    let gi := im.readWord (st.regs.X12.extractLsb' 2 10)
    let res := if cnt = 0 then sgMacS st.regs.X8 st.regs.X9 fi gi st.regs.X5
               else sgMacU st.regs.X8 st.regs.X9 fi gi st.regs.X5
    let mulOffs := if cnt = 0 then [0x4a0, 0x4a4, 0x4a8] else [0x454, 0x458]
    let stOffs := if isFirst then [] else [0x480, 0x484, 0x488, 0x48a]
    let tr := pureOffsTrace 0 ([0x448, 0x44a, 0x44c, 0x450] ++ mulOffs ++
      [0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476, 0x478, 0x47a, 0x47c] ++
      stOffs ++ [0x48c, 0x490, 0x492])
    CoreIoExec (activeCoreId c1S) tr
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = (if isFirst then im
             else im.writeWord (st.regs.X10.extractLsb' 2 10) ((res.1 <<< 2) ||| st.regs.X7)) ∧
        coreImemLoaded c1S m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if cnt = 0 then 0x496#32 else 0x448#32) ∧
        s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧
        s.regs.X5 = res.2 ∧ s.regs.X6 = BitVec.ofNat 32 cnt + 0xffffffff#32 ∧
        s.regs.X7 = res.1.ushiftRight 30 ∧ s.regs.X8 = st.regs.X8 ∧ s.regs.X9 = st.regs.X9 ∧
        s.regs.X10 = (if isFirst then st.regs.X10 else st.regs.X10 + 4#32) ∧
        s.regs.X11 = st.regs.X11 + 4#32 ∧ s.regs.X12 = st.regs.X12 + 4#32 ∧
        s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask) := by
  rcases st with ⟨pc0, ⟨y1, y2, y3, y4, y5, y6, y7, u, v, y10, y11, y12, y13, y14, y15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hcnt hFirst hNonFirst hF hG hO ⊢
  subst tr
  subst pw
  subst pc0
  subst y6
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  let fi := im.readWord (y11.extractLsb' 2 10)
  let gi := im.readWord (y12.extractLsb' 2 10)
  let st0 : BioCoreState :=
    ⟨0x448#32, ⟨y1, y2, y3, y4, y5, BitVec.ofNat 32 cnt, y7, u, v, y10, y11, y12, y13, y14, y15⟩,
      gm, em, false, none⟩
  have hHd := coreIoExec_of_slBlock c1S 0x448 3 sgFgHeadOps st0 im [] sgC1_dec.2.2.2.2.1
    hld rfl rfl rfl
    (by
      dsimp only [st0, sgFgHeadOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      simp only [h0, BitVec.add_zero]
      exact ⟨hF, hG, trivial, trivial⟩)
  dsimp only [st0, sgFgHeadOps, evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hHd
  simp only [h0, BitVec.add_zero,
    show (0x448#32 : BitVec 32) + 2#32 + 2#32 + 4#32 = 0x450#32 by decide] at hHd
  let stH : BioCoreState :=
    ⟨0x450#32, ⟨y1, y2, y3, y4, y5, BitVec.ofNat 32 cnt, y7, u, v, y10, y11, y12, fi, gi, u * fi⟩,
      gm, em, false, none⟩
  have hBr0 := coreIoExec_branch c1S 0x450 0 .x6 .x0 80 4 0x4a0#32 0x454#32 stH im
    sgC1_dec.2.2.2.2.2.1 (by decide) (by decide) hld rfl rfl rfl
  let gpVal := if cnt = 0 then bv32Mulh u fi else bv32Mulhsu u fi
  let tpVal := if cnt = 0 then bv32Mulh v gi else bv32Mulhsu v gi
  let stJ : BioCoreState :=
    ⟨0x45c#32, ⟨y1, y2, gpVal, tpVal, y5, BitVec.ofNat 32 cnt, y7, u, v, y10, y11, y12, fi, gi,
      u * fi⟩, gm, em, false, none⟩
  have hMul : CoreIoExec (activeCoreId c1S)
      (pureOffsTrace 0 ([0x450] ++ if cnt = 0 then [0x4a0, 0x4a4, 0x4a8] else [0x454, 0x458]))
      (fun s m => s = stH ∧ m = im) (fun s m => s = stJ ∧ m = im) := by
    cases cnt with
    | zero =>
      have hTrM : pureOffsTrace 0 ([0x450] ++ [0x4a0, 0x4a4, 0x4a8]) =
          [(0x450#32, .pure)] ++ (pureOffsTrace 0 [0x4a0, 0x4a4] ++ [(0x4a8#32, .pure)]) := rfl
      simp only [↓reduceIte, hTrM]
      refine hBr0.bind fun s1 m1 ⟨hs1, hm1', hld1, _, _⟩ => ?_
      rw [hm1'] at hld1 ⊢
      dsimp only [stH, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs1
      simp only [show ((BitVec.ofNat 32 0) == 0#32) = true by decide, ↓reduceIte] at hs1
      let st1 : BioCoreState :=
        ⟨0x4a0#32, ⟨y1, y2, y3, y4, y5, BitVec.ofNat 32 0, y7, u, v, y10, y11, y12, fi, gi, u * fi⟩,
          gm, em, false, none⟩
      have hs1' : s1 = st1 := hs1
      subst hs1'
      have hMS := coreIoExec_of_slBlock c1S 0x4a0 2 sgFgMulSOps st1 im []
        sgC1_dec.2.2.2.2.2.2.2.1 hld1 rfl rfl rfl
        (by
          dsimp [st1, sgFgMulSOps, SLBlockPre, MiniPre, execMini]
          exact ⟨trivial, trivial, trivial⟩)
      dsimp only [st1, sgFgMulSOps, evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMS
      simp only [rvMulh_eq_bv32Mulh,
        show (0x4a0#32 : BitVec 32) + 4#32 + 4#32 = 0x4a8#32 by decide] at hMS
      refine hMS.bind fun s2 m2 ⟨hs2, hm2', hld2, _, _⟩ => ?_
      rw [hm2'] at hld2 ⊢
      let st2 : BioCoreState :=
        ⟨0x4a8#32, ⟨y1, y2, bv32Mulh u fi, bv32Mulh v gi, y5, BitVec.ofNat 32 0, y7, u, v, y10,
          y11, y12, fi, gi, u * fi⟩, gm, em, false, none⟩
      have hs2' : s2 = st2 := hs2
      subst hs2'
      have hJ := coreIoExec_jal c1S 0x4a8 .x0 (-76) 2 0x4aa#32 0x45c#32 st2 im
        sgC1_dec.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld2 rfl rfl rfl
      refine hJ.conseq (fun _ _ h => h) fun s3 m3 ⟨hs3, hm3', _, _, _⟩ => ?_
      exact ⟨by simpa [st2, stJ, gpVal, tpVal, X25519_1Bio.setSReg] using hs3, hm3'⟩
    | succ c' =>
      have hne : (BitVec.ofNat 32 (c' + 1) == 0#32) = false := by
        have hcc : c' = 0 ∨ c' = 1 ∨ c' = 2 ∨ c' = 3 ∨ c' = 4 ∨ c' = 5 ∨ c' = 6 ∨ c' = 7 := by omega
        rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hTrM : pureOffsTrace 0 ([0x450] ++ [0x454, 0x458]) =
          [(0x450#32, .pure)] ++ pureOffsTrace 0 [0x454, 0x458] := rfl
      simp only [Nat.succ_ne_zero, ↓reduceIte, hTrM]
      refine hBr0.bind fun s1 m1 ⟨hs1, hm1', hld1, _, _⟩ => ?_
      rw [hm1'] at hld1 ⊢
      dsimp only [stH, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs1
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hs1
      let st1 : BioCoreState :=
        ⟨0x454#32, ⟨y1, y2, y3, y4, y5, BitVec.ofNat 32 (c' + 1), y7, u, v, y10, y11, y12, fi, gi,
          u * fi⟩, gm, em, false, none⟩
      have hs1' : s1 = st1 := hs1
      subst hs1'
      have hMU := coreIoExec_of_slBlock c1S 0x454 2 sgFgMulUOps st1 im []
        sgC1_dec.2.2.2.2.2.2.1 hld1 rfl rfl rfl
        (by
          dsimp [st1, sgFgMulUOps, SLBlockPre, MiniPre, execMini]
          exact ⟨trivial, trivial, trivial⟩)
      dsimp only [st1, sgFgMulUOps, evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMU
      simp only [rvMulhsu_eq_bv32Mulhsu,
        show (0x454#32 : BitVec 32) + 4#32 + 4#32 = 0x45c#32 by decide] at hMU
      refine hMU.conseq (fun _ _ h => h) fun s2 m2 ⟨hs2, hm2', _, _, _⟩ => ?_
      exact ⟨by simpa [stJ, gpVal, tpVal] using hs2, hm2'⟩
  have hJA := coreIoExec_of_slBlock c1S 0x45c 7 sgFgJoinAOps stJ im []
    sgC1_dec.2.2.2.2.2.2.2.2.2.1 hld rfl rfl rfl
    (by
      dsimp [stJ, sgFgJoinAOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [stJ, sgFgJoinAOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hJA
  simp only [h4,
    show (0x45c#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 =
      0x470#32 by decide] at hJA
  let s1 := u * fi + v * gi
  let k1 : BitVec 32 := if s1.ult (v * gi) then 1#32 else 0#32
  let s2 := s1 + y5
  let k2 : BitVec 32 := if s2.ult y5 then 1#32 else 0#32
  let stJA : BioCoreState :=
    ⟨0x470#32, ⟨y1, y2, gpVal, tpVal, y5, BitVec.ofNat 32 cnt, y7, u, v, y10, y11 + 4#32,
      y12 + 4#32, k1, k2, s2⟩, gm, em, false, none⟩
  have hJB := coreIoExec_of_slBlock c1S 0x470 5 sgFgJoinBOps stJA im []
    sgC1_dec.2.2.2.2.2.2.2.2.2.2.1 hld rfl rfl rfl
    (by
      dsimp [stJA, sgFgJoinBOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [stJA, sgFgJoinBOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hJB
  simp only [show (31 : Int64).toBitVec.toNat = 31 by decide,
    show (0x470#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x47c#32 by decide] at hJB
  let acc' := y5.sshiftRight 31 + (gpVal + tpVal) + k1 + k2
  let stJB : BioCoreState :=
    ⟨0x47c#32, ⟨y1, y2, gpVal + tpVal, tpVal, acc', BitVec.ofNat 32 cnt, y7, u, v, y10,
      y11 + 4#32, y12 + 4#32, k1, k2, s2⟩, gm, em, false, none⟩
  have hBrSt := coreIoExec_branch c1S 0x47c 2 .x7 .x0 16 4 0x48c#32 0x480#32 stJB im
    sgC1_dec.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld rfl rfl rfl
  let imPost := if isFirst then im else im.writeWord (y10.extractLsb' 2 10) ((s2 <<< 2) ||| y7)
  let x10Post := if isFirst then y10 else y10 + 4#32
  let x13Post := if isFirst then k1 else (s2 <<< 2) ||| y7
  let stPost : BioCoreState :=
    ⟨0x48c#32, ⟨y1, y2, gpVal + tpVal, tpVal, acc', BitVec.ofNat 32 cnt, y7, u, v, x10Post,
      y11 + 4#32, y12 + 4#32, x13Post, k2, s2⟩, gm, em, false, none⟩
  have hStore : CoreIoExec (activeCoreId c1S)
      (pureOffsTrace 0 ([0x47c] ++ if isFirst then [] else [0x480, 0x484, 0x488, 0x48a]))
      (fun s m => s = stJB ∧ m = im)
      (fun s m => s = stPost ∧ m = imPost ∧ coreImemLoaded c1S m) := by
    cases isFirst with
    | true =>
      have hy7 := hFirst rfl
      have hslt : y7.slt 0#32 = true := by
        rw [hy7]
        decide
      refine hBrSt.conseq (fun _ _ h => h) fun s1 m1 ⟨hs1, hm1', hld1, _, _⟩ => ?_
      dsimp only [stJB, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs1
      simp only [hslt, ↓reduceIte] at hs1
      exact ⟨hs1, hm1', hld1⟩
    | false =>
      have hy7lt := hNonFirst rfl
      have hslt : y7.slt 0#32 = false := by
        simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, decide_eq_false_iff_not]
        simp [show 2 * y7.toNat < 2 ^ 32 by omega]
      have hTrS : pureOffsTrace 0 ([0x47c] ++ [0x480, 0x484, 0x488, 0x48a]) =
          [(0x47c#32, .pure)] ++ pureOffsTrace 0 [0x480, 0x484, 0x488, 0x48a] := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hTrS]
      refine hBrSt.bind fun s1 m1 ⟨hs1, hm1', hld1, _, _⟩ => ?_
      rw [hm1'] at hld1 ⊢
      dsimp only [stJB, branchTaken, X25519_1Bio.getSReg, BioRegs.get] at hs1
      simp only [hslt, Bool.false_eq_true, ↓reduceIte] at hs1
      let st1 : BioCoreState :=
        ⟨0x480#32, ⟨y1, y2, gpVal + tpVal, tpVal, acc', BitVec.ofNat 32 cnt, y7, u, v, y10,
          y11 + 4#32, y12 + 4#32, k1, k2, s2⟩, gm, em, false, none⟩
      have hs1' : s1 = st1 := hs1
      subst hs1'
      have hSt := coreIoExec_of_slBlock c1S 0x480 4 sgFgStoreOps st1 im []
        sgC1_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 hld1 rfl rfl rfl
        (by
          dsimp only [st1, sgFgStoreOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
            X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
          simp only [h0, BitVec.add_zero]
          exact ⟨trivial, trivial, hO rfl, trivial, trivial⟩)
      dsimp only [st1, sgFgStoreOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hSt
      simp only [h0, h4, BitVec.add_zero, show (2 : Int64).toBitVec.toNat = 2 by decide,
        show (0x480#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 = 0x48c#32 by decide] at hSt
      refine hSt.conseq (fun _ _ h => h) fun s2' m2 ⟨hs2, hm2', hld2, _, _⟩ => ?_
      exact ⟨hs2, hm2', hld2⟩
  have hTrFull :
      pureOffsTrace 0 ([0x448, 0x44a, 0x44c, 0x450] ++
        (if cnt = 0 then [0x4a0, 0x4a4, 0x4a8] else [0x454, 0x458]) ++
        [0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476, 0x478, 0x47a,
         0x47c] ++
        (if isFirst then [] else [0x480, 0x484, 0x488, 0x48a]) ++ [0x48c, 0x490, 0x492]) =
      pureOffsTrace 0 [0x448, 0x44a, 0x44c] ++
      (pureOffsTrace 0 ([0x450] ++ if cnt = 0 then [0x4a0, 0x4a4, 0x4a8] else [0x454, 0x458]) ++
       (pureOffsTrace 0 [0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c] ++
        (pureOffsTrace 0 [0x470, 0x474, 0x476, 0x478, 0x47a] ++
         (pureOffsTrace 0 ([0x47c] ++ if isFirst then [] else [0x480, 0x484, 0x488, 0x48a]) ++
          (pureOffsTrace 0 [0x48c, 0x490] ++ [(0x492#32, .pure)]))))) := by
    cases isFirst <;> by_cases hc : cnt = 0 <;> simp [hc, pureOffsTrace]
  rw [hTrFull]
  refine hHd.bind fun sH mH ⟨hsH, hmH, _, _, _⟩ => ?_
  have hsH' : sH = stH := hsH
  subst hsH'
  rw [hmH]
  refine hMul.bind fun sJ mJ ⟨hsJ, hmJ⟩ => ?_
  subst hsJ
  rw [hmJ]
  refine hJA.bind fun sJA mJA ⟨hsJA, hmJA, _, _, _⟩ => ?_
  have hsJA' : sJA = stJA := hsJA
  subst hsJA'
  rw [hmJA]
  refine hJB.bind fun sJB mJB ⟨hsJB, hmJB, _, _, _⟩ => ?_
  have hsJB' : sJB = stJB := hsJB
  subst hsJB'
  rw [hmJB]
  refine hStore.bind fun sP mP ⟨hsP, hmP, hldP⟩ => ?_
  subst hsP
  subst hmP
  have hTl := coreIoExec_of_slBlock c1S 0x48c 2 sgFgTailOps stPost imPost []
    sgC1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hldP rfl rfl rfl
    (by
      dsimp [stPost, sgFgTailOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial⟩)
  dsimp only [stPost, sgFgTailOps, evalSLBlock, execMini, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hTl
  simp only [hm1, show (30 : Int64).toBitVec.toNat = 30 by decide,
    show (0x48c#32 : BitVec 32) + 4#32 + 2#32 = 0x492#32 by decide] at hTl
  refine hTl.bind fun sT mT ⟨hsT, hmT, hldT, _, _⟩ => ?_
  rw [hmT] at hldT ⊢
  let stT : BioCoreState :=
    ⟨0x492#32, ⟨y1, y2, gpVal + tpVal, tpVal, acc', BitVec.ofNat 32 cnt + 0xffffffff#32,
      s2.ushiftRight 30, u, v, x10Post, y11 + 4#32, y12 + 4#32, x13Post, k2, s2⟩,
      gm, em, false, none⟩
  have hsT' : sT = stT := hsT
  subst hsT'
  have hBrEnd := coreIoExec_branch c1S 0x492 3 .x6 .x0 (-74) 4 0x448#32 0x496#32 stT imPost
    sgC1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hldT rfl rfl rfl
  refine hBrEnd.conseq (fun _ _ h => h) fun sF mF ⟨hsF, hmF, hldF, _, _⟩ => ?_
  rw [hsF, hmF]
  dsimp only [stT, branchTaken, X25519_1Bio.getSReg, BioRegs.get]
  have hpcCond : (if (!(BitVec.ofNat 32 cnt + 0xffffffff#32).slt 0#32) =
    true then 0x448#32 else 0x496#32) =
      if cnt = 0 then 0x496#32 else 0x448#32 := by
    have hcc : cnt = 0 ∨ cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 ∨ cnt = 5 ∨ cnt = 6 ∨ cnt =
      7 ∨ cnt = 8 := by
      omega
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hRes : (if cnt = 0 then sgMacS u v fi gi y5 else sgMacU u v fi gi y5) = (s2, acc') := by
    by_cases hc : cnt = 0 <;> simp [hc, sgMacS, sgMacU, gpVal, tpVal, acc', s1, s2, k1, k2]
  rw [hRes]
  exact ⟨rfl, hmF ▸ hldF, rfl, rfl, hpcCond, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

private theorem sgFgLoop_exec :
    ∀ (k : Nat), 1 ≤ k → k ≤ 8 → ∀ (st : BioCoreState) (im : Imem)
      (fs gs : List (BitVec 32)) (prev : BitVec 32),
      fs.length = k → gs.length = k →
      isLocalWordRange st.regs.X11 k → isLocalWordRange st.regs.X12 k →
      isCoreStackRange c1S st.regs.X10 (k + 1) →
      (st.regs.X10 + 4#32 =
        st.regs.X11 ∨ rangesDisjoint st.regs.X10 (4 * (k + 1)) st.regs.X11 (4 * k)) →
      (st.regs.X10 + 4#32 =
        st.regs.X12 ∨ rangesDisjoint st.regs.X10 (4 * (k + 1)) st.regs.X12 (4 * k)) →
      readWords im st.regs.X11 k = fs → readWords im st.regs.X12 k = gs →
      coreImemLoaded c1S im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x448#32 → st.regs.X6 = BitVec.ofNat 32 (k - 1) →
      st.regs.X7 = prev.ushiftRight 30 →
      let iterMid := [0x448, 0x44a, 0x44c, 0x450, 0x454, 0x458,
        0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476, 0x478, 0x47a, 0x47c,
        0x480, 0x484, 0x488, 0x48a, 0x48c, 0x490, 0x492]
      let iterTop := [0x448, 0x44a, 0x44c, 0x450, 0x4a0, 0x4a4, 0x4a8,
        0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476, 0x478, 0x47a, 0x47c,
        0x480, 0x484, 0x488, 0x48a, 0x48c, 0x490, 0x492]
      let outL := sgFgLoop st.regs.X8 st.regs.X9 fs gs prev st.regs.X5
      CoreIoExec (activeCoreId c1S)
        (pureOffsTrace 0 ((List.replicate (k - 1) iterMid).flatten ++ iterTop ++
          [0x496, 0x498, 0x49c, 0x49e]))
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          m = writeWords im st.regs.X10 outL ∧
          coreImemLoaded c1S m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = st.regs.X1 &&& ~~~1#32 ∧
          s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X8 = st.regs.X8 ∧ s.regs.X9 = st.regs.X9 ∧
          s.regs.X15 = outL.getLastD 0#32 ∧
          s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask) := by
  intro k
  induction k with
  | zero =>
    intro hk
    omega
  | succ m ih =>
    intro hk hle st im fs gs prev hfl hgl hF hG hO hAlF hAlG hrF hrG hld hnt hnp hpc hcnt hprev
    rcases fs with _ | ⟨fi, fr⟩
    · cases hfl
    rcases gs with _ | ⟨gi, gr⟩
    · cases hgl
    dsimp only [isLocalWordRange, isCoreStackRange, rangesDisjoint] at hF hG hO hAlF hAlG
    simp only [readWords, List.cons.injEq] at hrF hrG
    rcases hrF with ⟨hfi, hfr⟩
    rcases hrG with ⟨hgi, hgr⟩
    have hx7lt : st.regs.X7.toNat < 4 := by
      rw [hprev]
      have hp := prev.isLt
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
    have hIt := sgFgIter_exec st im m false (by omega) hld hnt hnp hpc
      (by simpa [Nat.add_sub_cancel] using hcnt) (fun h => by cases h) (fun _ => hx7lt)
      ⟨by omega, hF.1⟩ ⟨by omega, hG.1⟩ (fun _ => ⟨hO.1, by omega, hO.2.1⟩)
    cases m with
    | zero =>
      cases fr with
      | cons _ _ => simp at hfl
      | nil =>
        cases gr with
        | cons _ _ => simp at hgl
        | nil =>
          have hTr0 : pureOffsTrace 0 ((List.replicate 0
              [0x448, 0x44a, 0x44c, 0x450, 0x454, 0x458,
               0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476, 0x478,
                0x47a, 0x47c,
               0x480, 0x484, 0x488, 0x48a, 0x48c, 0x490, 0x492]).flatten ++
              [0x448, 0x44a, 0x44c, 0x450, 0x4a0, 0x4a4, 0x4a8,
               0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476, 0x478,
                0x47a, 0x47c,
               0x480, 0x484, 0x488, 0x48a, 0x48c, 0x490, 0x492] ++ [0x496, 0x498, 0x49c, 0x49e]) =
              pureOffsTrace 0 ([0x448, 0x44a, 0x44c, 0x450] ++ [0x4a0, 0x4a4, 0x4a8] ++
                [0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476, 0x478,
                 0x47a, 0x47c] ++
                [0x480, 0x484, 0x488, 0x48a] ++ [0x48c, 0x490, 0x492]) ++
              (pureOffsTrace 0 [0x496, 0x498, 0x49c] ++ [(0x49e#32, .pure)]) := rfl
          dsimp only
          rw [hTr0]
          dsimp only at hIt
          simp only [↓reduceIte, Bool.false_eq_true, hfi, hgi, hprev] at hIt
          refine hIt.bind fun s1 m1 h1 => ?_
          rcases h1 with ⟨hm1, hld1, hnt1, hnp1, hpc1, h1_1, h2_1, h5_1, _, h7_1, h8_1, h9_1,
            h10_1, _, _, hgm1, hem1⟩
          have hO4 : (st.regs.X10 + 4#32).toNat = st.regs.X10.toNat + 4 := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          have hEpi := coreIoExec_of_slBlock c1S 0x496 3 sgFgEpiOps s1 m1 []
            sgC1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld1 hnt1 hnp1 hpc1
            (by
              dsimp only [sgFgEpiOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
                X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
              simp only [show (0 : Int64).toBitVec.setWidth 32 =
                0#32 by decide, BitVec.add_zero, h10_1]
              exact ⟨trivial, trivial, ⟨by omega, by omega, by omega⟩, trivial⟩)
          dsimp only [sgFgEpiOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
            X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hEpi
          simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
            show (2 : Int64).toBitVec.toNat =
              2 by decide, BitVec.add_zero, h5_1, h7_1, h10_1] at hEpi
          refine hEpi.bind fun sE mE ⟨hsE, hmE, hldE, hntE, hnpE⟩ => ?_
          have hpcE : sE.pc = 0x49e#32 := by
            rw [hsE]
            dsimp only
            rw [hpc1]
            decide
          have hRet := coreIoExec_ret c1S 0x49e sE mE
            sgC1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hldE hntE hnpE hpcE
          refine hRet.conseq (fun _ _ h => h) fun sF mF ⟨hsF, hmF, hldF, hntF, hnpF⟩ => ?_
          subst hsF
          subst hmF
          rw [hmE, hm1] at hldF ⊢
          rw [hsE]
          dsimp only
          simp only [sgFgLoop, writeWords, List.getLastD]
          rw [BitVec.or_comm (prev.ushiftRight 30)]
          exact ⟨rfl, hldF, hnt1, hnp1, by rw [h1_1], h1_1, h2_1, h8_1, h9_1, rfl, hgm1, hem1⟩
    | succ m' =>
      have hTrS : pureOffsTrace 0 ((List.replicate (m' + 1)
            [0x448, 0x44a, 0x44c, 0x450, 0x454, 0x458,
             0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476, 0x478,
              0x47a, 0x47c,
             0x480, 0x484, 0x488, 0x48a, 0x48c, 0x490, 0x492]).flatten ++
            [0x448, 0x44a, 0x44c, 0x450, 0x4a0, 0x4a4, 0x4a8,
             0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476, 0x478,
              0x47a, 0x47c,
             0x480, 0x484, 0x488, 0x48a, 0x48c, 0x490, 0x492] ++ [0x496, 0x498, 0x49c, 0x49e]) =
          pureOffsTrace 0 ([0x448, 0x44a, 0x44c, 0x450] ++ [0x454, 0x458] ++
            [0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476, 0x478,
             0x47a, 0x47c] ++
            [0x480, 0x484, 0x488, 0x48a] ++ [0x48c, 0x490, 0x492]) ++
          pureOffsTrace 0 ((List.replicate m'
            [0x448, 0x44a, 0x44c, 0x450, 0x454, 0x458,
             0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476, 0x478,
              0x47a, 0x47c,
             0x480, 0x484, 0x488, 0x48a, 0x48c, 0x490, 0x492]).flatten ++
            [0x448, 0x44a, 0x44c, 0x450, 0x4a0, 0x4a4, 0x4a8,
             0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476, 0x478,
              0x47a, 0x47c,
             0x480, 0x484, 0x488, 0x48a, 0x48c, 0x490, 0x492] ++ [0x496, 0x498, 0x49c, 0x49e]) := by
        simp [List.replicate_succ, pureOffsTrace]
      dsimp only
      rw [show m' + 1 + 1 - 1 = m' + 1 from rfl, hTrS]
      dsimp only at hIt
      simp only [Nat.succ_ne_zero, ↓reduceIte, Bool.false_eq_true, hfi, hgi, hprev] at hIt
      refine hIt.bind fun s1 m1 h1 => ?_
      rcases h1 with ⟨hm1, hld1, hnt1, hnp1, hpc1, h1_1, h2_1, h5_1, h6_1, h7_1, h8_1, h9_1,
        h10_1, h11_1, h12_1, hgm1, hem1⟩
      have hO4 : (st.regs.X10 + 4#32).toNat = st.regs.X10.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hF4 : (st.regs.X11 + 4#32).toNat = st.regs.X11.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hG4 : (st.regs.X12 + 4#32).toNat = st.regs.X12.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hReadNext : ∀ (p : BitVec 32) (xs : List (BitVec 32)),
          p.toNat % 4 = 0 → p.toNat + 4 * (m' + 1 + 1) ≤ 0x1000 →
          (st.regs.X10 + 4#32 = p ∨ st.regs.X10.toNat + 4 * (m' + 1 + 1 + 1) ≤ p.toNat ∨
            p.toNat + 4 * (m' + 1 + 1) ≤ st.regs.X10.toNat) →
          readWords im (p + 4#32) (m' + 1) = xs →
          readWords m1 (p + 4#32) (m' + 1) = xs := by
        intro p xs hpAl hpHi hAl hr
        have hp4 : (p + 4#32).toNat = p.toNat + 4 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [hm1, ← hr]
        apply readWords_eq_of_agreeOutside
          (lo := st.regs.X10.toNat / 4) (hi := st.regs.X10.toNat / 4 + 1)
        · exact imemAgreeOutside_writeWord
            (by
              simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              omega)
            (by
              simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              omega) _
        · omega
        · omega
        · rcases hAl with heq | hd | hd
          · right
            have hpeq := congrArg BitVec.toNat heq
            omega
          · right
            omega
          · left
            omega
      have h6' : s1.regs.X6 = BitVec.ofNat 32 m' := by
        rw [h6_1, bv32_ofNat_sub1 (m' + 1) (by omega) (by omega), Nat.add_sub_cancel]
      have hRec := ih (by omega) (by omega) s1 m1 fr gr
        (sgMacU st.regs.X8 st.regs.X9 fi gi st.regs.X5).1
        (by simpa using hfl) (by simpa using hgl)
        (by
          rw [h11_1]
          exact ⟨by omega, by omega⟩)
        (by
          rw [h12_1]
          exact ⟨by omega, by omega⟩)
        (by
          rw [h10_1]
          exact ⟨by omega, by omega, by omega⟩)
        (by
          rw [h10_1, h11_1]
          rcases hAlF with heq | hd | hd
          · left
            rw [heq]
          · right
            left
            omega
          · right
            right
            omega)
        (by
          rw [h10_1, h12_1]
          rcases hAlG with heq | hd | hd
          · left
            rw [heq]
          · right
            left
            omega
          · right
            right
            omega)
        (by
          rw [h11_1]
          exact hReadNext st.regs.X11 fr hF.1 hF.2 hAlF hfr)
        (by
          rw [h12_1]
          exact hReadNext st.regs.X12 gr hG.1 hG.2 hAlG hgr)
        hld1 hnt1 hnp1 hpc1 h6' h7_1
      refine hRec.conseq (fun _ _ h => h) fun sF mF hF' => ?_
      rcases hF' with ⟨hmF, hldF, hntF, hnpF, hpcF, h1F, h2F, h8F, h9F, h15F, hgmF, hemF⟩
      rw [h10_1, h8_1, h9_1, h5_1, hm1] at hmF
      rw [h8_1, h9_1, h5_1] at h15F
      cases fr with
      | nil => simp at hfl
      | cons f1' fr' =>
        cases gr with
        | nil => simp at hgl
        | cons g1' gr' =>
          simp only [sgFgLoop, writeWords]
          rw [BitVec.or_comm (prev.ushiftRight 30)]
          have hneL : sgFgLoop st.regs.X8 st.regs.X9 (f1' :: fr') (g1' :: gr')
              (sgMacU st.regs.X8 st.regs.X9 fi gi st.regs.X5).1
              (sgMacU st.regs.X8 st.regs.X9 fi gi st.regs.X5).2 ≠ [] := by
            cases fr' <;> cases gr' <;> simp [sgFgLoop]
          have hLast : (sgFgLoop st.regs.X8 st.regs.X9 (f1' :: fr') (g1' :: gr')
              (sgMacU st.regs.X8 st.regs.X9 fi gi st.regs.X5).1
              (sgMacU st.regs.X8 st.regs.X9 fi gi st.regs.X5).2).getLastD 0#32 =
              (((sgMacU st.regs.X8 st.regs.X9 fi gi st.regs.X5).1 <<< 2 ||| prev.ushiftRight 30) ::
                sgFgLoop st.regs.X8 st.regs.X9 (f1' :: fr') (g1' :: gr')
                  (sgMacU st.regs.X8 st.regs.X9 fi gi st.regs.X5).1
                  (sgMacU st.regs.X8 st.regs.X9 fi gi st.regs.X5).2).getLastD 0#32 := by
            rcases hL : sgFgLoop st.regs.X8 st.regs.X9 (f1' :: fr') (g1' :: gr')
                (sgMacU st.regs.X8 st.regs.X9 fi gi st.regs.X5).1
                (sgMacU st.regs.X8 st.regs.X9 fi gi st.regs.X5).2 with _ | ⟨_, _⟩
            · exact absurd hL hneL
            · rfl
          exact ⟨hmF, hldF, hntF, hnpF, by rw [hpcF, h1_1], h1F.trans h1_1, h2F.trans h2_1,
            h8F.trans h8_1, h9F.trans h9_1, h15F.trans hLast, hgmF.trans hgm1, hemF.trans hem1⟩

@[expose] public section

/-- **Core 1 `sg_update_fg` (`0x0440 -> ret`):** computes `out[0..n] = sgUpdateFg s0 s1 f g`
(for `1 ≤ n ≤ 8`, reading `f` at `sp + 80` and `g` at `sp + 116`, in-place safe when
`a0 = sp + 80`, `a0 = sp + 116`, or disjoint), returning `a5 (X15) = out[n]`. -/
theorem sg_update_fg_exec (st0 : BioCoreState) (im0 : Imem) (n : Nat) (f g : List (BitVec 32))
    (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hfl : f.length = n + 1) (hgl : g.length = n + 1)
    (hload : coreImemLoaded ⟨1, by decide⟩ im0) (hnt : st0.trapped = false)
    (hnp : st0.pendingWb = none) (hpc : st0.pc = 0x440#32)
    (hcnt : st0.regs.X6 = BitVec.ofNat 32 n)
    (hO : isCoreStackRange ⟨1, by decide⟩ st0.regs.X10 (n + 1))
    (hF : isLocalWordRange (st0.regs.X2 + 80#32) (n + 1))
    (hG : isLocalWordRange (st0.regs.X2 + 116#32) (n + 1))
    (hAlF : st0.regs.X10 = st0.regs.X2 + 80#32 ∨
      rangesDisjoint st0.regs.X10 (4 * (n + 1)) (st0.regs.X2 + 80#32) (4 * (n + 1)))
    (hAlG : st0.regs.X10 = st0.regs.X2 + 116#32 ∨
      rangesDisjoint st0.regs.X10 (4 * (n + 1)) (st0.regs.X2 + 116#32) (4 * (n + 1)))
    (hrF : readWords im0 (st0.regs.X2 + 80#32) (n + 1) = f)
    (hrG : readWords im0 (st0.regs.X2 + 116#32) (n + 1) = g) :
    CoreIoExec (activeCoreId ⟨1, by decide⟩) (sgUpdateFgTr n)
      (fun s m => s = st0 ∧ m = im0)
      (fun s m =>
        m = writeWords im0 st0.regs.X10 (sgUpdateFg st0.regs.X8 st0.regs.X9 f g) ∧
        coreImemLoaded ⟨1, by decide⟩ m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st0.regs.X1 &&& ~~~1#32 ∧
        s.regs.X1 = st0.regs.X1 ∧ s.regs.X2 = st0.regs.X2 ∧
        s.regs.X8 = st0.regs.X8 ∧ s.regs.X9 = st0.regs.X9 ∧
        s.regs.X15 = (sgUpdateFg st0.regs.X8 st0.regs.X9 f g).getLastD 0#32 ∧
        s.gpioMask = st0.gpioMask ∧ s.eventMask = st0.eventMask) := by
  rcases f with _ | ⟨f0, fs⟩
  · cases hfl
  rcases g with _ | ⟨g0, gs⟩
  · cases hgl
  rcases st0 with ⟨pc0, ⟨y1, sp, y3, y4, y5, y6, y7, u, v, out0, y11, y12, y13, y14, y15⟩,
    gm, em, tr, pw⟩
  dsimp only [isCoreStackRange, isLocalWordRange, rangesDisjoint] at hO hF hG hAlF hAlG
  dsimp only at hnt hnp hpc hcnt hrF hrG ⊢
  subst tr
  subst pw
  subst pc0
  subst y6
  simp only [readWords, List.cons.injEq] at hrF hrG
  rcases hrF with ⟨hf0, hfs⟩
  rcases hrG with ⟨hg0, hgs⟩
  let st0 : BioCoreState :=
    ⟨0x440#32, ⟨y1, sp, y3, y4, y5, BitVec.ofNat 32 n, y7, u, v, out0, y11, y12, y13, y14, y15⟩,
      gm, em, false, none⟩
  have hInit := coreIoExec_of_slBlock c1S 0x440 4 sgFgInitOps st0 im0 [] sgC1_dec.2.2.2.1
    hload rfl rfl rfl
    (by
      dsimp [st0, sgFgInitOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st0, sgFgInitOps, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hInit
  simp only [show (80 : Int64).toBitVec.setWidth 32 = 80#32 by decide,
    show (116 : Int64).toBitVec.setWidth 32 = 116#32 by decide,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide,
    show (0x440#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x448#32 by decide,
    BitVec.zero_add] at hInit
  have hTr : sgUpdateFgTr n =
      pureOffsTrace 0 [0x440, 0x442, 0x444, 0x446] ++
      (pureOffsTrace 0 ([0x448, 0x44a, 0x44c, 0x450] ++ [0x454, 0x458] ++
        [0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476, 0x478, 0x47a,
         0x47c] ++
        [] ++ [0x48c, 0x490, 0x492]) ++
       pureOffsTrace 0 ((List.replicate (n - 1)
         [0x448, 0x44a, 0x44c, 0x450, 0x454, 0x458,
          0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476, 0x478, 0x47a, 0x47c,
          0x480, 0x484, 0x488, 0x48a, 0x48c, 0x490, 0x492]).flatten ++
         [0x448, 0x44a, 0x44c, 0x450, 0x4a0, 0x4a4, 0x4a8,
          0x45c, 0x460, 0x462, 0x464, 0x468, 0x46a, 0x46c, 0x470, 0x474, 0x476, 0x478, 0x47a, 0x47c,
          0x480, 0x484, 0x488, 0x48a, 0x48c, 0x490, 0x492] ++ [0x496, 0x498, 0x49c, 0x49e])) := by
    simp [sgUpdateFgTr, pureOffsTrace]
  rw [hTr]
  refine hInit.bind fun sI mI ⟨hsI, hmI, hldI, _, _⟩ => ?_
  rw [hmI] at hldI ⊢
  let stI : BioCoreState :=
    ⟨0x448#32, ⟨y1, sp, y3, y4, 0#32, BitVec.ofNat 32 n, 0xffffffff#32, u, v, out0,
      sp + 80#32, sp + 116#32, y13, y14, y15⟩, gm, em, false, none⟩
  have hsI' : sI = stI := hsI
  subst hsI'
  have hIt0 := sgFgIter_exec stI im0 n true hn8 hldI rfl rfl rfl rfl (fun _ => rfl)
    (fun h => by cases h) (by
      dsimp only [stI]
      exact ⟨by omega, hF.1⟩)
    (by
      dsimp only [stI]
      exact ⟨by omega, hG.1⟩) (fun h => by cases h)
  dsimp only [stI] at hIt0
  simp only [show (n = 0) = False from eq_false (by omega), ↓reduceIte, hf0, hg0] at hIt0
  refine hIt0.bind fun s1 m1 h1 => ?_
  rcases h1 with ⟨hm1, hld1, hnt1, hnp1, hpc1, h1_1, h2_1, h5_1, h6_1, h7_1, h8_1, h9_1,
    h10_1, h11_1, h12_1, hgm1, hem1⟩
  rw [hm1] at hld1 ⊢
  have hF4 : (sp + 80#32 + 4#32).toNat = (sp + 80#32).toNat + 4 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    have hlt := hF.2
    omega
  have hG4 : (sp + 116#32 + 4#32).toNat = (sp + 116#32).toNat + 4 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    have hlt := hG.2
    omega
  have h6' : s1.regs.X6 = BitVec.ofNat 32 (n - 1) := by
    rw [h6_1, bv32_ofNat_sub1 n hn1 (by omega)]
  have hMac0 : sgMacU u v f0 g0 0#32 =
      (u * f0 + v * g0, (bv32Mulhsu u f0 + bv32Mulhsu v g0) +
        if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32) := by
    unfold sgMacU
    dsimp only
    simp only [BitVec.add_zero, show (0#32 : BitVec 32).sshiftRight 31 = 0#32 by decide,
      BitVec.zero_add, show ((u * f0 + v * g0).ult 0#32) = false by simp [BitVec.ult],
      Bool.false_eq_true, ↓reduceIte]
  rw [hMac0] at h5_1 h7_1
  have hLoop := sgFgLoop_exec n hn1 hn8 s1 im0 fs gs (u * f0 + v * g0)
    (by simpa using hfl) (by simpa using hgl)
    (by
      rw [h11_1]
      exact ⟨by omega, by omega⟩)
    (by
      rw [h12_1]
      exact ⟨by omega, by omega⟩)
    (by
      rw [h10_1]
      exact ⟨hO.1, hO.2.1, hO.2.2⟩)
    (by
      rw [h10_1, h11_1]
      rcases hAlF with heq | hd | hd
      · left
        rw [heq]
      · right
        left
        omega
      · right
        right
        omega)
    (by
      rw [h10_1, h12_1]
      rcases hAlG with heq | hd | hd
      · left
        rw [heq]
      · right
        left
        omega
      · right
        right
        omega)
    (by
      rw [h11_1]
      exact hfs) (by
        rw [h12_1]
        exact hgs)
    hld1 hnt1 hnp1 hpc1 h6' h7_1
  refine hLoop.conseq (fun _ _ h => h) fun sF mF hF' => ?_
  rcases hF' with ⟨hmF, hldF, hntF, hnpF, hpcF, h1F, h2F, h8F, h9F, h15F, hgmF, hemF⟩
  rw [h10_1, h8_1, h9_1, h5_1] at hmF
  rw [h8_1, h9_1, h5_1] at h15F
  exact ⟨hmF, hldF, hntF, hnpF, by rw [hpcF, h1_1], h1F.trans h1_1, h2F.trans h2_1,
    h8F.trans h8_1, h9F.trans h9_1, h15F, hgmF.trans hgm1, hemF.trans hem1⟩

/-- **Core 1 `sg_update_fg8` (`0x043e -> ret`):** sets `t1 = 8` and falls into `sg_update_fg`
for 9-limb `f, g`. -/
theorem sg_update_fg8_exec (st0 : BioCoreState) (im0 : Imem) (f g : List (BitVec 32))
    (hfl : f.length = 9) (hgl : g.length = 9)
    (hload : coreImemLoaded ⟨1, by decide⟩ im0) (hnt : st0.trapped = false)
    (hnp : st0.pendingWb = none) (hpc : st0.pc = 0x43e#32)
    (hO : isCoreStackRange ⟨1, by decide⟩ st0.regs.X10 9)
    (hF : isLocalWordRange (st0.regs.X2 + 80#32) 9)
    (hG : isLocalWordRange (st0.regs.X2 + 116#32) 9)
    (hAlF : st0.regs.X10 = st0.regs.X2 + 80#32 ∨
      rangesDisjoint st0.regs.X10 36 (st0.regs.X2 + 80#32) 36)
    (hAlG : st0.regs.X10 = st0.regs.X2 + 116#32 ∨
      rangesDisjoint st0.regs.X10 36 (st0.regs.X2 + 116#32) 36)
    (hrF : readWords im0 (st0.regs.X2 + 80#32) 9 = f)
    (hrG : readWords im0 (st0.regs.X2 + 116#32) 9 = g) :
    CoreIoExec (activeCoreId ⟨1, by decide⟩) sgUpdateFg8Tr
      (fun s m => s = st0 ∧ m = im0)
      (fun s m =>
        m = writeWords im0 st0.regs.X10 (sgUpdateFg st0.regs.X8 st0.regs.X9 f g) ∧
        coreImemLoaded ⟨1, by decide⟩ m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st0.regs.X1 &&& ~~~1#32 ∧
        s.regs.X1 = st0.regs.X1 ∧ s.regs.X2 = st0.regs.X2 ∧
        s.regs.X8 = st0.regs.X8 ∧ s.regs.X9 = st0.regs.X9 ∧
        s.regs.X15 = (sgUpdateFg st0.regs.X8 st0.regs.X9 f g).getLastD 0#32 ∧
        s.gpioMask = st0.gpioMask ∧ s.eventMask = st0.eventMask) := by
  have h1 := coreIoExec_of_slBlock c1S 0x43e 1 _ st0 im0 [] sgC1_dec.2.2.1 hload hnt hnp hpc
    (by
      dsimp [SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at h1
  simp only [show (8 : Int64).toBitVec.setWidth 32 = 8#32 by decide, BitVec.zero_add, hpc,
    show (0x43e#32 : BitVec 32) + 2#32 = 0x440#32 by decide] at h1
  have hTr : sgUpdateFg8Tr = [(0x43e#32, .pure)] ++ sgUpdateFgTr 8 := rfl
  rw [hTr]
  refine h1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  rw [hm1] at hld1 ⊢
  have hFg := sg_update_fg_exec s1 im0 8 f g (by decide) (by decide) hfl hgl hld1 hnt1 hnp1
    (by rw [hs1]) (by rw [hs1]) (by
      rw [hs1]
      exact hO) (by
      rw [hs1]
      exact hF)
    (by
      rw [hs1]
      exact hG) (by
        rw [hs1]
        exact hAlF) (by
        rw [hs1]
        exact hAlG)
    (by
      rw [hs1]
      exact hrF) (by
        rw [hs1]
        exact hrG)
  refine hFg.conseq (fun _ _ h => h) fun sF mF hF' => ?_
  simpa only [hs1] using hF'

end


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
