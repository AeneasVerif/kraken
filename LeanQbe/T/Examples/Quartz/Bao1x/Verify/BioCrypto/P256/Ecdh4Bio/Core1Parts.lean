/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.DriverKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StripOpsKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core1Blocks

/-!
# Core 1 Geometry, Call Helpers, Full Trace & `core1_pubObs` (`Ecdh4Bio.Core1Parts`)

Core 1 (`p256_ecdh_4core_c1`) shared infrastructure:
1. Stack geometry (`c1Sp = 0x0e20#32`, `c1TblY 0..7`, `c1CurY..c1SavedY`, `c1SgF/G/Nf`).
2. Reusable combined call helpers (`c1_call_*`) wrapping `jalRaS_exec` + subroutine `*_exec`.
3. Exact instruction-level trace `core1FullTrace inp` and secret-independence `core1_pubObs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Core 1 Stack Geometry & Framing Helpers -/

def c1Sp : BitVec 32 := 0x0e20#32
def c1ShAddr : BitVec 32 := 0x0e20#32
def c1IterAddr : BitVec 32 := 0x0e24#32
def c1ZeroQAddr : BitVec 32 := 0x0e28#32
def c1MagAddr : BitVec 32 := 0x0e2c#32
def c1RaAddr : BitVec 32 := 0x0e30#32
def c1CntAddr : BitVec 32 := 0x0e34#32
def c1SgnAddr : BitVec 32 := 0x0e38#32
def c1NuAddr : BitVec 32 := 0x0e3c#32
def c1TblY (i : Nat) : BitVec 32 := 0x0e40#32 + BitVec.ofNat 32 (32 * i)
def c1CurY : BitVec 32 := 0x0f40#32
def c1Qy : BitVec 32 := 0x0f60#32
def c1T0 : BitVec 32 := 0x0f80#32
def c1T1 : BitVec 32 := 0x0fa0#32
def c1T2 : BitVec 32 := 0x0fc0#32
def c1SavedY : BitVec 32 := 0x0fe0#32
def c1SgF : BitVec 32 := 0x0f80#32
def c1SgG : BitVec 32 := 0x0fa4#32
def c1SgNf : BitVec 32 := 0x0fc8#32

theorem c1_rodata_le_883 :
    (imemWordsOfImage (imgOfCore 1)).length ≤ 883 := by decide +kernel

theorem c1_imem_preserve {im₀ im₁ : Imem} {lo hi : Nat}
    (him : ImemMatchesImage im₀ (imgOfCore 1))
    (hag : imemAgreeOutside im₀ im₁ lo hi) (hlo : 884 ≤ lo) :
    ImemMatchesImage im₁ (imgOfCore 1) := fun w hw => by
  have hlt : w < 883 := Nat.lt_of_lt_of_le hw c1_rodata_le_883
  rw [hag w (by omega) (.inl (by omega))]
  exact him w hw

theorem c1_imem_preserve_two {im₀ im₁ : Imem} {lo1 hi1 lo2 hi2 : Nat}
    (him : ImemMatchesImage im₀ (imgOfCore 1))
    (hag : ∀ w : Nat, w < 1024 → (w < lo1 ∨ hi1 ≤ w) → (w < lo2 ∨ hi2 ≤ w) →
      im₁.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))
    (hlo1 : 884 ≤ lo1) (hlo2 : 884 ≤ lo2) :
    ImemMatchesImage im₁ (imgOfCore 1) := fun w hw => by
  have hlt : w < 883 := Nat.lt_of_lt_of_le hw c1_rodata_le_883
  rw [hag w (by omega) (.inl (by omega)) (.inl (by omega))]
  exact him w hw

theorem c1_writeWord_agree (im : Imem) (w : Nat) (v : BitVec 32) (hw : w < 1024) :
    imemAgreeOutside im (im.writeWord (BitVec.ofNat 10 w) v) w (w + 1) := by
  intro w' hw' hout
  apply WordMem.readWord_writeWord_ne
  intro heq
  have := congrArg BitVec.toNat heq
  simp [BitVec.toNat_ofNat] at this
  omega

theorem c1_stack_sp80 : isCoreStackAddr 1 (c1Sp - 80#32) := by
  unfold isCoreStackAddr coreStackBase c1Sp; decide
theorem c1_stack_sp16 : isCoreStackAddr 1 (c1Sp - 16#32) ∧ 16 ≤ c1Sp.toNat := by
  unfold isCoreStackAddr coreStackBase c1Sp; decide
theorem c1_stack_sh : isCoreStackAddr 1 c1ShAddr := by
  unfold isCoreStackAddr coreStackBase c1ShAddr; decide
theorem c1_stack_sp24 : isCoreStackAddr 1 (c1Sp + 24#32) := by
  unfold isCoreStackAddr coreStackBase c1Sp; decide
theorem c1_stack_curY : isCoreStackAddr 1 c1CurY ∧ c1CurY.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c1CurY; decide
theorem c1_stack_qy : isCoreStackAddr 1 c1Qy ∧ c1Qy.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c1Qy; decide
theorem c1_stack_t0 : isCoreStackAddr 1 c1T0 ∧ c1T0.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c1T0; decide
theorem c1_stack_t1 : isCoreStackAddr 1 c1T1 ∧ c1T1.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c1T1; decide
theorem c1_stack_t2 : isCoreStackAddr 1 c1T2 ∧ c1T2.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c1T2; decide
theorem c1_stack_savedY : isCoreStackAddr 1 c1SavedY ∧ c1SavedY.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c1SavedY; decide

theorem c1_local_of_stack {p : BitVec 32} (h : isCoreStackAddr 1 p) : isLocalWordAddr p :=
  ⟨h.2.1, h.2.2⟩

theorem c1_stack_tblY {i : Nat} (hi : i < 8) :
    isCoreStackAddr 1 (c1TblY i) ∧ (c1TblY i).toNat + 32 ≤ 0x1000 := by
  have htn : (c1TblY i).toNat = 0x0e40 + 32 * i := by
    unfold c1TblY
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp [Nat.mod_eq_of_lt (by omega : 32 * i < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 0x0e40 + 32 * i < 2 ^ 32)]
  have hbase : coreStackBase 1 = 0x0dd0 := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> omega

theorem c1_tblY_toNat {i : Nat} (hi : i < 8) : (c1TblY i).toNat = 0x0e40 + 32 * i := by
  unfold c1TblY
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp [Nat.mod_eq_of_lt (by omega : 32 * i < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0x0e40 + 32 * i < 2 ^ 32)]

/-! ## 2. Core 1 Exact Full-Program Trace Definitions -/

private theorem c1_fin3_cases (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by
  rcases b with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr rfl)

noncomputable def c1TblScanLoopTrace : Nat → List CoreStepSpec
  | 0 => []
  | rem + 1 =>
    let j := 7 - rem
    ([(0x019c#32, none, .pure), (0x01a0#32, none, .pure), (0x01a4#32, none, .pure),
      (0x01a8#32, none, .pure), (0x01aa#32, none, .pure), (0x01ac#32, none, .pure)] ++
     cmov8Trace 0x041e 0x0ca4 c1Qy (c1TblY j) ++
     [(0x01ae#32, none, .pure), (0x01b2#32, none, .pure),
      (0x01b4#32, none, .pure), (0x01b6#32, none, .pure)]) ++
    c1TblScanLoopTrace rem

noncomputable def c1DblIterTrace (b : Fin 3) (s : Ecdh4DblStep) (isLast : Bool) :
    List CoreStepSpec :=
  let sh := bankSh b
  [ [(0x01ca#32, none, .pure), (0x01cc#32, none, .pure), (0x01ce#32, none, .pure)],
    feSqrCompactTrace 0x092c 0x06fc#32 0x0424#32 c1Sp c1T0 c1CurY 0x01d0#32,
    [(0x01d0#32, none, .pure), (0x01d2#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (4#32 <<< sh),
    [(0x01d4#32, none, .pure), (0x01d6#32, none, .pure)],
    push8Trace 0x0380 2 c1T0 (w8OfNat s.dVal),
    [(0x01d8#32, none, .pure), (0x01da#32, none, .pure)],
    push8Trace 0x036c 1 c1T0 (w8OfNat s.dVal),
    [(0x01dc#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 s.dVal 4) (limb32 s.dVal 5) (limb32 s.dVal 6)
      (limb32 s.dVal 7) (w8OfNat s.xIn),
    [(0x01e0#32, none, .pure), (0x01e2#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (16#32 <<< sh),
    [(0x01e4#32, none, .pure), (0x01e6#32, none, .pure)],
    pop8Trace 0x03bc 3 c1T1 (w8OfNat s.y4),
    [(0x01e8#32, none, .pure), (0x01ec#32, none, .pure)],
    evSetTrace 0x03dc c1ShAddr (32#24 <<< sh),
    [(0x01ee#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 s.aIn 4) (limb32 s.aIn 5) (limb32 s.aIn 6)
      (limb32 s.aIn 7) (w8OfNat s.dX),
    [(0x01f2#32, none, .pure), (0x01f4#32, none, .pure)],
    pop8Trace 0x0394 0 c1T2 (w8OfNat s.pVal),
    [(0x01f6#32, none, .pure), (0x01f8#32, none, .pure), (0x01fa#32, none, .pure)],
    feDblTrace 0x05f4 c1T2 c1T2,
    [(0x01fc#32, none, .pure), (0x01fe#32, none, .pure), (0x0200#32, none, .pure),
     (0x0202#32, none, .pure)],
    feSubTrace 0x04dc#32 0x0480#32 c1CurY c1T2 c1T1 0x0204#32,
    [(0x0204#32, none, .pure), (0x0208#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (64#32 <<< sh),
    [(0x020a#32, some (false, c1CntAddr, 4), .pure), (0x020c#32, none, .pure),
     (0x020e#32, some (true, c1CntAddr, 4), .pure), (0x0210#32, none, .pure)],
    if isLast then []
    else [(0x0212#32, none, .pure), (0x0214#32, none, .pure)] ++
         push8Trace 0x0380 2 c1CurY (w8OfNat s.yNew),
    [(0x0216#32, none, .pure), (0x021a#32, none, .pure)],
    evSetTrace 0x03dc c1ShAddr (128#24 <<< sh),
    [(0x021c#32, none, .pure)],
    evAdvWaitATrace 0x03e8 c1ShAddr sh,
    [(0x021e#32, some (false, c1CntAddr, 4), .pure), (0x0220#32, none, .pure)] ].flatten

noncomputable def c1DblLoopTrace : Fin 3 → List Ecdh4DblStep → List CoreStepSpec
  | _, [] => []
  | b, [s] => c1DblIterTrace b s true
  | b, s :: rest => c1DblIterTrace b s false ++ c1DblLoopTrace (nextBank3 b) rest

noncomputable def c1DblNTrace (b : Fin 3) (scan : Bool) (yIn : Nat) (mag sgn : Nat)
    (zeroQ : Bool) (steps : List Ecdh4DblStep) : List CoreStepSpec :=
  let zqW : BitVec 32 := if zeroQ then 0xffffffff#32 else 0#32
  [ [(0x0178#32, some (true, c1RaAddr, 4), .pure),
     (0x017a#32, some (true, c1CntAddr, 4), .pure),
     (0x017c#32, none, .pure)],
    if scan then
      [ [(0x017e#32, none, .fifoPop 0 (BitVec.ofNat 32 mag)),
         (0x0180#32, none, .fifoPop 0 (BitVec.ofNat 32 sgn)),
         (0x0182#32, none, .fifoPop 0 zqW),
         (0x0184#32, some (true, c1MagAddr, 4), .pure),
         (0x0186#32, some (true, c1SgnAddr, 4), .pure),
         (0x0188#32, some (true, c1ZeroQAddr, 4), .pure),
         (0x018a#32, none, .pure), (0x018c#32, none, .pure)],
        push8Trace 0x036c 1 c1CurY (w8OfNat yIn),
        [(0x018e#32, none, .pure), (0x0190#32, none, .pure), (0x0192#32, none, .pure)],
        zeroWTrace 0x0cbc#32 c1Qy 0x0196#32 8,
        [(0x0196#32, none, .pure), (0x0198#32, none, .pure),
         (0x019a#32, some (false, c1MagAddr, 4), .pure)],
        c1TblScanLoopTrace 8,
        [(0x01ba#32, none, .pure), (0x01bc#32, none, .pure),
         (0x01be#32, some (false, c1SgnAddr, 4), .pure), (0x01c0#32, none, .pure)],
        feCnegPTrace 0x06a8 c1Qy c1Qy,
        [(0x01c2#32, none, .pure)] ].flatten
    else
      [(0x01c4#32, none, .pure), (0x01c6#32, none, .pure)] ++
      push8Trace 0x036c 1 c1CurY (w8OfNat yIn),
    [(0x01c8#32, none, .pure)],
    evAdvWaitATrace 0x03e8 c1ShAddr (bankSh b),
    c1DblLoopTrace (nextBank3 b) steps,
    [(0x0222#32, some (false, c1RaAddr, 4), .pure), (0x0224#32, none, .pure)] ].flatten

noncomputable def c1MaddTrace (b : Fin 3) (m : Ecdh4Madd) : List CoreStepSpec :=
  let b1 := nextBank3 b
  let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
  [ [(0x0228#32, some (true, c1RaAddr, 4), .pure),
     (0x022a#32, none, .pure), (0x022c#32, none, .pure), (0x022e#32, none, .pure)],
    copy8Trace 0x0418 0x0c94 c1CurY c1SavedY,
    [(0x0230#32, none, .fifoPop 0 zpW),
     (0x0232#32, some (true, c1MagAddr, 4), .pure), (0x0234#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 m.qx 4) (limb32 m.qx 5) (limb32 m.qx 6)
      (limb32 m.qx 7) (w8OfNat m.accIn.zsq),
    [(0x0238#32, none, .pure), (0x023a#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (4#32 <<< bankSh b),
    [(0x023c#32, none, .pure), (0x023e#32, none, .pure)],
    push8Trace 0x036c 1 c1Qy (w8OfNat m.qy),
    [(0x0240#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 m.qy 4) (limb32 m.qy 5) (limb32 m.qy 6)
      (limb32 m.qy 7) (w8OfNat m.z1_3),
    [(0x0244#32, none, .pure), (0x0246#32, none, .pure)],
    pop8Trace 0x0394 0 c1T0 (w8OfNat m.s2p),
    [(0x0248#32, none, .pure), (0x024a#32, none, .pure), (0x024c#32, none, .pure),
     (0x024e#32, none, .pure)],
    feSubTrace 0x04dc#32 0x0480#32 c1T1 c1T0 c1CurY 0x0250#32,
    [(0x0250#32, none, .pure), (0x0252#32, none, .pure), (0x0254#32, none, .pure)],
    feSqrCompactTrace 0x092c 0x06fc#32 0x0424#32 c1Sp c1T0 c1T1 0x0256#32,
    [(0x0256#32, none, .pure)],
    evAdvWaitATrace 0x03e8 c1ShAddr (bankSh b),
    [(0x0258#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 m.h 4) (limb32 m.h 5) (limb32 m.h 6)
      (limb32 m.h 7) (w8OfNat m.iVal),
    [(0x025c#32, none, .pure), (0x025e#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (4#32 <<< bankSh b1),
    [(0x0260#32, none, .pure), (0x0262#32, none, .pure)],
    push8Trace 0x036c 1 c1T0 (w8OfNat m.r2),
    [(0x0264#32, none, .pure), (0x0266#32, none, .pure)],
    push8Trace 0x036c 1 c1T1 (w8OfNat m.rVal),
    [(0x0268#32, none, .pure), (0x026a#32, none, .pure)],
    push8Trace 0x036c 1 c1CurY (w8OfNat m.accIn.y),
    [(0x026c#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 m.rVal 4) (limb32 m.rVal 5) (limb32 m.rVal 6)
      (limb32 m.rVal 7) (w8OfNat m.dV),
    [(0x0270#32, none, .pure), (0x0272#32, none, .pure)],
    pop8Trace 0x0394 0 c1T2 (w8OfNat m.p1),
    [(0x0274#32, none, .pure), (0x0278#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (32#32 <<< bankSh b1),
    [(0x027a#32, none, .pure), (0x027c#32, none, .pure)],
    pop8Trace 0x03a8 2 c1T0 (w8OfNat m.p2),
    [(0x027e#32, none, .pure), (0x0280#32, none, .pure), (0x0282#32, none, .pure),
     (0x0284#32, none, .pure)],
    feSubTrace 0x04dc#32 0x0480#32 c1T2 c1T2 c1T0 0x0286#32,
    [(0x0286#32, none, .pure), (0x0288#32, none, .pure), (0x028a#32, none, .pure)],
    feDblTrace 0x05f4 c1CurY c1T2,
    [(0x028c#32, none, .pure), (0x0290#32, none, .pure)],
    evSetTrace 0x03dc c1ShAddr (128#24 <<< bankSh b1),
    [(0x0292#32, none, .pure)],
    evAdvWaitATrace 0x03e8 c1ShAddr (bankSh b1),
    [(0x0294#32, some (false, c1MagAddr, 4), .pure),
     (0x0296#32, some (false, c1ZeroQAddr, 4), .pure),
     (0x0298#32, none, .pure), (0x029c#32, none, .pure),
     (0x02a0#32, none, .pure), (0x02a2#32, none, .pure), (0x02a4#32, none, .pure)],
    cmov8Trace 0x041e 0x0ca4 c1CurY c1Qy,
    [(0x02a6#32, some (false, c1ZeroQAddr, 4), .pure),
     (0x02a8#32, none, .pure), (0x02aa#32, none, .pure), (0x02ac#32, none, .pure)],
    cmov8Trace 0x041e 0x0ca4 c1CurY c1SavedY,
    [(0x02ae#32, some (false, c1RaAddr, 4), .pure), (0x02b0#32, none, .pure)] ].flatten

noncomputable def c1SgBatchTrace (sg : Ecdh4SgRun) (b : Nat) (isLast : Bool) :
    List CoreStepSpec :=
  let bt := sg.batches b
  let nu := sgNuP256 b
  [ [(0x02e8#32, none, .fifoPop 3 bt.u), (0x02ea#32, none, .fifoPop 3 bt.v),
     (0x02ec#32, some (false, c1IterAddr, 4), .pure), (0x02ee#32, none, .pure),
     (0x02f0#32, some (true, c1IterAddr, 4), .pure), (0x02f2#32, none, .pure)],
    if isLast then []
    else
      [ [(0x02f6#32, none, .fifoPop 3 bt.q), (0x02f8#32, none, .fifoPop 3 bt.r),
         (0x02fa#32, some (true, c1ZeroQAddr, 4), .pure),
         (0x02fc#32, some (true, c1MagAddr, 4), .pure),
         (0x02fe#32, some (true, c1CntAddr, 4), .pure),
         (0x0300#32, some (true, c1SgnAddr, 4), .pure),
         (0x0302#32, none, .pure), (0x0304#32, none, .pure), (0x0306#32, none, .pure)],
        sgLimb0C1Trace c1SgF c1SgG,
        [(0x030a#32, none, .fifoPush 2 bt.f0Out),
         (0x030c#32, some (false, c1CntAddr, 4), .pure),
         (0x030e#32, some (false, c1SgnAddr, 4), .pure), (0x0310#32, none, .pure)],
        sgLimb0C1Trace c1SgF c1SgG,
        [(0x0314#32, none, .fifoPush 2 bt.g0Out),
         (0x0316#32, some (false, c1IterAddr, 4), .pure),
         (0x0318#32, none, .pure), (0x031c#32, none, .pure),
         (0x031e#32, none, .pure), (0x0324#32, none, .pure),
         (0x0326#32, none, .pure)],
        if b < 12 then [(0x032a#32, none, .pure)] else [],
        [(0x032c#32, some (true, c1NuAddr, 4), .pure),
         (0x032e#32, some (false, c1ZeroQAddr, 4), .pure),
         (0x0330#32, some (false, c1MagAddr, 4), .pure),
         (0x0332#32, none, .pure), (0x0334#32, none, .pure),
         (0x0336#32, none, .pure), (0x0338#32, none, .pure)],
        sgUpdateFgC1Trace c1SgNf c1SgF c1SgG nu,
        [(0x033c#32, some (false, c1NuAddr, 4), .pure),
         (0x033e#32, some (false, c1CntAddr, 4), .pure),
         (0x0340#32, some (false, c1SgnAddr, 4), .pure),
         (0x0342#32, none, .pure), (0x0344#32, none, .pure),
         (0x0346#32, none, .pure), (0x0348#32, none, .pure)],
        sgUpdateFgC1Trace c1SgG c1SgF c1SgG nu,
        [(0x034c#32, none, .pure), (0x034e#32, none, .pure),
         (0x0350#32, some (false, c1NuAddr, 4), .pure),
         (0x0352#32, none, .pure), (0x0354#32, none, .pure)],
        copyWTrace 0x0c94 c1SgNf c1SgF (nu + 1),
        [(0x0358#32, none, .pure)] ].flatten ].flatten

noncomputable def c1SgLoopTrace (sg : Ecdh4SgRun) : Nat → Nat → List CoreStepSpec
  | _, 0 => []
  | b, 1 => c1SgBatchTrace sg b true
  | b, k + 2 => c1SgBatchTrace sg b false ++ c1SgLoopTrace sg (b + 1) (k + 1)

noncomputable def c1SafeGcdTrace (sg : Ecdh4SgRun) : List CoreStepSpec :=
  [ [(0x02b4#32, some (true, c1RaAddr, 4), .pure),
     (0x02b6#32, none, .pure), (0x02b8#32, none, .pure)],
    pop8Trace 0x0394 0 c1SgG (w8OfNat sg.zFr),
    [(0x02ba#32, some (true, 0x0fc4#32, 4), .pure),
     (0x02be#32, some (false, c1SgG, 4), .pure),
     (0x02c2#32, none, .fifoPush 2 sg.g0Init),
     (0x02c4#32, none, .pure), (0x02c6#32, none, .pure),
     (0x02c8#32, some (true, 0x0f80#32, 4), .pure),
     (0x02ca#32, some (true, 0x0f84#32, 4), .pure),
     (0x02cc#32, some (true, 0x0f88#32, 4), .pure),
     (0x02ce#32, some (true, 0x0f8c#32, 4), .pure),
     (0x02d2#32, some (true, 0x0f90#32, 4), .pure),
     (0x02d6#32, some (true, 0x0f94#32, 4), .pure),
     (0x02da#32, none, .pure),
     (0x02dc#32, some (true, 0x0f98#32, 4), .pure),
     (0x02de#32, some (true, 0x0f9c#32, 4), .pure),
     (0x02e0#32, some (true, 0x0fa0#32, 4), .pure),
     (0x02e4#32, none, .pure),
     (0x02e6#32, some (true, c1IterAddr, 4), .pure)],
    c1SgLoopTrace sg 0 20,
    [(0x035a#32, none, .pure), (0x035c#32, none, .pure),
     (0x035e#32, none, .pure), (0x0360#32, none, .pure), (0x0362#32, none, .pure)],
    sgUpdateFgC1Trace c1SgNf c1SgF c1SgG 2,
    [(0x0366#32, none, .fifoPush 2 sg.fSignW),
     (0x0368#32, some (false, c1RaAddr, 4), .pure), (0x036a#32, none, .pure)] ].flatten

noncomputable def c1ZadduIterTrace (b : Fin 3) (idx : Nat) (zs : Ecdh4ZadduStep) :
    List CoreStepSpec :=
  let sh := bankSh b
  [ [(0x0050#32, none, .pure), (0x0052#32, none, .pure), (0x0054#32, none, .pure),
     (0x0056#32, none, .pure)],
    feSubTrace 0x04dc#32 0x0480#32 c1T0 c1CurY c1Qy 0x0058#32,
    [(0x0058#32, none, .pure), (0x005a#32, none, .pure), (0x005c#32, none, .pure)],
    feSqrCompactTrace 0x092c 0x06fc#32 0x0424#32 c1Sp c1T1 c1T0 0x0060#32,
    [(0x0060#32, none, .pure), (0x0062#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (4#32 <<< sh),
    [(0x0064#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 zs.xIn 4) (limb32 zs.xIn 5) (limb32 zs.xIn 6)
      (limb32 zs.xIn 7) (w8OfNat zs.cVal),
    [(0x0068#32, none, .pure), (0x006a#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (8#32 <<< sh),
    [(0x006c#32, none, .pure), (0x006e#32, none, .pure)],
    push8Trace 0x036c 1 c1T1 (w8OfNat zs.rp2),
    [(0x0070#32, none, .pure), (0x0072#32, none, .pure)],
    push8Trace 0x036c 1 c1T0 (w8OfNat zs.rp),
    [(0x0074#32, none, .pure), (0x0076#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (16#32 <<< sh),
    [(0x0078#32, none, .pure), (0x007a#32, none, .pure)],
    push8Trace 0x0380 2 c1Qy (w8OfNat zs.qyIn),
    [(0x007c#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 zs.rp 4) (limb32 zs.rp 5) (limb32 zs.rp 6)
      (limb32 zs.rp 7) (w8OfNat zs.dW),
    [(0x0080#32, none, .pure), (0x0082#32, none, .pure)],
    pop8Trace 0x0394 0 c1T0 (w8OfNat zs.uVal),
    [(0x0084#32, none, .pure), (0x0088#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (64#32 <<< sh),
    [(0x008a#32, none, .pure), (0x008c#32, none, .pure)],
    pop8Trace 0x03a8 2 c1T1 (w8OfNat zs.tVal),
    [(0x008e#32, none, .pure), (0x0090#32, none, .pure)],
    pop8Trace 0x03bc 3 c1Qy (w8OfNat zs.qyNew),
    [(0x0092#32, none, .pure), (0x0094#32, none, .pure), (0x0096#32, none, .pure),
     (0x0098#32, none, .pure)],
    feSubTrace 0x04dc#32 0x0480#32 c1T0 c1T0 c1T1 0x009a#32,
    [(0x009a#32, none, .pure), (0x009c#32, none, .pure), (0x009e#32, none, .pure)],
    feDblTrace 0x05f4 c1CurY c1T0,
    [(0x00a0#32, some (false, c1IterAddr, 4), .pure), (0x00a2#32, none, .pure),
     (0x00a4#32, none, .pure), (0x00a6#32, none, .pure),
     (0x00aa#32, none, .pure), (0x00ac#32, none, .pure)],
    copy8Trace 0x0418 0x0c94 c1CurY (c1TblY idx),
    [(0x00ae#32, none, .pure), (0x00b2#32, none, .pure)],
    evSetTrace 0x03dc c1ShAddr (128#24 <<< sh),
    [(0x00b4#32, none, .pure)],
    evAdvWaitATrace 0x03e8 c1ShAddr sh,
    [(0x00b6#32, some (false, c1IterAddr, 4), .pure), (0x00b8#32, none, .pure),
     (0x00ba#32, some (true, c1IterAddr, 4), .pure), (0x00bc#32, none, .pure),
     (0x00be#32, none, .pure)] ].flatten

noncomputable def c1BwdIterTrace (b : Fin 3) (idx : Nat) (bs : Ecdh4BwdStep) :
    List CoreStepSpec :=
  let sh := bankSh b
  [ [(0x00ca#32, none, .pure), (0x00cc#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (4#32 <<< sh),
    [(0x00ce#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 bs.xIn 4) (limb32 bs.xIn 5) (limb32 bs.xIn 6)
      (limb32 bs.xIn 7) (w8OfNat bs.invZ2),
    [(0x00d2#32, none, .pure), (0x00d4#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (8#32 <<< sh),
    [(0x00d6#32, none, .pure), (0x00da#32, none, .pure)],
    evSetTrace 0x03dc c1ShAddr (32#24 <<< sh),
    [(0x00dc#32, none, .pure), (0x00e0#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (64#32 <<< sh),
    [(0x00e2#32, none, .pure), (0x00e4#32, none, .pure)],
    pop8Trace 0x0394 0 c1T0 (w8OfNat bs.invZ3),
    [(0x00e6#32, none, .pure), (0x00e8#32, none, .pure)],
    push8Trace 0x036c 1 c1T0 (w8OfNat bs.invZ3),
    [(0x00ea#32, some (false, c1IterAddr, 4), .pure), (0x00ec#32, none, .pure),
     (0x00ee#32, none, .pure), (0x00f0#32, none, .pure), (0x00f4#32, none, .pure)],
    push8Trace 0x036c 1 (c1TblY idx) (w8OfNat bs.yIn),
    [(0x00f6#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 bs.yIn 4) (limb32 bs.yIn 5) (limb32 bs.yIn 6)
      (limb32 bs.yIn 7) (w8OfNat bs.invZ3),
    [(0x00fa#32, none, .pure), (0x00fc#32, none, .pure)],
    pop8Trace 0x0394 0 c1T0 (w8OfNat bs.yRaw),
    [(0x00fe#32, some (false, c1IterAddr, 4), .pure), (0x0100#32, none, .pure),
     (0x0102#32, none, .pure), (0x0104#32, none, .pure),
     (0x0108#32, none, .pure), (0x010a#32, none, .pure)],
    feFreezeTrace 0x059c#32 0x0424#32 (c1TblY idx) c1T0 0x010c#32,
    [(0x010c#32, none, .pure), (0x0110#32, none, .pure)],
    evSetTrace 0x03dc c1ShAddr (128#24 <<< sh),
    [(0x0112#32, none, .pure)],
    evAdvWaitATrace 0x03e8 c1ShAddr sh,
    [(0x0114#32, some (false, c1IterAddr, 4), .pure), (0x0116#32, none, .pure),
     (0x0118#32, some (true, c1IterAddr, 4), .pure), (0x011a#32, none, .pure)] ].flatten

noncomputable def c1Win64LoopTrace : Nat → List CoreStepSpec
  | 0 => []
  | rem + 1 =>
    let j := 7 - rem
    [(0x0126#32, some (false, 0x0e40#32 + BitVec.ofNat 32 (4 * j), 4), .pure),
     (0x0128#32, none, .pure),
     (0x012a#32, some (true, 0x0f40#32 + BitVec.ofNat 32 (4 * j), 4), .pure),
     (0x012c#32, none, .pure), (0x012e#32, none, .pure),
     (0x0130#32, none, .pure), (0x0132#32, none, .pure)] ++
    c1Win64LoopTrace rem

noncomputable def c1WinTrace (b : Fin 3) (acc : Ecdh4Acc) (d4 : Ecdh4Dbl4) (m : Ecdh4Madd)
    (isLast : Bool) : List CoreStepSpec :=
  [ [(0x013c#32, none, .pure), (0x013e#32, none, .pure), (0x0140#32, none, .pure)],
    c1DblNTrace b true acc.y d4.mag d4.sgn d4.zeroQ [d4.s0, d4.s1, d4.s2, d4.s3],
    [(0x0142#32, none, .pure)],
    c1MaddTrace (next2Bank3 b) m,
    [(0x0144#32, some (false, c1IterAddr, 4), .pure), (0x0146#32, none, .pure)],
    if isLast then []
    else [(0x0148#32, none, .pure),
          (0x014a#32, some (true, c1IterAddr, 4), .pure),
          (0x014c#32, none, .pure)] ].flatten

noncomputable def c1WinLoopTrace (k : Nat) (tblX tblY : Nat → Nat) :
    Nat → Fin 3 → List CoreStepSpec
  | 0, _ => []
  | rem + 1, b =>
    let d := 63 - rem
    let prev := ecdh4MainAcc k tblX tblY d
    let d4 := mkDbl4 k (63 - d) tblX tblY prev
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    c1WinTrace b prev d4 m (rem == 0) ++ c1WinLoopTrace k tblX tblY rem (nextBank3 b)

noncomputable def core1FullTraceOf (k px : Nat) (M : Ecdh4Model) : List CoreStepSpec :=
  let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
  let rzW : BitVec 32 := if M.rZero then 0xffffffff#32 else 0#32
  [ [(0x0000#32, none, .pure), (0x0004#32, none, .pure),
     (0x0006#32, some (true, c1ShAddr, 4), .pure),
     (0x0008#32, none, .pure), (0x000a#32, none, .pure),
     (0x000c#32, none, .evWait 1#32), (0x000e#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 px 4) (limb32 px 5) (limb32 px 6) (limb32 px 7)
      (w8OfNat ecdh4R2),
    [(0x0012#32, none, .pure), (0x0014#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (4#32 <<< 0),
    [(0x0016#32, none, .pure), (0x0018#32, none, .pure)],
    pop8Trace 0x03bc 3 c1CurY (w8OfNat M.st1.y2M),
    [(0x001a#32, none, .pure), (0x001c#32, none, .pure), (0x001e#32, none, .pure)],
    feFreezeTrace 0x059c#32 0x0424#32 (c1TblY 0) c1CurY 0x0020#32,
    [(0x0020#32, none, .pure)], syncAllC1Trace c1Sp 0,
    [(0x0022#32, none, .pure), (0x0024#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (4#32 <<< 7),
    [(0x0026#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 M.st1.pxM 4) (limb32 M.st1.pxM 5) (limb32 M.st1.pxM 6)
      (limb32 M.st1.pxM 7) (w8OfNat M.st2.dVal),
    [(0x002a#32, none, .pure), (0x002c#32, none, .pure)],
    pop8Trace 0x03bc 3 c1Qy (w8OfNat M.st2.y1p),
    [(0x002e#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 M.st2.mm 4) (limb32 M.st2.mm 5) (limb32 M.st2.mm 6)
      (limb32 M.st2.mm 7) (w8OfNat M.st2.dX),
    [(0x0032#32, none, .pure), (0x0034#32, none, .pure)],
    pop8Trace 0x0394 0 c1T0 (w8OfNat M.st2.pVal),
    [(0x0036#32, none, .pure), (0x0038#32, none, .pure), (0x003a#32, none, .pure)],
    feDblTrace 0x05f4 c1T0 c1T0,
    [(0x003c#32, none, .pure), (0x003e#32, none, .pure), (0x0040#32, none, .pure),
     (0x0042#32, none, .pure)],
    feSubTrace 0x04dc#32 0x0480#32 c1CurY c1T0 c1Qy 0x0044#32,
    [(0x0044#32, none, .pure), (0x0046#32, none, .pure), (0x0048#32, none, .pure)],
    copy8Trace 0x0418 0x0c94 c1CurY (c1TblY 1),
    [(0x004a#32, none, .pure)], syncAllC1Trace c1Sp 7,
    [(0x004c#32, none, .pure), (0x004e#32, some (true, c1IterAddr, 4), .pure)],
    c1ZadduIterTrace 2 2 (zadduStepAt M.st1 M.st2 0),
    c1ZadduIterTrace 0 3 (zadduStepAt M.st1 M.st2 1),
    c1ZadduIterTrace 1 4 (zadduStepAt M.st1 M.st2 2),
    c1ZadduIterTrace 2 5 (zadduStepAt M.st1 M.st2 3),
    c1ZadduIterTrace 0 6 (zadduStepAt M.st1 M.st2 4),
    c1ZadduIterTrace 1 7 (zadduStepAt M.st1 M.st2 5),
    [(0x00c2#32, none, .pure)], c1SafeGcdTrace M.sg1,
    [(0x00c4#32, none, .pure)], syncAllC1Trace c1Sp 14,
    [(0x00c6#32, none, .pure), (0x00c8#32, some (true, c1IterAddr, 4), .pure)],
    c1BwdIterTrace 0 7 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0),
    c1BwdIterTrace 1 6 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1),
    c1BwdIterTrace 2 5 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2),
    c1BwdIterTrace 0 4 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3),
    c1BwdIterTrace 1 3 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4),
    c1BwdIterTrace 2 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5),
    c1BwdIterTrace 0 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6),
    [(0x011e#32, none, .fifoPop 0 topM),
     (0x0120#32, none, .pure), (0x0122#32, none, .pure), (0x0124#32, none, .pure)],
    c1Win64LoopTrace 8,
    [(0x0134#32, none, .pure)], syncAllC1Trace c1Sp 7,
    [(0x0136#32, none, .pure), (0x013a#32, some (true, c1IterAddr, 4), .pure)],
    c1WinLoopTrace k M.bwd7.tblX M.bwd7.tblY 64 2,
    [(0x014e#32, none, .pure), (0x0150#32, none, .pure), (0x0152#32, none, .pure)],
    feFreezeTrace 0x059c#32 0x0424#32 c1T1 c1T1 0x0154#32,
    [(0x0154#32, none, .pure), (0x0156#32, none, .pure)],
    isZeroMaskTrace 0x0cc8#32 c1T1 0x015a#32,
    [(0x015a#32, none, .fifoPush 2 rzW),
     (0x015c#32, none, .pure), (0x015e#32, none, .pure), (0x0160#32, none, .pure)],
    copy8Trace 0x0418 0x0c94 c1SavedY c1CurY,
    [(0x0162#32, none, .pure)], syncAllC1Trace c1Sp 0,
    [(0x0164#32, none, .pure), (0x0166#32, none, .pure), (0x0168#32, none, .pure)],
    c1DblNTrace 1 false M.win0Dbl4.accOut.y 0 0 false [M.dbl1Step],
    [(0x016a#32, none, .pure)], c1SafeGcdTrace M.sg2,
    [(0x016c#32, none, .pure)], syncAllC1Trace c1Sp 0,
    [(0x016e#32, none, .pure), (0x0170#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (4#32 <<< 7),
    [(0x0172#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 M.xFin 4) (limb32 M.xFin 5) (limb32 M.xFin 6)
      (limb32 M.xFin 7) (w8OfNat M.d2) ].flatten

noncomputable def core1FullTrace (inp : P256Ecdh4Input) : List CoreStepSpec :=
  core1FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
    (mkEcdh4Model (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2))

/-! ## 3. Secret-Independent Public Observation Trace (`core1_pubObs`) -/

private theorem pubObs_c1_m2h (a b : Nat) :
    (mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 a 4) (limb32 a 5) (limb32 a 6) (limb32 a 7)
      (w8OfNat b)).map CoreStepSpec.pubObs =
    (mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 0 4) (limb32 0 5) (limb32 0 6) (limb32 0 7)
      (w8OfNat 0)).map CoreStepSpec.pubObs := by
  rw [← fe8OfNat_toList b, ← fe8OfNat_toList 0]
  exact pubObs_mul2Helper_indep 0x0b9c 0 1 c1Sp
    (fe8OfNat a) (fe8OfNat b) (fe8OfNat 0) (fe8OfNat 0)

private theorem pubObs_c1_push8 (pc : Nat) (f : FifoId) (ptr : BitVec 32) (x : Nat) :
    (push8Trace pc f ptr (w8OfNat x)).map CoreStepSpec.pubObs =
    (push8Trace pc f ptr (w8OfNat 0)).map CoreStepSpec.pubObs :=
  pubObs_push8_indep pc f ptr _ _ (w8_len x) (w8_len 0)

private theorem pubObs_c1_pop8 (pc : Nat) (f : FifoId) (ptr : BitVec 32) (x : Nat) :
    (pop8Trace pc f ptr (w8OfNat x)).map CoreStepSpec.pubObs =
    (pop8Trace pc f ptr (w8OfNat 0)).map CoreStepSpec.pubObs :=
  pubObs_pop8_indep pc f ptr _ _ (w8_len x) (w8_len 0)

private theorem pubObs_c1DblIter (b : Fin 3) (s₁ s₂ : Ecdh4DblStep) (isLast : Bool) :
    (c1DblIterTrace b s₁ isLast).map CoreStepSpec.pubObs =
    (c1DblIterTrace b s₂ isLast).map CoreStepSpec.pubObs := by
  unfold c1DblIterTrace
  cases isLast <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.flatten_nil,
      List.map_append, pubObs_c1_push8, pubObs_c1_pop8, pubObs_c1_m2h]

private theorem pubObs_c1DblLoop : ∀ (b : Fin 3) (xs ys : List Ecdh4DblStep),
    xs.length = ys.length →
    (c1DblLoopTrace b xs).map CoreStepSpec.pubObs = (c1DblLoopTrace b ys).map CoreStepSpec.pubObs
  | _, [], [], _ => rfl
  | b, [x], [y], _ => pubObs_c1DblIter b x y true
  | b, x :: x2 :: xr, y :: y2 :: yr, hlen => by
    simp only [c1DblLoopTrace, List.map_append]
    rw [pubObs_c1DblIter b x y false,
      pubObs_c1DblLoop (nextBank3 b) (x2 :: xr) (y2 :: yr)
        (by simp only [List.length_cons] at hlen ⊢; omega)]
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen
  | _, [_], _ :: _ :: _, hlen => by simp at hlen
  | _, _ :: _ :: _, [_], hlen => by simp at hlen

private theorem pubObs_c1DblN (b : Fin 3) (scan : Bool) (y₁ y₂ m₁ m₂ s₁ s₂ : Nat)
    (zq₁ zq₂ : Bool) (xs ys : List Ecdh4DblStep) (hlen : xs.length = ys.length) :
    (c1DblNTrace b scan y₁ m₁ s₁ zq₁ xs).map CoreStepSpec.pubObs =
    (c1DblNTrace b scan y₂ m₂ s₂ zq₂ ys).map CoreStepSpec.pubObs := by
  unfold c1DblNTrace
  cases scan <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.flatten_nil,
      List.map_append, List.map_cons, List.map_nil, CoreStepSpec.pubObs, BioIoOp.commKind,
      pubObs_c1_push8, pubObs_c1DblLoop (nextBank3 b) xs ys hlen]

private theorem pubObs_c1Madd (b : Fin 3) (m₁ m₂ : Ecdh4Madd) :
    (c1MaddTrace b m₁).map CoreStepSpec.pubObs = (c1MaddTrace b m₂).map CoreStepSpec.pubObs := by
  unfold c1MaddTrace
  simp only [List.flatten_cons, List.flatten_nil, List.map_append, List.map_cons, List.map_nil,
    CoreStepSpec.pubObs, BioIoOp.commKind, pubObs_c1_push8, pubObs_c1_pop8, pubObs_c1_m2h]

private theorem pubObs_c1SgBatch (sg₁ sg₂ : Ecdh4SgRun) (b : Nat) (isLast : Bool) :
    (c1SgBatchTrace sg₁ b isLast).map CoreStepSpec.pubObs =
    (c1SgBatchTrace sg₂ b isLast).map CoreStepSpec.pubObs := by
  unfold c1SgBatchTrace
  cases isLast <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.flatten_nil,
      List.map_append, List.map_cons, List.map_nil, CoreStepSpec.pubObs, BioIoOp.commKind]

private theorem pubObs_c1SgLoop (sg₁ sg₂ : Ecdh4SgRun) : ∀ (b k : Nat),
    (c1SgLoopTrace sg₁ b k).map CoreStepSpec.pubObs =
    (c1SgLoopTrace sg₂ b k).map CoreStepSpec.pubObs
  | _, 0 => rfl
  | b, 1 => pubObs_c1SgBatch sg₁ sg₂ b true
  | b, k + 2 => by
    simp only [c1SgLoopTrace, List.map_append]
    rw [pubObs_c1SgBatch sg₁ sg₂ b false, pubObs_c1SgLoop sg₁ sg₂ (b + 1) (k + 1)]

private theorem pubObs_c1SafeGcd (sg : Ecdh4SgRun) :
    (c1SafeGcdTrace sg).map CoreStepSpec.pubObs =
    (c1SafeGcdTrace (mkSgRun 0 0)).map CoreStepSpec.pubObs := by
  unfold c1SafeGcdTrace
  simp only [List.flatten_cons, List.flatten_nil, List.map_append, List.map_cons, List.map_nil,
    CoreStepSpec.pubObs, BioIoOp.commKind, pubObs_c1_pop8,
    pubObs_c1SgLoop sg (mkSgRun 0 0) 0 20]

private theorem pubObs_c1ZadduIter (b : Fin 3) (idx : Nat) (z : Ecdh4ZadduStep) :
    (c1ZadduIterTrace b idx z).map CoreStepSpec.pubObs =
    (c1ZadduIterTrace b idx (mkZadduStep 0 0 0 0 0)).map CoreStepSpec.pubObs := by
  unfold c1ZadduIterTrace
  simp only [List.flatten_cons, List.flatten_nil, List.map_append, pubObs_c1_push8,
    pubObs_c1_pop8, pubObs_c1_m2h]

private theorem pubObs_c1BwdIter (b : Fin 3) (idx : Nat) (bs : Ecdh4BwdStep) :
    (c1BwdIterTrace b idx bs).map CoreStepSpec.pubObs =
    (c1BwdIterTrace b idx (ecdh4BwdStepAt (mkEcdh4Model 0 0 0).fwd6 0 0)).map CoreStepSpec.pubObs :=
      by
  unfold c1BwdIterTrace
  simp only [List.flatten_cons, List.flatten_nil, List.map_append, pubObs_c1_push8,
    pubObs_c1_pop8, pubObs_c1_m2h]

private theorem pubObs_c1Win (b : Fin 3) (a₁ a₂ : Ecdh4Acc) (d₁ d₂ : Ecdh4Dbl4)
    (m₁ m₂ : Ecdh4Madd) (isLast : Bool) :
    (c1WinTrace b a₁ d₁ m₁ isLast).map CoreStepSpec.pubObs =
    (c1WinTrace b a₂ d₂ m₂ isLast).map CoreStepSpec.pubObs := by
  unfold c1WinTrace
  cases isLast <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.flatten_nil,
      List.map_append] <;>
    rw [pubObs_c1DblN b true a₁.y a₂.y d₁.mag d₂.mag d₁.sgn d₂.sgn d₁.zeroQ d₂.zeroQ
        [d₁.s0, d₁.s1, d₁.s2, d₁.s3] [d₂.s0, d₂.s1, d₂.s2, d₂.s3] rfl,
      pubObs_c1Madd (next2Bank3 b) m₁ m₂]

private theorem pubObs_c1WinLoop (k : Nat) (tx ty : Nat → Nat) :
    ∀ (rem : Nat) (b : Fin 3),
      (c1WinLoopTrace k tx ty rem b).map CoreStepSpec.pubObs =
      (c1WinLoopTrace 0 (fun _ => 0) (fun _ => 0) rem b).map CoreStepSpec.pubObs
  | 0, _ => rfl
  | rem + 1, b => by
    dsimp only [c1WinLoopTrace]
    simp only [List.map_append]
    rw [pubObs_c1Win b _ _ _ _ _ _ (rem == 0), pubObs_c1WinLoop k tx ty rem (nextBank3 b)]

private theorem core1_pubObs_of (k₁ px₁ k₂ px₂ : Nat) (M₁ M₂ : Ecdh4Model) :
    (core1FullTraceOf k₁ px₁ M₁).map CoreStepSpec.pubObs =
    (core1FullTraceOf k₂ px₂ M₂).map CoreStepSpec.pubObs := by
  unfold core1FullTraceOf
  simp only [List.flatten_cons, List.flatten_nil, List.map_append, List.map_cons, List.map_nil,
    CoreStepSpec.pubObs, BioIoOp.commKind, pubObs_c1_m2h, pubObs_c1_pop8, pubObs_c1ZadduIter,
    pubObs_c1SafeGcd, pubObs_c1BwdIter, pubObs_c1WinLoop]
  rw [pubObs_c1DblN 1 false M₁.win0Dbl4.accOut.y M₂.win0Dbl4.accOut.y 0 0 0 0 false false
    [M₁.dbl1Step] [M₂.dbl1Step] rfl]

/-- Universal secret-independence of Core 1's full `(pc, memAccess, commKind)` trace! -/
theorem core1_pubObs (inp₁ inp₂ : P256Ecdh4Input) :
    (core1FullTrace inp₁).map CoreStepSpec.pubObs =
    (core1FullTrace inp₂).map CoreStepSpec.pubObs :=
  core1_pubObs_of _ _ _ _ _ _

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
