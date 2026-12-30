/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.DriverKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StripOpsKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core3Blocks

/-!
# Core 3 Geometry, Full Trace & `core3_pubObs` (`Ecdh4Bio.Core3Parts`)

Core 3 (`p256_ecdh_4core_c3`) shared infrastructure:
1. Stack geometry (`c3Sp = 0x0e60#32`, `c3Htbl 0..5` / `c3ZOrig..c3Tmp3`, `c3Z..c3T2`, `.rodata`
   `0x0d64`/`0x0d84`).
2. Exact instruction-level trace `core3FullTrace inp` (including `run_sg_c3`, `calc_A_pre_c3`,
   `do_dbl_n_c3`, and `do_madd_2y_c3`).
3. Secret-independence `core3_pubObs`.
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

/-! ## 1. Core 3 Stack Geometry & Framing Helpers -/

def c3Sp : BitVec 32 := 0x0e60#32
def c3ShAddr : BitVec 32 := 0x0e60#32
def c3IterAddr : BitVec 32 := 0x0e64#32
def c3CntAddr : BitVec 32 := 0x0e68#32
def c3RaAddr : BitVec 32 := 0x0e6c#32
def c3Ra2Addr : BitVec 32 := 0x0e70#32
def c3ZeroQAddr : BitVec 32 := 0x0e74#32
def c3ZeroPAddr : BitVec 32 := 0x0e78#32
def c3TmpAddr : BitVec 32 := 0x0e7c#32
def c3Htbl (i : Nat) : BitVec 32 := 0x0e80#32 + BitVec.ofNat 32 (32 * i)
def c3ZOrig : BitVec 32 := 0x0e80#32
def c3ZsqOrig : BitVec 32 := 0x0ea0#32
def c3Z3 : BitVec 32 := 0x0ec0#32
def c3ZFin : BitVec 32 := 0x0ee0#32
def c3Tmp3 : BitVec 32 := 0x0f00#32
def c3Z : BitVec 32 := 0x0f40#32
def c3Zsq : BitVec 32 := 0x0f60#32
def c3Y4 : BitVec 32 := 0x0f80#32
def c3A : BitVec 32 := 0x0fa0#32
def c3T1 : BitVec 32 := 0x0fc0#32
def c3T2 : BitVec 32 := 0x0fe0#32
def c3RodataR : BitVec 32 := 0x0d64#32
def c3RodataR2 : BitVec 32 := 0x0d84#32

theorem c3_rodata_le_873 :
    (imemWordsOfImage (imgOfCore 3)).length ≤ 873 := by decide +kernel

theorem c3_imem_preserve {im₀ im₁ : Imem} {lo hi : Nat}
    (him : ImemMatchesImage im₀ (imgOfCore 3))
    (hag : imemAgreeOutside im₀ im₁ lo hi) (hlo : 900 ≤ lo) :
    ImemMatchesImage im₁ (imgOfCore 3) := fun w hw => by
  have hlt : w < 873 := Nat.lt_of_lt_of_le hw c3_rodata_le_873
  rw [hag w (by omega) (.inl (by omega))]
  exact him w hw

theorem c3_imem_preserve_two {im₀ im₁ : Imem} {lo1 hi1 lo2 hi2 : Nat}
    (him : ImemMatchesImage im₀ (imgOfCore 3))
    (hag : ∀ w : Nat, w < 1024 → (w < lo1 ∨ hi1 ≤ w) → (w < lo2 ∨ hi2 ≤ w) →
      im₁.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))
    (hlo1 : 900 ≤ lo1) (hlo2 : 900 ≤ lo2) :
    ImemMatchesImage im₁ (imgOfCore 3) := fun w hw => by
  have hlt : w < 873 := Nat.lt_of_lt_of_le hw c3_rodata_le_873
  rw [hag w (by omega) (.inl (by omega)) (.inl (by omega))]
  exact him w hw

theorem c3_stack_sp80 : isCoreStackAddr 3 (c3Sp - 80#32) := by
  unfold isCoreStackAddr coreStackBase c3Sp; decide
theorem c3_stack_sh : isCoreStackAddr 3 c3ShAddr := by
  unfold isCoreStackAddr coreStackBase c3ShAddr; decide
theorem c3_stack_zOrig : isCoreStackAddr 3 c3ZOrig ∧ c3ZOrig.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c3ZOrig; decide
theorem c3_stack_zsqOrig : isCoreStackAddr 3 c3ZsqOrig ∧ c3ZsqOrig.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c3ZsqOrig; decide
theorem c3_stack_z3 : isCoreStackAddr 3 c3Z3 ∧ c3Z3.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c3Z3; decide
theorem c3_stack_zFin : isCoreStackAddr 3 c3ZFin ∧ c3ZFin.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c3ZFin; decide
theorem c3_stack_tmp3 : isCoreStackAddr 3 c3Tmp3 ∧ c3Tmp3.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c3Tmp3; decide
theorem c3_stack_z : isCoreStackAddr 3 c3Z ∧ c3Z.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c3Z; decide
theorem c3_stack_zsq : isCoreStackAddr 3 c3Zsq ∧ c3Zsq.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c3Zsq; decide
theorem c3_stack_y4 : isCoreStackAddr 3 c3Y4 ∧ c3Y4.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c3Y4; decide
theorem c3_stack_a : isCoreStackAddr 3 c3A ∧ c3A.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c3A; decide
theorem c3_stack_t1 : isCoreStackAddr 3 c3T1 ∧ c3T1.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c3T1; decide
theorem c3_stack_t2 : isCoreStackAddr 3 c3T2 ∧ c3T2.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c3T2; decide

theorem c3_local_of_stack {p : BitVec 32} (h : isCoreStackAddr 3 p) : isLocalWordAddr p :=
  ⟨h.2.1, h.2.2⟩

theorem c3_htbl_toNat {i : Nat} (hi : i < 6) : (c3Htbl i).toNat = 0x0e80 + 32 * i := by
  unfold c3Htbl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp [Nat.mod_eq_of_lt (by omega : 32 * i < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0x0e80 + 32 * i < 2 ^ 32)]

theorem c3_stack_htbl {i : Nat} (hi : i < 6) :
    isCoreStackAddr 3 (c3Htbl i) ∧ (c3Htbl i).toNat + 32 ≤ 0x1000 := by
  have htn := c3_htbl_toNat hi
  have hbase : coreStackBase 3 = 0x0e10 := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> omega

/-! ## 2. Core 3 Exact Full-Program Trace Definitions -/

noncomputable def c3Mul2Trace (outPtr aPtr bPtr retPc : BitVec 32) (a b : Nat) :
    List CoreStepSpec :=
  feMul2Trace 0x0b80 0x06e0#32 0x044c#32 3 2 c3Sp outPtr aPtr bPtr retPc
    (fe8OfNat a) (fe8OfNat b) (mul2HWords a b)

noncomputable def c3RunSgTrace (b : Fin 3) (sg : Ecdh4SgRun) : List CoreStepSpec :=
  [ [(0x01c4#32, some (true, c3RaAddr, 4), .pure),
     (0x01c6#32, none, .pure), (0x01c8#32, none, .pure), (0x01ca#32, none, .pure)],
    feFreezeTrace 0x0688#32 0x044c#32 c3T1 c3Z 0x01cc#32,
    [(0x01cc#32, none, .pure), (0x01ce#32, none, .pure)],
    push8Trace 0x036c 0 c3T1 (w8OfNat sg.zFr),
    [(0x01d0#32, none, .pure), (0x01d2#32, none, .pure)],
    pop8Trace 0x03bc 1 c3Z (w8OfNat sg.dOut),
    [(0x01d4#32, some (false, c3RaAddr, 4), .pure), (0x01d6#32, none, .pure)],
    syncAllC3Trace c3Sp (bankSh b) ].flatten

noncomputable def c3CalcAPreTrace : List CoreStepSpec :=
  [ [(0x01d8#32, some (true, c3Ra2Addr, 4), .pure),
     (0x01da#32, none, .pure), (0x01dc#32, none, .pure),
     (0x01de#32, none, .pure), (0x01e0#32, none, .pure)],
    feAddC3Trace c3A c3T1 c3Zsq 0x01e2#32,
    [(0x01e2#32, none, .pure), (0x01e4#32, none, .pure),
     (0x01e6#32, none, .pure), (0x01e8#32, none, .pure)],
    feSubTrace 0x05c8#32 0x04a8#32 c3T1 c3T1 c3Zsq 0x01ea#32,
    [(0x01ea#32, none, .pure), (0x01ec#32, none, .pure),
     (0x01ee#32, none, .pure), (0x01f0#32, none, .pure)],
    feAddC3Trace c3Tmp3 c3T1 c3T1 0x01f2#32,
    [(0x01f2#32, none, .pure), (0x01f4#32, none, .pure),
     (0x01f6#32, none, .pure), (0x01f8#32, none, .pure)],
    feAddC3Trace c3T1 c3T1 c3Tmp3 0x01fa#32,
    [(0x01fa#32, some (false, c3Ra2Addr, 4), .pure), (0x01fc#32, none, .pure)] ].flatten

noncomputable def c3DblIterTrace (b : Fin 3) (s : Ecdh4DblStep) (isLast : Bool) :
    List CoreStepSpec :=
  let sh := bankSh b
  [ [(0x021e#32, none, .pure), (0x0220#32, none, .pure),
     (0x0222#32, none, .pure), (0x0224#32, none, .pure)],
    c3Mul2Trace c3Z c3T2 c3Z 0x0228#32 s.yIn s.zIn,
    [(0x0228#32, none, .pure), (0x022a#32, none, .pure)],
    push8Trace 0x03a8 3 c3Z (w8OfNat s.zNew),
    [(0x022c#32, none, .pure), (0x022e#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (4#24 <<< sh),
    [(0x0230#32, none, .pure), (0x0232#32, none, .pure)],
    pop8Trace 0x03d0 2 c3T1 (w8OfNat s.dVal),
    [(0x0234#32, none, .pure), (0x0236#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (8#24 <<< sh),
    [(0x0238#32, none, .pure), (0x023a#32, none, .pure), (0x023c#32, none, .pure)],
    feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3Y4 c3T1 0x023e#32,
    [(0x023e#32, none, .pure), (0x0240#32, none, .pure)],
    pop8Trace 0x03d0 2 c3Zsq (w8OfNat s.zsqNew),
    [(0x0242#32, none, .pure), (0x0244#32, none, .pure)],
    push8Trace 0x03a8 3 c3Y4 (w8OfNat s.y4),
    [(0x0246#32, none, .pure), (0x0248#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (16#24 <<< sh),
    [(0x024a#32, none, .pure), (0x024c#32, none, .pure)],
    pop8Trace 0x03d0 2 c3T1 (w8OfNat s.xNew),
    [(0x024e#32, some (false, c3CntAddr, 4), .pure), (0x0250#32, none, .pure),
     (0x0252#32, some (true, c3CntAddr, 4), .pure), (0x0254#32, none, .pure)],
    if isLast then
      [(0x026a#32, none, .pure), (0x026e#32, none, .pure)] ++
      evWaitTrace 0x03e4 c3ShAddr (32#32 <<< sh)
    else
      [ [(0x0256#32, none, .pure)],
        c3CalcAPreTrace,
        [(0x0258#32, none, .pure), (0x025c#32, none, .pure)],
        evWaitTrace 0x03e4 c3ShAddr (32#32 <<< sh),
        [(0x025e#32, none, .pure), (0x0260#32, none, .pure),
         (0x0262#32, none, .pure), (0x0264#32, none, .pure)],
        c3Mul2Trace c3A c3A c3T1 0x0268#32 s.aPreA s.aPreT,
        [(0x0268#32, none, .pure)] ].flatten,
    [(0x0270#32, none, .pure), (0x0274#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (64#24 <<< sh),
    [(0x0276#32, none, .pure), (0x027a#32, none, .pure)],
    evWaitTrace 0x03e4 c3ShAddr (128#32 <<< sh),
    [(0x027c#32, some (false, c3CntAddr, 4), .pure), (0x027e#32, none, .pure)],
    if isLast then []
    else
      [(0x0280#32, none, .pure), (0x0282#32, none, .pure)] ++
      pop8Trace 0x03d0 2 c3T2 (w8OfNat s.yNew) ++
      [(0x0284#32, none, .pure), (0x0286#32, none, .pure)] ++
      push8Trace 0x0380 1 c3A (w8OfNat s.aNext),
    [(0x0288#32, none, .pure)],
    c3AdvSetATrace 0x03fc c3Sp sh,
    [(0x028a#32, some (false, c3CntAddr, 4), .pure), (0x028c#32, none, .pure)] ].flatten

noncomputable def c3DblLoopTrace : Fin 3 → List Ecdh4DblStep → List CoreStepSpec
  | _, [] => []
  | b, [s] => c3DblIterTrace b s true
  | b, s :: rest => c3DblIterTrace b s false ++ c3DblLoopTrace (nextBank3 b) rest

noncomputable def c3DblNTrace (b : Fin 3) (acc : Ecdh4Acc) (a0 : Nat)
    (steps : List Ecdh4DblStep) : List CoreStepSpec :=
  let (pA, pT) := calcAPre acc.x acc.zsq
  [ [(0x0200#32, some (true, c3RaAddr, 4), .pure),
     (0x0202#32, some (true, c3CntAddr, 4), .pure),
     (0x0204#32, none, .pure), (0x0206#32, none, .pure)],
    pop8Trace 0x03d0 2 c3T1 (w8OfNat acc.x),
    [(0x0208#32, none, .pure), (0x020a#32, none, .pure)],
    pop8Trace 0x03bc 1 c3T2 (w8OfNat acc.y),
    [(0x020c#32, none, .pure)],
    c3CalcAPreTrace,
    [(0x020e#32, none, .pure), (0x0210#32, none, .pure),
     (0x0212#32, none, .pure), (0x0214#32, none, .pure)],
    c3Mul2Trace c3A c3A c3T1 0x0218#32 pA pT,
    [(0x0218#32, none, .pure), (0x021a#32, none, .pure)],
    push8Trace 0x0380 1 c3A (w8OfNat a0),
    [(0x021c#32, none, .pure)],
    c3AdvSetATrace 0x03fc c3Sp (bankSh b),
    c3DblLoopTrace (nextBank3 b) steps,
    [(0x028e#32, some (false, c3RaAddr, 4), .pure), (0x0290#32, none, .pure)] ].flatten

noncomputable def c3MaddTrace (b : Fin 3) (m : Ecdh4Madd) : List CoreStepSpec :=
  let sh0 := bankSh b
  let sh1 := bankSh (nextBank3 b)
  let zqW : BitVec 32 := if m.zeroQ then 0xffffffff#32 else 0#32
  let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
  [ [(0x0294#32, some (true, c3RaAddr, 4), .pure),
     (0x0296#32, none, .pure), (0x0298#32, none, .pure), (0x029a#32, none, .pure)],
    copy8Trace 0x0440 0x0d24 c3Z c3ZOrig,
    [(0x029c#32, none, .pure), (0x029e#32, none, .pure), (0x02a0#32, none, .pure)],
    copy8Trace 0x0440 0x0d24 c3Zsq c3ZsqOrig,
    [(0x02a2#32, none, .pure), (0x02a4#32, none, .pure), (0x02a6#32, none, .pure)],
    feFreezeTrace 0x0688#32 0x044c#32 c3T1 c3Z 0x02a8#32,
    [(0x02a8#32, none, .pure), (0x02aa#32, none, .pure)],
    isZeroMaskTrace 0x0d4c#32 c3T1 0x02ae#32,
    [(0x02ae#32, some (true, c3ZeroPAddr, 4), .pure),
     (0x02b0#32, none, .fifoPop 2 zqW),
     (0x02b2#32, some (true, c3ZeroQAddr, 4), .pure),
     (0x02b4#32, none, .fifoPush 1 zpW),
     (0x02b6#32, none, .pure), (0x02b8#32, none, .pure)],
    push8Trace 0x0380 1 c3Zsq (w8OfNat m.accIn.zsq),
    [(0x02ba#32, none, .pure), (0x02bc#32, none, .pure),
     (0x02be#32, none, .pure), (0x02c0#32, none, .pure)],
    c3Mul2Trace c3Y4 c3Z c3Zsq 0x02c4#32 m.accIn.z m.accIn.zsq,
    [(0x02c4#32, none, .pure), (0x02c6#32, none, .pure)],
    push8Trace 0x03a8 3 c3Y4 (w8OfNat m.z1_3),
    [(0x02c8#32, none, .pure), (0x02ca#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (4#24 <<< sh0),
    [(0x02cc#32, none, .pure), (0x02ce#32, none, .pure)],
    pop8Trace 0x03d0 2 c3T1 (w8OfNat m.h2),
    [(0x02d0#32, none, .pure), (0x02d2#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (8#24 <<< sh0),
    [(0x02d4#32, none, .pure), (0x02d6#32, none, .pure),
     (0x02d8#32, none, .pure), (0x02da#32, none, .pure)],
    c3Mul2Trace c3Z3 c3T1 c3Z 0x02de#32 m.h2 m.accIn.z,
    [(0x02de#32, none, .pure), (0x02e0#32, none, .pure)],
    push8Trace 0x03a8 3 c3Z3 (w8OfNat m.z3),
    [(0x02e2#32, none, .pure), (0x02e4#32, none, .pure)],
    pop8Trace 0x03d0 2 c3Zsq (w8OfNat m.zsqOut),
    [(0x02e6#32, none, .pure)],
    c3AdvSetATrace 0x03fc c3Sp sh0,
    [(0x02e8#32, none, .pure), (0x02ea#32, none, .pure)],
    pop8Trace 0x03d0 2 c3T1 (w8OfNat m.accIn.x),
    [(0x02ec#32, none, .pure), (0x02ee#32, none, .pure)],
    pop8Trace 0x03d0 2 c3T2 (w8OfNat m.iVal),
    [(0x02f0#32, none, .pure), (0x02f2#32, none, .pure),
     (0x02f4#32, none, .pure), (0x02f6#32, none, .pure)],
    c3Mul2Trace c3A c3T1 c3T2 0x02fa#32 m.accIn.x m.iVal,
    [(0x02fa#32, none, .pure), (0x02fc#32, none, .pure)],
    push8Trace 0x03a8 3 c3A (w8OfNat m.vVal),
    [(0x02fe#32, none, .pure), (0x0300#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (4#24 <<< sh1),
    [(0x0302#32, none, .pure), (0x0304#32, none, .pure)],
    pop8Trace 0x03d0 2 c3T1 (w8OfNat m.jVal),
    [(0x0306#32, none, .pure), (0x0308#32, none, .pure)],
    pop8Trace 0x03d0 2 c3T2 (w8OfNat m.accIn.y),
    [(0x030a#32, none, .pure), (0x030c#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (8#24 <<< sh1),
    [(0x030e#32, none, .pure), (0x0310#32, none, .pure),
     (0x0312#32, none, .pure), (0x0314#32, none, .pure)],
    c3Mul2Trace c3A c3T1 c3T2 0x0318#32 m.jVal m.accIn.y,
    [(0x0318#32, none, .pure), (0x031a#32, none, .pure)],
    push8Trace 0x0394 2 c3A (w8OfNat m.p2),
    [(0x031c#32, none, .pure), (0x0320#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (32#24 <<< sh1),
    [(0x0322#32, none, .pure), (0x0326#32, none, .pure)],
    evWaitTrace 0x03e4 c3ShAddr (128#32 <<< sh1),
    [(0x0328#32, none, .pure)],
    c3AdvSetATrace 0x03fc c3Sp sh1,
    [(0x032a#32, none, .pure), (0x032c#32, none, .pure), (0x032e#32, none, .pure)],
    copy8Trace 0x0440 0x0d24 c3Z3 c3Z,
    [(0x0330#32, some (false, c3ZeroPAddr, 4), .pure),
     (0x0332#32, some (false, c3ZeroQAddr, 4), .pure),
     (0x0334#32, none, .pure), (0x0338#32, none, .pure),
     (0x033c#32, some (true, c3TmpAddr, 4), .pure),
     (0x033e#32, none, .pure), (0x0340#32, none, .pure),
     (0x0344#32, none, .pure), (0x0348#32, none, .pure)],
    cmov8Trace 0x0446 0x0d34 c3Z c3RodataR,
    [(0x034a#32, some (false, c3TmpAddr, 4), .pure),
     (0x034c#32, none, .pure), (0x034e#32, none, .pure),
     (0x0352#32, none, .pure), (0x0356#32, none, .pure)],
    cmov8Trace 0x0446 0x0d34 c3Zsq c3RodataR,
    [(0x0358#32, some (false, c3ZeroQAddr, 4), .pure),
     (0x035a#32, none, .pure), (0x035c#32, none, .pure), (0x035e#32, none, .pure)],
    cmov8Trace 0x0446 0x0d34 c3Z c3ZOrig,
    [(0x0360#32, some (false, c3ZeroQAddr, 4), .pure),
     (0x0362#32, none, .pure), (0x0364#32, none, .pure), (0x0366#32, none, .pure)],
    cmov8Trace 0x0446 0x0d34 c3Zsq c3ZsqOrig,
    [(0x0368#32, some (false, c3RaAddr, 4), .pure), (0x036a#32, none, .pure)] ].flatten

noncomputable def c3ZadduIterTrace (b : Fin 3) (i : Nat) (zs : Ecdh4ZadduStep) :
    List CoreStepSpec :=
  let sh := bankSh b
  [ [(0x0056#32, some (false, c3IterAddr, 4), .pure), (0x0058#32, none, .pure),
     (0x005a#32, none, .pure), (0x005c#32, none, .pure), (0x0060#32, none, .pure)],
    pop8Trace 0x03d0 2 (c3Htbl i) (w8OfNat zs.h2),
    [(0x0062#32, none, .pure), (0x0064#32, none, .pure)],
    pop8Trace 0x03d0 2 c3T2 (w8OfNat zs.aIn),
    [(0x0066#32, some (false, c3IterAddr, 4), .pure), (0x0068#32, none, .pure),
     (0x006a#32, none, .pure), (0x006c#32, none, .pure), (0x0070#32, none, .pure),
     (0x0072#32, none, .pure), (0x0074#32, none, .pure)],
    c3Mul2Trace c3Z c3Z (c3Htbl i) 0x0078#32 zs.zIn zs.h2,
    [(0x0078#32, none, .pure), (0x007a#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (4#24 <<< sh),
    [(0x007c#32, none, .pure), (0x007e#32, none, .pure)],
    pop8Trace 0x03d0 2 c3T1 (w8OfNat zs.cVal),
    [(0x0080#32, none, .pure), (0x0082#32, none, .pure),
     (0x0084#32, none, .pure), (0x0086#32, none, .pure)],
    c3Mul2Trace c3A c3T2 c3T1 0x008a#32 zs.aIn zs.cVal,
    [(0x008a#32, none, .pure), (0x008c#32, none, .pure)],
    push8Trace 0x03a8 3 c3A (w8OfNat zs.w2),
    [(0x008e#32, none, .pure), (0x0090#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (8#24 <<< sh),
    [(0x0092#32, none, .pure), (0x0094#32, none, .pure)],
    pop8Trace 0x03d0 2 c3T1 (w8OfNat zs.dVal),
    [(0x0096#32, none, .pure), (0x0098#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (16#24 <<< sh),
    [(0x009a#32, none, .pure), (0x009c#32, none, .pure)],
    pop8Trace 0x03d0 2 c3T2 (w8OfNat zs.qyIn),
    [(0x009e#32, none, .pure), (0x00a2#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (32#24 <<< sh),
    [(0x00a4#32, none, .pure), (0x00a6#32, none, .pure),
     (0x00a8#32, none, .pure), (0x00aa#32, none, .pure)],
    c3Mul2Trace c3A c3T2 c3T1 0x00ae#32 zs.qyIn zs.dVal,
    [(0x00ae#32, none, .pure), (0x00b0#32, none, .pure),
     (0x00b2#32, none, .pure), (0x00b4#32, none, .pure)],
    feAddC3Trace c3T1 c3A c3A 0x00b6#32,
    [(0x00b6#32, none, .pure), (0x00b8#32, none, .pure)],
    push8Trace 0x0394 2 c3A (w8OfNat zs.tVal),
    [(0x00ba#32, none, .pure), (0x00bc#32, none, .pure)],
    push8Trace 0x03a8 3 c3T1 (w8OfNat zs.qyNew),
    [(0x00be#32, none, .pure)],
    syncAllC3Trace c3Sp sh,
    [(0x00c0#32, some (false, c3IterAddr, 4), .pure), (0x00c2#32, none, .pure),
     (0x00c4#32, some (true, c3IterAddr, 4), .pure), (0x00c6#32, none, .pure),
     (0x00c8#32, none, .pure)] ].flatten

noncomputable def c3BwdIterTrace (b : Fin 3) (i : Nat) (bs : Ecdh4BwdStep) (h2v : Nat)
    (isLast : Bool) : List CoreStepSpec :=
  let sh := bankSh b
  [ [(0x00d2#32, none, .pure), (0x00d4#32, none, .pure), (0x00d6#32, none, .pure)],
    feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3Zsq c3Z 0x00da#32,
    [(0x00da#32, none, .pure), (0x00dc#32, none, .pure)],
    push8Trace 0x0380 1 c3Zsq (w8OfNat bs.invZ2),
    [(0x00de#32, none, .pure), (0x00e0#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (4#24 <<< sh),
    [(0x00e2#32, none, .pure), (0x00e4#32, none, .pure),
     (0x00e6#32, none, .pure), (0x00e8#32, none, .pure)],
    c3Mul2Trace c3Y4 c3Zsq c3Z 0x00ec#32 bs.invZ2 bs.invZIn,
    [(0x00ec#32, none, .pure), (0x00ee#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (8#24 <<< sh),
    [(0x00f0#32, none, .pure), (0x00f4#32, none, .pure)],
    evWaitTrace 0x03e4 c3ShAddr (32#32 <<< sh),
    [(0x00f6#32, none, .pure), (0x00f8#32, none, .pure)],
    push8Trace 0x036c 0 c3Y4 (w8OfNat bs.invZ3),
    [(0x00fa#32, none, .pure), (0x00fe#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (64#24 <<< sh),
    [(0x0100#32, some (false, c3IterAddr, 4), .pure), (0x0102#32, none, .pure)],
    if isLast then []
    else
      [(0x0106#32, none, .pure), (0x0108#32, none, .pure), (0x010a#32, none, .pure),
       (0x010e#32, none, .pure), (0x0110#32, none, .pure), (0x0112#32, none, .pure)] ++
      c3Mul2Trace c3Z c3Z (c3Htbl i) 0x0116#32 bs.invZIn h2v,
    [(0x0116#32, none, .pure), (0x011a#32, none, .pure)],
    evWaitTrace 0x03e4 c3ShAddr (128#32 <<< sh),
    [(0x011c#32, none, .pure)],
    c3AdvSetATrace 0x03fc c3Sp sh,
    [(0x011e#32, some (false, c3IterAddr, 4), .pure), (0x0120#32, none, .pure),
     (0x0122#32, some (true, c3IterAddr, 4), .pure), (0x0124#32, none, .pure),
     (0x0126#32, none, .pure)] ].flatten

noncomputable def c3Win64LoopTrace : Nat → List CoreStepSpec
  | 0 => []
  | rem + 1 =>
    let j := 7 - rem
    [(0x013a#32, some (false, c3RodataR + BitVec.ofNat 32 (4 * j), 4), .pure),
     (0x013c#32, none, .pure),
     (0x013e#32, some (true, c3Z + BitVec.ofNat 32 (4 * j), 4), .pure),
     (0x0140#32, some (true, c3Zsq + BitVec.ofNat 32 (4 * j), 4), .pure),
     (0x0142#32, none, .pure), (0x0144#32, none, .pure),
     (0x0146#32, none, .pure), (0x0148#32, none, .pure),
     (0x014a#32, none, .pure)] ++
    c3Win64LoopTrace rem

noncomputable def c3WinTrace (b : Fin 3) (acc : Ecdh4Acc) (d4 : Ecdh4Dbl4)
    (m : Ecdh4Madd) (isLast : Bool) : List CoreStepSpec :=
  [ [(0x0156#32, none, .pure), (0x0158#32, none, .pure)],
    c3DblNTrace b acc d4.a0 [d4.s0, d4.s1, d4.s2, d4.s3],
    [(0x015a#32, none, .pure)],
    c3MaddTrace (next2Bank3 b) m,
    [(0x015c#32, some (false, c3IterAddr, 4), .pure), (0x015e#32, none, .pure)],
    if isLast then []
    else [(0x0160#32, none, .pure),
          (0x0162#32, some (true, c3IterAddr, 4), .pure),
          (0x0164#32, none, .pure)] ].flatten

noncomputable def c3WinLoopTrace (k : Nat) (tblX tblY : Nat → Nat) :
    Nat → Fin 3 → List CoreStepSpec
  | 0, _ => []
  | rem + 1, b =>
    let d := 63 - rem
    let prev := ecdh4MainAcc k tblX tblY d
    let d4 := mkDbl4 k (63 - d) tblX tblY prev
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    c3WinTrace b prev d4 m (rem == 0) ++ c3WinLoopTrace k tblX tblY rem (nextBank3 b)

noncomputable def core3FullTraceOf (k py : Nat) (M : Ecdh4Model) : List CoreStepSpec :=
  let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
  let rzW : BitVec 32 := if M.rZero then 0xffffffff#32 else 0#32
  let eqW : BitVec 32 := if M.eqFlag then 0xffffffff#32 else 0#32
  [ [(0x0000#32, none, .pure), (0x0004#32, none, .pure),
     (0x0006#32, some (true, c3ShAddr, 4), .pure),
     (0x0008#32, none, .pure), (0x000a#32, none, .pure),
     (0x000c#32, none, .evWait 1#32), (0x000e#32, none, .pure),
     (0x0010#32, none, .pure), (0x0012#32, none, .pure)],
    pop8Trace 0x03d0 2 c3T1 (w8OfNat py),
    [(0x0014#32, none, .pure), (0x0016#32, none, .pure),
     (0x0018#32, none, .pure), (0x001c#32, none, .pure), (0x0020#32, none, .pure)],
    c3Mul2Trace c3Z c3T1 c3RodataR2 0x0024#32 py ecdh4R2,
    [(0x0024#32, none, .pure), (0x0026#32, none, .pure),
     (0x0028#32, none, .pure), (0x002a#32, none, .pure)],
    feAddC3Trace c3Z c3Z c3Z 0x002c#32,
    [(0x002c#32, none, .pure), (0x002e#32, none, .pure)],
    push8Trace 0x03a8 3 c3Z (w8OfNat M.st1.y2M),
    [(0x0030#32, none, .pure), (0x0032#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (4#24 <<< 0),
    [(0x0034#32, none, .pure)], syncAllC3Trace c3Sp 0,
    [(0x0036#32, none, .pure), (0x0038#32, none, .pure), (0x003a#32, none, .pure)],
    feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3T1 c3Z 0x003e#32,
    [(0x003e#32, none, .pure), (0x0040#32, none, .pure), (0x0042#32, none, .pure)],
    feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3T2 c3T1 0x0046#32,
    [(0x0046#32, none, .pure), (0x0048#32, none, .pure)],
    push8Trace 0x0394 2 c3T1 (w8OfNat M.st2.dVal),
    [(0x004a#32, none, .pure), (0x004c#32, none, .pure)],
    push8Trace 0x03a8 3 c3T2 (w8OfNat M.st2.y1p),
    [(0x004e#32, none, .pure), (0x0050#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (4#24 <<< 7),
    [(0x0052#32, none, .pure)], syncAllC3Trace c3Sp 7,
    [(0x0054#32, some (true, c3IterAddr, 4), .pure)],
    c3ZadduIterTrace 2 0 (zadduStepAt M.st1 M.st2 0),
    c3ZadduIterTrace 0 1 (zadduStepAt M.st1 M.st2 1),
    c3ZadduIterTrace 1 2 (zadduStepAt M.st1 M.st2 2),
    c3ZadduIterTrace 2 3 (zadduStepAt M.st1 M.st2 3),
    c3ZadduIterTrace 0 4 (zadduStepAt M.st1 M.st2 4),
    c3ZadduIterTrace 1 5 (zadduStepAt M.st1 M.st2 5),
    [(0x00cc#32, none, .pure)], c3RunSgTrace 2 M.sg1,
    [(0x00ce#32, none, .pure), (0x00d0#32, some (true, c3IterAddr, 4), .pure)],
    c3BwdIterTrace 0 5 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0) (M.fwd6.h2s 5) false,
    c3BwdIterTrace 1 4 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1) (M.fwd6.h2s 4) false,
    c3BwdIterTrace 2 3 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2) (M.fwd6.h2s 3) false,
    c3BwdIterTrace 0 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3) (M.fwd6.h2s 2) false,
    c3BwdIterTrace 1 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4) (M.fwd6.h2s 1) false,
    c3BwdIterTrace 2 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5) (M.fwd6.h2s 0) false,
    c3BwdIterTrace 0 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6) 0 true,
    [(0x012a#32, none, .fifoPop 2 topM),
     (0x012c#32, none, .pure), (0x0130#32, none, .pure),
     (0x0134#32, none, .pure), (0x0136#32, none, .pure), (0x0138#32, none, .pure)],
    c3Win64LoopTrace 8,
    [(0x014e#32, none, .pure)], syncAllC3Trace c3Sp 7,
    [(0x0150#32, none, .pure), (0x0154#32, some (true, c3IterAddr, 4), .pure)],
    c3WinLoopTrace k M.bwd7.tblX M.bwd7.tblY 64 2,
    [(0x0166#32, none, .fifoPop 2 rzW),
     (0x0168#32, some (true, c3TmpAddr, 4), .pure),
     (0x016a#32, none, .pure), (0x016c#32, none, .pure), (0x016e#32, none, .pure)],
    feFreezeTrace 0x0688#32 0x044c#32 c3Z3 c3Z3 0x0170#32,
    [(0x0170#32, none, .pure), (0x0172#32, none, .pure)],
    isZeroMaskTrace 0x0d4c#32 c3Z3 0x0176#32,
    [(0x0176#32, some (false, c3TmpAddr, 4), .pure),
     (0x0178#32, none, .pure),
     (0x017a#32, some (false, c3ZeroPAddr, 4), .pure),
     (0x017c#32, none, .pure), (0x0180#32, none, .pure),
     (0x0182#32, some (false, c3ZeroQAddr, 4), .pure),
     (0x0184#32, none, .pure), (0x0188#32, none, .pure),
     (0x018a#32, some (true, c3TmpAddr, 4), .pure),
     (0x018c#32, none, .fifoPush 1 eqW),
     (0x018e#32, none, .pure), (0x0190#32, none, .pure), (0x0192#32, none, .pure)],
    copy8Trace 0x0440 0x0d24 c3Z c3ZFin,
    [(0x0194#32, none, .pure), (0x0196#32, none, .pure), (0x0198#32, none, .pure)],
    copy8Trace 0x0440 0x0d24 c3ZOrig c3Z,
    [(0x019a#32, none, .pure), (0x019c#32, none, .pure), (0x019e#32, none, .pure)],
    copy8Trace 0x0440 0x0d24 c3ZsqOrig c3Zsq,
    [(0x01a0#32, none, .pure)], syncAllC3Trace c3Sp 0,
    [(0x01a2#32, none, .pure), (0x01a4#32, none, .pure)],
    c3DblNTrace 1 M.win0Dbl4.accOut M.dbl1A0 [M.dbl1Step],
    [(0x01a6#32, some (false, c3TmpAddr, 4), .pure),
     (0x01a8#32, none, .pure), (0x01ac#32, none, .pure),
     (0x01ae#32, none, .pure), (0x01b0#32, none, .pure)],
    cmov8Trace 0x0446 0x0d34 c3Z c3ZFin,
    [(0x01b2#32, none, .pure)], c3RunSgTrace 0 M.sg2,
    [(0x01b4#32, none, .pure), (0x01b6#32, none, .pure), (0x01b8#32, none, .pure)],
    feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3Zsq c3Z 0x01ba#32,
    [(0x01ba#32, none, .pure), (0x01bc#32, none, .pure)],
    push8Trace 0x0380 1 c3Zsq (w8OfNat M.d2),
    [(0x01be#32, none, .pure), (0x01c0#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (4#24 <<< 7) ].flatten

noncomputable def core3FullTrace (inp : P256Ecdh4Input) : List CoreStepSpec :=
  core3FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.2)
    (mkEcdh4Model (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2))

/-! ## 3. Secret-Independent Public Observation Trace (`core3_pubObs`) -/

private theorem map_flatten_congr {α β : Type} {f : α → β} {a₁ a₂ : List α} {b₁ b₂ : List (List α)}
    (ha : a₁.map f = a₂.map f) (hb : b₁.flatten.map f = b₂.flatten.map f) :
    (a₁ :: b₁).flatten.map f = (a₂ :: b₂).flatten.map f := by
  simp only [List.flatten_cons, List.map_append, ha, hb]

private theorem map_append_congr {α β : Type} {f : α → β} {a₁ a₂ b₁ b₂ : List α}
    (ha : a₁.map f = a₂.map f) (hb : b₁.map f = b₂.map f) :
    (a₁ ++ b₁).map f = (a₂ ++ b₂).map f := by
  simp only [List.map_append, ha, hb]

private theorem map_cons_congr {α β : Type} {f : α → β} {x₁ x₂ : α} {xs₁ xs₂ : List α}
    (hx : f x₁ = f x₂) (hxs : xs₁.map f = xs₂.map f) :
    (x₁ :: xs₁).map f = (x₂ :: xs₂).map f := by
  simp only [List.map_cons, hx, hxs]

private theorem pubObs_c3_mul2 (outPtr aPtr bPtr retPc : BitVec 32) (a b : Nat) :
    (c3Mul2Trace outPtr aPtr bPtr retPc a b).map CoreStepSpec.pubObs =
    (c3Mul2Trace outPtr aPtr bPtr retPc 0 0).map CoreStepSpec.pubObs := by
  unfold c3Mul2Trace
  exact pubObs_feMul2_indep 0x0b80 0x06e0#32 0x044c#32 3 2 c3Sp outPtr aPtr bPtr retPc
    (fe8OfNat a) (fe8OfNat b) (fe8OfNat 0) (fe8OfNat 0) (mul2HWords a b) (mul2HWords 0 0)

private theorem pubObs_c3_mul2_eq (outPtr aPtr bPtr retPc : BitVec 32) (a₁ b₁ a₂ b₂ : Nat) :
    (c3Mul2Trace outPtr aPtr bPtr retPc a₁ b₁).map CoreStepSpec.pubObs =
    (c3Mul2Trace outPtr aPtr bPtr retPc a₂ b₂).map CoreStepSpec.pubObs :=
  (pubObs_c3_mul2 outPtr aPtr bPtr retPc a₁ b₁).trans
    (pubObs_c3_mul2 outPtr aPtr bPtr retPc a₂ b₂).symm

private theorem pubObs_c3_push8 (pc : Nat) (f : FifoId) (ptr : BitVec 32) (x y : Nat) :
    (push8Trace pc f ptr (w8OfNat x)).map CoreStepSpec.pubObs =
    (push8Trace pc f ptr (w8OfNat y)).map CoreStepSpec.pubObs :=
  pubObs_push8_indep pc f ptr _ _ (w8_len x) (w8_len y)

private theorem pubObs_c3_pop8 (pc : Nat) (f : FifoId) (ptr : BitVec 32) (x y : Nat) :
    (pop8Trace pc f ptr (w8OfNat x)).map CoreStepSpec.pubObs =
    (pop8Trace pc f ptr (w8OfNat y)).map CoreStepSpec.pubObs :=
  pubObs_pop8_indep pc f ptr _ _ (w8_len x) (w8_len y)

private theorem pubObs_elem_eq {pc : BitVec 32} {m : Option (Bool × BitVec 32 × Nat)}
    {o₁ o₂ : BioIoOp} (h : o₁.commKind = o₂.commKind) :
    CoreStepSpec.pubObs (pc, m, o₁) = CoreStepSpec.pubObs (pc, m, o₂) := by
  simp only [CoreStepSpec.pubObs, h]

local syntax "c3_pub_step" : tactic
local macro_rules
  | `(tactic| c3_pub_step) =>
    `(tactic| with_reducible first
      | rfl
      | exact pubObs_c3_push8 ..
      | exact pubObs_c3_pop8 ..
      | exact pubObs_c3_mul2_eq ..
      | (apply map_flatten_congr; c3_pub_step; c3_pub_step)
      | (apply map_append_congr; c3_pub_step; c3_pub_step)
      | (apply map_cons_congr; (first | rfl | exact pubObs_elem_eq rfl); c3_pub_step))

private theorem pubObs_c3RunSg (b : Fin 3) (sg₁ sg₂ : Ecdh4SgRun) :
    (c3RunSgTrace b sg₁).map CoreStepSpec.pubObs =
      (c3RunSgTrace b sg₂).map CoreStepSpec.pubObs := by
  unfold c3RunSgTrace
  c3_pub_step

private theorem pubObs_c3DblIter (b : Fin 3) (s₁ s₂ : Ecdh4DblStep) (isLast : Bool) :
    (c3DblIterTrace b s₁ isLast).map CoreStepSpec.pubObs =
    (c3DblIterTrace b s₂ isLast).map CoreStepSpec.pubObs := by
  unfold c3DblIterTrace
  cases isLast <;> (simp only [Bool.false_eq_true, ↓reduceIte]; c3_pub_step)

private theorem pubObs_c3DblLoop : ∀ (b : Fin 3) (xs ys : List Ecdh4DblStep),
    xs.length = ys.length →
    (c3DblLoopTrace b xs).map CoreStepSpec.pubObs = (c3DblLoopTrace b ys).map CoreStepSpec.pubObs
  | _, [], [], _ => rfl
  | b, [x], [y], _ => pubObs_c3DblIter b x y true
  | b, x :: x2 :: xr, y :: y2 :: yr, hlen => by
    simp only [c3DblLoopTrace, List.map_append]
    rw [pubObs_c3DblIter b x y false,
      pubObs_c3DblLoop (nextBank3 b) (x2 :: xr) (y2 :: yr) (Nat.succ.inj hlen)]
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen
  | _, [_], _ :: _ :: _, hlen => by simp at hlen
  | _, _ :: _ :: _, [_], hlen => by simp at hlen

private theorem pubObs_c3DblN (b : Fin 3) (acc₁ acc₂ : Ecdh4Acc) (a₁ a₂ : Nat)
    (xs ys : List Ecdh4DblStep) (hlen : xs.length = ys.length) :
    (c3DblNTrace b acc₁ a₁ xs).map CoreStepSpec.pubObs =
    (c3DblNTrace b acc₂ a₂ ys).map CoreStepSpec.pubObs := by
  unfold c3DblNTrace
  repeat
    with_reducible apply map_flatten_congr
    first | c3_pub_step | exact pubObs_c3DblLoop (nextBank3 b) xs ys hlen
  with_reducible rfl

private theorem pubObs_c3Madd (b : Fin 3) (m₁ m₂ : Ecdh4Madd) :
    (c3MaddTrace b m₁).map CoreStepSpec.pubObs = (c3MaddTrace b m₂).map CoreStepSpec.pubObs := by
  unfold c3MaddTrace
  c3_pub_step

private theorem pubObs_c3ZadduIter (b : Fin 3) (i : Nat) (z₁ z₂ : Ecdh4ZadduStep) :
    (c3ZadduIterTrace b i z₁).map CoreStepSpec.pubObs =
    (c3ZadduIterTrace b i z₂).map CoreStepSpec.pubObs := by
  unfold c3ZadduIterTrace
  c3_pub_step

private theorem pubObs_c3BwdIter (b : Fin 3) (i : Nat) (bs₁ bs₂ : Ecdh4BwdStep) (h₁ h₂ : Nat)
    (isLast : Bool) :
    (c3BwdIterTrace b i bs₁ h₁ isLast).map CoreStepSpec.pubObs =
    (c3BwdIterTrace b i bs₂ h₂ isLast).map CoreStepSpec.pubObs := by
  unfold c3BwdIterTrace
  cases isLast <;> (simp only [Bool.false_eq_true, ↓reduceIte]; c3_pub_step)

private theorem pubObs_c3Win (b : Fin 3) (a₁ a₂ : Ecdh4Acc) (d₁ d₂ : Ecdh4Dbl4)
    (m₁ m₂ : Ecdh4Madd) (isLast : Bool) :
    (c3WinTrace b a₁ d₁ m₁ isLast).map CoreStepSpec.pubObs =
    (c3WinTrace b a₂ d₂ m₂ isLast).map CoreStepSpec.pubObs := by
  unfold c3WinTrace
  cases isLast <;>
    (simp only [Bool.false_eq_true, ↓reduceIte]
     repeat
       with_reducible apply map_flatten_congr
       first
         | with_reducible rfl
         | exact pubObs_c3DblN b a₁ a₂ d₁.a0 d₂.a0 [d₁.s0, d₁.s1, d₁.s2, d₁.s3]
             [d₂.s0, d₂.s1, d₂.s2, d₂.s3] rfl
         | exact pubObs_c3Madd (next2Bank3 b) m₁ m₂
     with_reducible rfl)

private theorem pubObs_c3WinLoop (k₁ k₂ : Nat) (tx₁ ty₁ tx₂ ty₂ : Nat → Nat) :
    ∀ (rem : Nat) (b : Fin 3),
      (c3WinLoopTrace k₁ tx₁ ty₁ rem b).map CoreStepSpec.pubObs =
      (c3WinLoopTrace k₂ tx₂ ty₂ rem b).map CoreStepSpec.pubObs
  | 0, _ => rfl
  | rem + 1, b => by
    dsimp only [c3WinLoopTrace]
    simp only [List.map_append]
    rw [pubObs_c3Win b _ _ _ _ _ _ (rem == 0),
      pubObs_c3WinLoop k₁ k₂ tx₁ ty₁ tx₂ ty₂ rem (nextBank3 b)]

private theorem core3_pubObs_of (k₁ py₁ k₂ py₂ : Nat) (M₁ M₂ : Ecdh4Model) :
    (core3FullTraceOf k₁ py₁ M₁).map CoreStepSpec.pubObs =
    (core3FullTraceOf k₂ py₂ M₂).map CoreStepSpec.pubObs := by
  unfold core3FullTraceOf
  dsimp only
  repeat
    with_reducible apply map_flatten_congr
    first
      | c3_pub_step
      | exact pubObs_c3ZadduIter ..
      | exact pubObs_c3BwdIter ..
      | exact pubObs_c3WinLoop ..
      | exact pubObs_c3RunSg ..
      | exact pubObs_c3DblN 1 M₁.win0Dbl4.accOut M₂.win0Dbl4.accOut M₁.dbl1A0 M₂.dbl1A0
          [M₁.dbl1Step] [M₂.dbl1Step] rfl
  with_reducible rfl

/-- Universal secret-independence of Core 3's full `(pc, memAccess, commKind)` trace! -/
theorem core3_pubObs (inp₁ inp₂ : P256Ecdh4Input) :
    (core3FullTrace inp₁).map CoreStepSpec.pubObs =
    (core3FullTrace inp₂).map CoreStepSpec.pubObs :=
  core3_pubObs_of _ _ _ _ _ _

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
