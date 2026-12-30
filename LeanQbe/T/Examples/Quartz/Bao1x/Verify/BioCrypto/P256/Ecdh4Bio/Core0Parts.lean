/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.DriverKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StripOpsKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core0Blocks

/-!
# Core 0 Geometry, Full Trace & `core0_pubObs` (`Ecdh4Bio.Core0Parts`)

Core 0 (`p256_ecdh_4core_c0`) shared infrastructure:
1. Stack geometry (`c0Sp = 0x0de0#32`, `c0TblX 0..7`, `c0K..c0SavedX`, `.rodata` `0x0d30`/`0x0d50`).
2. Exact instruction-level trace `core0FullTrace inp` (NO SafeGCD on Core 0).
3. Secret-independence `core0_pubObs` and trailing `.halt` lemma `core0FullTrace_last_halt`.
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

/-! ## 1. Core 0 Stack Geometry & Framing Helpers -/

def c0Sp : BitVec 32 := 0x0de0#32
def c0ShAddr : BitVec 32 := 0x0de0#32
def c0TstartAddr : BitVec 32 := 0x0de4#32
def c0IterAddr : BitVec 32 := 0x0de8#32
def c0ZeroQAddr : BitVec 32 := 0x0dec#32
def c0ZeroPAddr : BitVec 32 := 0x0df0#32
def c0RaAddr : BitVec 32 := 0x0df4#32
def c0CntAddr : BitVec 32 := 0x0df8#32
def c0TblX (i : Nat) : BitVec 32 := 0x0e00#32 + BitVec.ofNat 32 (32 * i)
def c0K : BitVec 32 := 0x0f00#32
def c0CurX : BitVec 32 := 0x0f20#32
def c0A : BitVec 32 := 0x0f40#32
def c0T0 : BitVec 32 := 0x0f60#32
def c0T1 : BitVec 32 := 0x0f80#32
def c0T2 : BitVec 32 := 0x0fa0#32
def c0Qx : BitVec 32 := 0x0fc0#32
def c0SavedX : BitVec 32 := 0x0fe0#32
def c0RodataR : BitVec 32 := 0x0d30#32
def c0RodataR2 : BitVec 32 := 0x0d50#32

theorem c0_rodata_le_860 :
    (imemWordsOfImage (imgOfCore 0)).length ≤ 860 := by decide +kernel

theorem c0_imem_preserve {im₀ im₁ : Imem} {lo hi : Nat}
    (him : ImemMatchesImage im₀ (imgOfCore 0))
    (hag : imemAgreeOutside im₀ im₁ lo hi) (hlo : 868 ≤ lo) :
    ImemMatchesImage im₁ (imgOfCore 0) := fun w hw => by
  have hlt : w < 860 := Nat.lt_of_lt_of_le hw c0_rodata_le_860
  rw [hag w (by omega) (.inl (by omega))]
  exact him w hw

theorem c0_imem_preserve_two {im₀ im₁ : Imem} {lo1 hi1 lo2 hi2 : Nat}
    (him : ImemMatchesImage im₀ (imgOfCore 0))
    (hag : ∀ w : Nat, w < 1024 → (w < lo1 ∨ hi1 ≤ w) → (w < lo2 ∨ hi2 ≤ w) →
      im₁.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))
    (hlo1 : 868 ≤ lo1) (hlo2 : 868 ≤ lo2) :
    ImemMatchesImage im₁ (imgOfCore 0) := fun w hw => by
  have hlt : w < 860 := Nat.lt_of_lt_of_le hw c0_rodata_le_860
  rw [hag w (by omega) (.inl (by omega)) (.inl (by omega))]
  exact him w hw

theorem c0_stack_sp80 : isCoreStackAddr 0 (c0Sp - 80#32) := by
  unfold isCoreStackAddr coreStackBase c0Sp; decide
theorem c0_stack_sh : isCoreStackAddr 0 c0ShAddr := by
  unfold isCoreStackAddr coreStackBase c0ShAddr; decide
theorem c0_stack_k : isCoreStackAddr 0 c0K ∧ c0K.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c0K; decide
theorem c0_stack_curX : isCoreStackAddr 0 c0CurX ∧ c0CurX.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c0CurX; decide
theorem c0_stack_a : isCoreStackAddr 0 c0A ∧ c0A.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c0A; decide
theorem c0_stack_t0 : isCoreStackAddr 0 c0T0 ∧ c0T0.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c0T0; decide
theorem c0_stack_t1 : isCoreStackAddr 0 c0T1 ∧ c0T1.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c0T1; decide
theorem c0_stack_t2 : isCoreStackAddr 0 c0T2 ∧ c0T2.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c0T2; decide
theorem c0_stack_qx : isCoreStackAddr 0 c0Qx ∧ c0Qx.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c0Qx; decide
theorem c0_stack_savedX : isCoreStackAddr 0 c0SavedX ∧ c0SavedX.toNat + 32 ≤ 0x1000 := by
  unfold isCoreStackAddr coreStackBase c0SavedX; decide

theorem c0_local_of_stack {p : BitVec 32} (h : isCoreStackAddr 0 p) : isLocalWordAddr p :=
  ⟨h.2.1, h.2.2⟩

theorem c0_tblX_toNat {i : Nat} (hi : i < 8) : (c0TblX i).toNat = 0x0e00 + 32 * i := by
  unfold c0TblX
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp [Nat.mod_eq_of_lt (by omega : 32 * i < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0x0e00 + 32 * i < 2 ^ 32)]

theorem c0_stack_tblX {i : Nat} (hi : i < 8) :
    isCoreStackAddr 0 (c0TblX i) ∧ (c0TblX i).toNat + 32 ≤ 0x1000 := by
  have htn := c0_tblX_toNat hi
  have hbase : coreStackBase 0 = 0x0d90 := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> omega

/-! ## 2. Core 0 Exact Full-Program Trace Definitions -/

noncomputable def c0Mul2Trace (outPtr aPtr bPtr retPc : BitVec 32) (a b : Nat) :
    List CoreStepSpec :=
  feMul2Trace 0x0b58 0x06b8#32 0x048c#32 0 1 c0Sp outPtr aPtr bPtr retPc
    (fe8OfNat a) (fe8OfNat b) (mul2HWords a b)

noncomputable def c0TblScanLoopTrace : Nat → List CoreStepSpec
  | 0 => []
  | rem + 1 =>
    let j := 7 - rem
    ([(0x029e#32, none, .pure), (0x02a2#32, none, .pure), (0x02a6#32, none, .pure),
      (0x02aa#32, none, .pure), (0x02ac#32, none, .pure), (0x02ae#32, none, .pure)] ++
     cmov8Trace 0x0486 0x0d0c c0Qx (c0TblX j) ++
     [(0x02b0#32, none, .pure), (0x02b4#32, none, .pure),
      (0x02b6#32, none, .pure), (0x02b8#32, none, .pure)]) ++
    c0TblScanLoopTrace rem

noncomputable def c0BoothExtractTrace (win : Nat) : List CoreStepSpec :=
  [(0x021a#32, some (false, c0IterAddr, 4), .pure),
   (0x021c#32, none, .pure), (0x021e#32, none, .pure), (0x0220#32, none, .pure)] ++
  if win = 0 then
    [(0x0224#32, some (false, c0K, 4), .pure), (0x0228#32, none, .pure),
     (0x022a#32, none, .pure)]
  else
    let pos := 4 * win - 1
    let wIdx := pos / 32
    let bOff := pos % 32
    let addr := c0K + BitVec.ofNat 32 (4 * wIdx)
    [(0x022c#32, none, .pure), (0x0230#32, none, .pure), (0x0234#32, none, .pure),
     (0x0236#32, none, .pure), (0x0238#32, none, .pure),
     (0x023a#32, some (false, addr, 4), .pure),
     (0x023c#32, none, .pure), (0x0240#32, none, .pure), (0x0242#32, none, .pure)] ++
    if bOff > 27 then
      [(0x0246#32, some (false, addr + 4#32, 4), .pure),
       (0x024a#32, none, .pure), (0x024e#32, none, .pure),
       (0x0252#32, none, .pure), (0x0256#32, none, .pure)]
    else []

noncomputable def c0DblIterTrace (b : Fin 3) (s : Ecdh4DblStep) : List CoreStepSpec :=
  let sh := bankSh b
  [ [(0x02c4#32, none, .pure), (0x02c6#32, none, .pure)],
    pop8Trace 0x041c 1 c0A (w8OfNat s.aIn),
    [(0x02c8#32, none, .pure), (0x02ca#32, none, .pure), (0x02cc#32, none, .pure)],
    feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T0 c0A 0x02ce#32,
    [(0x02ce#32, none, .pure), (0x02d0#32, none, .pure)],
    pop8Trace 0x041c 1 c0T1 (w8OfNat s.dVal),
    [(0x02d2#32, none, .pure), (0x02d4#32, none, .pure), (0x02d6#32, none, .pure),
     (0x02d8#32, none, .pure)],
    c0Mul2Trace c0T1 c0T1 c0CurX 0x02dc#32 s.dVal s.xIn,
    [(0x02dc#32, none, .pure), (0x02de#32, none, .pure), (0x02e0#32, none, .pure)],
    feDblTrace 0x0604 c0T2 c0T1,
    [(0x02e2#32, none, .pure), (0x02e4#32, none, .pure), (0x02e6#32, none, .pure),
     (0x02e8#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0CurX c0T0 c0T2 0x02ea#32,
    [(0x02ea#32, none, .pure), (0x02ec#32, none, .pure)],
    evWaitTrace 0x0458 c0ShAddr (16#32 <<< sh),
    [(0x02ee#32, none, .pure), (0x02f0#32, none, .pure)],
    push8Trace 0x03f4 2 c0CurX (w8OfNat s.xNew),
    [(0x02f2#32, none, .pure), (0x02f4#32, none, .pure), (0x02f6#32, none, .pure),
     (0x02f8#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T1 c0CurX 0x02fa#32,
    [(0x02fa#32, none, .pure), (0x02fc#32, none, .pure), (0x02fe#32, none, .pure),
     (0x0300#32, none, .pure)],
    c0Mul2Trace c0T0 c0A c0T2 0x0304#32 s.aIn s.dX,
    [(0x0304#32, none, .pure), (0x0306#32, none, .pure)],
    push8Trace 0x03e0 0 c0T0 (w8OfNat s.pVal),
    [(0x0308#32, none, .pure)],
    evAdvWaitATrace 0x0464 c0ShAddr sh,
    [(0x030a#32, some (false, c0CntAddr, 4), .pure), (0x030c#32, none, .pure),
     (0x030e#32, some (true, c0CntAddr, 4), .pure), (0x0310#32, none, .pure)] ].flatten

noncomputable def c0DblLoopTrace : Fin 3 → List Ecdh4DblStep → List CoreStepSpec
  | _, [] => []
  | b, s :: rest => c0DblIterTrace b s ++ c0DblLoopTrace (nextBank3 b) rest

noncomputable def c0DblNTrace (b : Fin 3) (scan : Bool) (win : Nat) (xIn mag sgn : Nat)
    (zeroQ : Bool) (steps : List Ecdh4DblStep) : List CoreStepSpec :=
  let zqW : BitVec 32 := if zeroQ then 0xffffffff#32 else 0#32
  [ [(0x0214#32, some (true, c0RaAddr, 4), .pure),
     (0x0216#32, some (true, c0CntAddr, 4), .pure),
     (0x0218#32, none, .pure)],
    if scan then
      [ c0BoothExtractTrace win,
        [(0x025a#32, none, .pure), (0x025c#32, none, .pure), (0x0260#32, none, .pure),
         (0x0264#32, none, .pure), (0x0266#32, none, .pure), (0x026a#32, none, .pure),
         (0x026e#32, none, .pure), (0x0272#32, none, .pure), (0x0276#32, none, .pure),
         (0x0278#32, none, .pure), (0x027a#32, none, .pure), (0x027e#32, none, .pure),
         (0x0282#32, some (true, c0ZeroQAddr, 4), .pure),
         (0x0284#32, none, .fifoPush 0 (BitVec.ofNat 32 mag)),
         (0x0286#32, none, .fifoPush 0 (BitVec.ofNat 32 sgn)),
         (0x0288#32, none, .fifoPush 0 zqW),
         (0x028a#32, some (true, c0ZeroPAddr, 4), .pure),
         (0x028c#32, none, .pure), (0x028e#32, none, .pure)],
        push8Trace 0x03f4 2 c0CurX (w8OfNat xIn),
        [(0x0290#32, none, .pure), (0x0292#32, none, .pure), (0x0294#32, none, .pure)],
        zeroWTrace 0x0d24#32 c0Qx 0x0298#32 8,
        [(0x0298#32, none, .pure), (0x029a#32, none, .pure),
         (0x029c#32, some (false, c0ZeroPAddr, 4), .pure)],
        c0TblScanLoopTrace 8,
        [(0x02bc#32, none, .pure)] ].flatten
    else
      [(0x02be#32, none, .pure), (0x02c0#32, none, .pure)] ++
      push8Trace 0x03f4 2 c0CurX (w8OfNat xIn),
    [(0x02c2#32, none, .pure)],
    evAdvWaitATrace 0x0464 c0ShAddr (bankSh b),
    c0DblLoopTrace (nextBank3 b) steps,
    [(0x0312#32, some (false, c0RaAddr, 4), .pure), (0x0314#32, none, .pure)] ].flatten

noncomputable def c0MaddTrace (b : Fin 3) (m : Ecdh4Madd) : List CoreStepSpec :=
  let b1 := nextBank3 b
  let zqW : BitVec 32 := if m.zeroQ then 0xffffffff#32 else 0#32
  let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
  [ [(0x0318#32, some (true, c0RaAddr, 4), .pure),
     (0x031a#32, none, .pure), (0x031c#32, none, .pure), (0x031e#32, none, .pure)],
    copy8Trace 0x0480 0x0cfc c0CurX c0SavedX,
    [(0x0320#32, some (false, c0ZeroQAddr, 4), .pure),
     (0x0322#32, none, .fifoPush 2 zqW),
     (0x0324#32, none, .fifoPop 1 zpW),
     (0x0326#32, some (true, c0ZeroPAddr, 4), .pure),
     (0x0328#32, none, .fifoPush 0 zpW),
     (0x032a#32, none, .pure), (0x032c#32, none, .pure)],
    pop8Trace 0x041c 1 c0T0 (w8OfNat m.accIn.zsq),
    [(0x032e#32, none, .pure), (0x0330#32, none, .pure), (0x0332#32, none, .pure),
     (0x0334#32, none, .pure)],
    c0Mul2Trace c0T1 c0Qx c0T0 0x0338#32 m.qx m.accIn.zsq,
    [(0x0338#32, none, .pure), (0x033a#32, none, .pure), (0x033c#32, none, .pure),
     (0x033e#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0T1 c0T1 c0CurX 0x0340#32,
    [(0x0340#32, none, .pure), (0x0342#32, none, .pure), (0x0344#32, none, .pure)],
    feDblTrace 0x0604 c0T2 c0T1,
    [(0x0346#32, none, .pure), (0x0348#32, none, .pure)],
    evWaitTrace 0x0458 c0ShAddr (4#32 <<< bankSh b),
    [(0x034a#32, none, .pure), (0x034c#32, none, .pure)],
    pop8Trace 0x0444 3 c0T0 (w8OfNat m.z1_3),
    [(0x034e#32, none, .pure), (0x0350#32, none, .pure)],
    push8Trace 0x03f4 2 c0T2 (w8OfNat m.h2),
    [(0x0352#32, none, .pure), (0x0354#32, none, .pure)],
    pop8Trace 0x041c 1 c0A (w8OfNat m.qy),
    [(0x0356#32, none, .pure), (0x0358#32, none, .pure), (0x035a#32, none, .pure),
     (0x035c#32, none, .pure)],
    c0Mul2Trace c0A c0A c0T0 0x035e#32 m.qy m.z1_3,
    [(0x035e#32, none, .pure), (0x0360#32, none, .pure)],
    push8Trace 0x03e0 0 c0A (w8OfNat m.s2p),
    [(0x0362#32, none, .pure), (0x0364#32, none, .pure), (0x0366#32, none, .pure)],
    feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T0 c0T2 0x0368#32,
    [(0x0368#32, none, .pure)],
    evAdvWaitATrace 0x0464 c0ShAddr (bankSh b),
    [(0x036a#32, none, .pure), (0x036c#32, none, .pure)],
    push8Trace 0x03f4 2 c0CurX (w8OfNat m.accIn.x),
    [(0x036e#32, none, .pure), (0x0370#32, none, .pure)],
    push8Trace 0x03f4 2 c0T0 (w8OfNat m.iVal),
    [(0x0372#32, none, .pure), (0x0374#32, none, .pure), (0x0376#32, none, .pure),
     (0x0378#32, none, .pure)],
    c0Mul2Trace c0A c0T1 c0T0 0x037a#32 m.h m.iVal,
    [(0x037a#32, none, .pure), (0x037c#32, none, .pure)],
    evWaitTrace 0x0458 c0ShAddr (4#32 <<< bankSh b1),
    [(0x037e#32, none, .pure), (0x0380#32, none, .pure)],
    pop8Trace 0x0444 3 c0T1 (w8OfNat m.vVal),
    [(0x0382#32, none, .pure), (0x0384#32, none, .pure)],
    pop8Trace 0x041c 1 c0T0 (w8OfNat m.r2),
    [(0x0386#32, none, .pure), (0x0388#32, none, .pure), (0x038a#32, none, .pure)],
    feDblTrace 0x0604 c0T2 c0T1,
    [(0x038c#32, none, .pure), (0x038e#32, none, .pure), (0x0390#32, none, .pure),
     (0x0392#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0CurX c0T0 c0A 0x0394#32,
    [(0x0394#32, none, .pure), (0x0396#32, none, .pure), (0x0398#32, none, .pure),
     (0x039a#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0CurX c0CurX c0T2 0x039c#32,
    [(0x039c#32, none, .pure), (0x039e#32, none, .pure), (0x03a0#32, none, .pure),
     (0x03a2#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T1 c0CurX 0x03a4#32,
    [(0x03a4#32, none, .pure), (0x03a6#32, none, .pure)],
    pop8Trace 0x041c 1 c0T0 (w8OfNat m.rVal),
    [(0x03a8#32, none, .pure), (0x03aa#32, none, .pure)],
    pop8Trace 0x041c 1 c0T1 (w8OfNat m.accIn.y),
    [(0x03ac#32, none, .pure), (0x03ae#32, none, .pure)],
    push8Trace 0x03f4 2 c0A (w8OfNat m.jVal),
    [(0x03b0#32, none, .pure), (0x03b2#32, none, .pure)],
    push8Trace 0x03f4 2 c0T1 (w8OfNat m.accIn.y),
    [(0x03b4#32, none, .pure), (0x03b6#32, none, .pure), (0x03b8#32, none, .pure),
     (0x03ba#32, none, .pure)],
    c0Mul2Trace c0T0 c0T0 c0T2 0x03bc#32 m.rVal m.dV,
    [(0x03bc#32, none, .pure), (0x03be#32, none, .pure)],
    push8Trace 0x03e0 0 c0T0 (w8OfNat m.p1),
    [(0x03c0#32, none, .pure)],
    evAdvWaitATrace 0x0464 c0ShAddr (bankSh b1),
    [(0x03c2#32, some (false, c0ZeroPAddr, 4), .pure),
     (0x03c4#32, some (false, c0ZeroQAddr, 4), .pure),
     (0x03c6#32, none, .pure), (0x03ca#32, none, .pure),
     (0x03ce#32, none, .pure), (0x03d0#32, none, .pure), (0x03d2#32, none, .pure)],
    cmov8Trace 0x0486 0x0d0c c0CurX c0Qx,
    [(0x03d4#32, some (false, c0ZeroQAddr, 4), .pure),
     (0x03d6#32, none, .pure), (0x03d8#32, none, .pure), (0x03da#32, none, .pure)],
    cmov8Trace 0x0486 0x0d0c c0CurX c0SavedX,
    [(0x03dc#32, some (false, c0RaAddr, 4), .pure), (0x03de#32, none, .pure)] ].flatten

noncomputable def c0ZadduIterTrace (b : Fin 3) (idx : Nat) (zs : Ecdh4ZadduStep) :
    List CoreStepSpec :=
  let sh := bankSh b
  [ [(0x00b2#32, none, .pure), (0x00b4#32, none, .pure), (0x00b6#32, none, .pure),
     (0x00b8#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0T0 c0CurX c0A 0x00ba#32,
    [(0x00ba#32, none, .pure), (0x00bc#32, none, .pure), (0x00be#32, none, .pure)],
    feDblTrace 0x0604 c0T0 c0T0,
    [(0x00c0#32, none, .pure), (0x00c2#32, none, .pure)],
    push8Trace 0x03f4 2 c0T0 (w8OfNat zs.h2),
    [(0x00c4#32, none, .pure), (0x00c6#32, none, .pure)],
    push8Trace 0x03f4 2 c0A (w8OfNat zs.aIn),
    [(0x00c8#32, none, .pure), (0x00ca#32, none, .pure), (0x00cc#32, none, .pure)],
    feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T2 c0T0 0x00d0#32,
    [(0x00d0#32, none, .pure), (0x00d2#32, none, .pure)],
    evWaitTrace 0x0458 c0ShAddr (4#32 <<< sh),
    [(0x00d4#32, none, .pure), (0x00d6#32, none, .pure)],
    push8Trace 0x03f4 2 c0T2 (w8OfNat zs.cVal),
    [(0x00d8#32, none, .pure), (0x00da#32, none, .pure), (0x00dc#32, none, .pure),
     (0x00de#32, none, .pure)],
    c0Mul2Trace c0T0 c0CurX c0T2 0x00e2#32 zs.xIn zs.cVal,
    [(0x00e2#32, none, .pure), (0x00e4#32, none, .pure)],
    evWaitTrace 0x0458 c0ShAddr (8#32 <<< sh),
    [(0x00e6#32, none, .pure), (0x00e8#32, none, .pure)],
    pop8Trace 0x0444 3 c0T1 (w8OfNat zs.w2),
    [(0x00ea#32, none, .pure), (0x00ec#32, none, .pure), (0x00ee#32, none, .pure),
     (0x00f0#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T0 c0T1 0x00f2#32,
    [(0x00f2#32, none, .pure), (0x00f4#32, none, .pure)],
    push8Trace 0x03f4 2 c0T2 (w8OfNat zs.dVal),
    [(0x00f6#32, none, .pure), (0x00f8#32, none, .pure)],
    pop8Trace 0x041c 1 c0Qx (w8OfNat zs.rp2),
    [(0x00fa#32, none, .pure), (0x00fc#32, none, .pure), (0x00fe#32, none, .pure),
     (0x0100#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0CurX c0Qx c0T1 0x0102#32,
    [(0x0102#32, none, .pure), (0x0104#32, none, .pure), (0x0106#32, none, .pure),
     (0x0108#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0CurX c0CurX c0T0 0x010a#32,
    [(0x010a#32, none, .pure), (0x010c#32, none, .pure), (0x010e#32, none, .pure),
     (0x0110#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T1 c0CurX 0x0112#32,
    [(0x0112#32, none, .pure), (0x0114#32, none, .pure)],
    pop8Trace 0x041c 1 c0SavedX (w8OfNat zs.rp),
    [(0x0116#32, none, .pure), (0x0118#32, none, .pure), (0x011a#32, none, .pure),
     (0x011c#32, none, .pure)],
    c0Mul2Trace c0T0 c0SavedX c0T2 0x0120#32 zs.rp zs.dW,
    [(0x0120#32, none, .pure), (0x0122#32, none, .pure)],
    push8Trace 0x03e0 0 c0T0 (w8OfNat zs.uVal),
    [(0x0124#32, none, .pure), (0x0126#32, none, .pure), (0x0128#32, none, .pure)],
    copy8Trace 0x0480 0x0cfc c0T1 c0A,
    [(0x012a#32, some (false, c0IterAddr, 4), .pure), (0x012c#32, none, .pure),
     (0x012e#32, none, .pure), (0x0130#32, none, .pure),
     (0x0134#32, none, .pure), (0x0136#32, none, .pure)],
    copy8Trace 0x0480 0x0cfc c0CurX (c0TblX idx),
    [(0x0138#32, none, .pure)],
    evAdvWaitATrace 0x0464 c0ShAddr sh,
    [(0x013a#32, some (false, c0IterAddr, 4), .pure), (0x013c#32, none, .pure),
     (0x013e#32, some (true, c0IterAddr, 4), .pure), (0x0140#32, none, .pure),
     (0x0142#32, none, .pure)] ].flatten

noncomputable def c0BwdIterTrace (b : Fin 3) (idx : Nat) (bs : Ecdh4BwdStep) :
    List CoreStepSpec :=
  let sh := bankSh b
  [ [(0x014c#32, none, .pure), (0x014e#32, none, .pure)],
    evWaitTrace 0x0458 c0ShAddr (4#32 <<< sh),
    [(0x0150#32, none, .pure), (0x0152#32, none, .pure)],
    pop8Trace 0x041c 1 c0T0 (w8OfNat bs.invZ2),
    [(0x0154#32, some (false, c0IterAddr, 4), .pure), (0x0156#32, none, .pure),
     (0x0158#32, none, .pure), (0x015a#32, none, .pure), (0x015e#32, none, .pure),
     (0x0160#32, none, .pure), (0x0162#32, none, .pure)],
    c0Mul2Trace (c0TblX idx) (c0TblX idx) c0T0 0x0166#32 bs.xIn bs.invZ2,
    [(0x0166#32, none, .pure), (0x016a#32, none, .pure)],
    evWaitTrace 0x0458 c0ShAddr (64#32 <<< sh),
    [(0x016c#32, none, .pure), (0x016e#32, none, .pure)],
    pop8Trace 0x041c 1 c0T0 (w8OfNat bs.invZ3),
    [(0x0170#32, none, .pure), (0x0172#32, none, .pure)],
    pop8Trace 0x041c 1 c0T1 (w8OfNat bs.yIn),
    [(0x0174#32, none, .pure), (0x0176#32, none, .pure), (0x0178#32, none, .pure),
     (0x017a#32, none, .pure)],
    c0Mul2Trace c0T1 c0T1 c0T0 0x017e#32 bs.yIn bs.invZ3,
    [(0x017e#32, none, .pure), (0x0180#32, none, .pure)],
    push8Trace 0x03e0 0 c0T1 (w8OfNat bs.yRaw),
    [(0x0182#32, none, .pure)],
    evAdvWaitATrace 0x0464 c0ShAddr sh,
    [(0x0184#32, some (false, c0IterAddr, 4), .pure), (0x0186#32, none, .pure),
     (0x0188#32, some (true, c0IterAddr, 4), .pure), (0x018a#32, none, .pure)] ].flatten

noncomputable def c0Win64LoopTrace : Nat → List CoreStepSpec
  | 0 => []
  | rem + 1 =>
    let j := 7 - rem
    [(0x019e#32, some (false, 0x0e00#32 + BitVec.ofNat 32 (4 * j), 4), .pure),
     (0x01a0#32, none, .pure),
     (0x01a2#32, some (true, 0x0f20#32 + BitVec.ofNat 32 (4 * j), 4), .pure),
     (0x01a4#32, none, .pure), (0x01a6#32, none, .pure),
     (0x01a8#32, none, .pure), (0x01aa#32, none, .pure)] ++
    c0Win64LoopTrace rem

noncomputable def c0WinTrace (b : Fin 3) (win : Nat) (acc : Ecdh4Acc) (d4 : Ecdh4Dbl4)
    (m : Ecdh4Madd) (isLast : Bool) : List CoreStepSpec :=
  [ [(0x01b4#32, none, .pure), (0x01b6#32, none, .pure), (0x01b8#32, none, .pure)],
    c0DblNTrace b true win acc.x d4.mag d4.sgn d4.zeroQ [d4.s0, d4.s1, d4.s2, d4.s3],
    [(0x01ba#32, none, .pure)],
    c0MaddTrace (next2Bank3 b) m,
    [(0x01bc#32, some (false, c0IterAddr, 4), .pure), (0x01be#32, none, .pure)],
    if isLast then []
    else [(0x01c0#32, none, .pure),
          (0x01c2#32, some (true, c0IterAddr, 4), .pure),
          (0x01c4#32, none, .pure)] ].flatten

noncomputable def c0WinLoopTrace (k : Nat) (tblX tblY : Nat → Nat) :
    Nat → Fin 3 → List CoreStepSpec
  | 0, _ => []
  | rem + 1, b =>
    let d := 63 - rem
    let prev := ecdh4MainAcc k tblX tblY d
    let d4 := mkDbl4 k (63 - d) tblX tblY prev
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    c0WinTrace b (63 - d) prev d4 m (rem == 0) ++ c0WinLoopTrace k tblX tblY rem (nextBank3 b)

noncomputable def core0FullTraceOf (k px py : Nat) (M : Ecdh4Model) : List CoreStepSpec :=
  let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
  let eqW : BitVec 32 := if M.eqFlag then 0xffffffff#32 else 0#32
  [ [(0x0000#32, none, .pure), (0x0004#32, none, .pure),
     (0x0008#32, none, .readClk),
     (0x000a#32, some (true, c0TstartAddr, 4), .pure),
     (0x000c#32, some (true, c0ShAddr, 4), .pure),
     (0x000e#32, none, .pure), (0x0010#32, none, .pure)],
    pop8Trace 0x0408 0 c0K (w8OfNat k),
    [(0x0012#32, none, .pure), (0x0014#32, none, .pure)],
    pop8Trace 0x041c 1 c0T0 (w8OfNat px),
    [(0x0016#32, none, .pure), (0x0018#32, none, .pure)],
    pop8Trace 0x0430 2 c0T1 (w8OfNat py),
    [(0x001a#32, none, .pure), (0x001c#32, none, .evSet 1#24),
     (0x001e#32, none, .pure), (0x0020#32, none, .pure)],
    push8Trace 0x03f4 2 c0T1 (w8OfNat py),
    [(0x0022#32, none, .pure), (0x0024#32, none, .pure), (0x0026#32, none, .pure),
     (0x002a#32, none, .pure), (0x002e#32, none, .pure)],
    c0Mul2Trace (c0TblX 0) c0T0 c0RodataR2 0x0032#32 px ecdh4R2,
    [(0x0032#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 0,
    [(0x0034#32, none, .pure), (0x0036#32, none, .pure), (0x0038#32, none, .pure)],
    feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T0 (c0TblX 0) 0x003c#32,
    [(0x003c#32, none, .pure), (0x003e#32, none, .pure), (0x0040#32, none, .pure),
     (0x0044#32, none, .pure), (0x0048#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T0 c0RodataR 0x004a#32,
    [(0x004a#32, none, .pure), (0x004c#32, none, .pure), (0x004e#32, none, .pure)],
    zeroWTrace 0x0d24#32 c0T2 0x0052#32 8,
    [(0x0052#32, none, .pure), (0x0054#32, none, .pure), (0x0056#32, none, .pure),
     (0x0058#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T2 c0T0 0x005a#32,
    [(0x005a#32, none, .pure), (0x005c#32, none, .pure), (0x005e#32, none, .pure)],
    feDblTrace 0x0604 c0T1 c0T0,
    [(0x0060#32, none, .pure), (0x0062#32, none, .pure), (0x0064#32, none, .pure),
     (0x0066#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T1 c0T2 0x0068#32,
    [(0x0068#32, none, .pure), (0x006a#32, none, .pure), (0x006c#32, none, .pure)],
    feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T2 c0T0 0x0070#32,
    [(0x0070#32, none, .pure), (0x0072#32, none, .pure)],
    evWaitTrace 0x0458 c0ShAddr (4#32 <<< 7),
    [(0x0074#32, none, .pure), (0x0076#32, none, .pure)],
    pop8Trace 0x0430 2 c0T1 (w8OfNat M.st2.dVal),
    [(0x0078#32, none, .pure), (0x007a#32, none, .pure), (0x007c#32, none, .pure),
     (0x007e#32, none, .pure)],
    c0Mul2Trace c0A (c0TblX 0) c0T1 0x0082#32 M.st1.pxM M.st2.dVal,
    [(0x0082#32, none, .pure), (0x0084#32, none, .pure), (0x0086#32, none, .pure)],
    feDblTrace 0x0604 c0T1 c0A,
    [(0x0088#32, none, .pure), (0x008a#32, none, .pure), (0x008c#32, none, .pure),
     (0x008e#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0CurX c0T2 c0T1 0x0090#32,
    [(0x0090#32, none, .pure), (0x0092#32, none, .pure), (0x0094#32, none, .pure),
     (0x0096#32, none, .pure)],
    feSubTrace 0x0544#32 0x04e8#32 c0T1 c0A c0CurX 0x0098#32,
    [(0x0098#32, none, .pure), (0x009a#32, none, .pure), (0x009c#32, none, .pure),
     (0x009e#32, none, .pure)],
    c0Mul2Trace c0T1 c0T0 c0T1 0x00a2#32 M.st2.mm M.st2.dX,
    [(0x00a2#32, none, .pure), (0x00a4#32, none, .pure)],
    push8Trace 0x03e0 0 c0T1 (w8OfNat M.st2.pVal),
    [(0x00a6#32, none, .pure), (0x00a8#32, none, .pure), (0x00aa#32, none, .pure)],
    copy8Trace 0x0480 0x0cfc c0CurX (c0TblX 1),
    [(0x00ac#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 7,
    [(0x00ae#32, none, .pure), (0x00b0#32, some (true, c0IterAddr, 4), .pure)],
    c0ZadduIterTrace 2 2 (zadduStepAt M.st1 M.st2 0),
    c0ZadduIterTrace 0 3 (zadduStepAt M.st1 M.st2 1),
    c0ZadduIterTrace 1 4 (zadduStepAt M.st1 M.st2 2),
    c0ZadduIterTrace 2 5 (zadduStepAt M.st1 M.st2 3),
    c0ZadduIterTrace 0 6 (zadduStepAt M.st1 M.st2 4),
    c0ZadduIterTrace 1 7 (zadduStepAt M.st1 M.st2 5),
    [(0x0146#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 14,
    [(0x0148#32, none, .pure), (0x014a#32, some (true, c0IterAddr, 4), .pure)],
    c0BwdIterTrace 0 7 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0),
    c0BwdIterTrace 1 6 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1),
    c0BwdIterTrace 2 5 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2),
    c0BwdIterTrace 0 4 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3),
    c0BwdIterTrace 1 3 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4),
    c0BwdIterTrace 2 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5),
    c0BwdIterTrace 0 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6),
    [(0x018e#32, some (false, c0K + 28#32, 4), .pure),
     (0x0192#32, none, .pure),
     (0x0194#32, none, .fifoPush 0 topM),
     (0x0196#32, none, .fifoPush 2 topM),
     (0x0198#32, none, .pure), (0x019a#32, none, .pure), (0x019c#32, none, .pure)],
    c0Win64LoopTrace 8,
    [(0x01ac#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 7,
    [(0x01ae#32, none, .pure), (0x01b2#32, some (true, c0IterAddr, 4), .pure)],
    c0WinLoopTrace k M.bwd7.tblX M.bwd7.tblY 64 2,
    [(0x01c6#32, none, .fifoPop 1 eqW),
     (0x01c8#32, some (true, c0ZeroPAddr, 4), .pure),
     (0x01ca#32, none, .pure), (0x01cc#32, none, .pure), (0x01ce#32, none, .pure)],
    copy8Trace 0x0480 0x0cfc c0CurX c0Qx,
    [(0x01d0#32, none, .pure), (0x01d2#32, none, .pure), (0x01d4#32, none, .pure)],
    copy8Trace 0x0480 0x0cfc c0SavedX c0CurX,
    [(0x01d6#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 0,
    [(0x01d8#32, none, .pure), (0x01da#32, none, .pure), (0x01dc#32, none, .pure)],
    c0DblNTrace 1 false 0 M.win0Dbl4.accOut.x 0 0 false [M.dbl1Step],
    [(0x01de#32, some (false, c0ZeroPAddr, 4), .pure),
     (0x01e0#32, none, .pure), (0x01e4#32, none, .pure),
     (0x01e6#32, none, .pure), (0x01e8#32, none, .pure)],
    cmov8Trace 0x0486 0x0d0c c0CurX c0Qx,
    [(0x01ea#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 0,
    [(0x01ec#32, none, .pure), (0x01ee#32, none, .pure)],
    evWaitTrace 0x0458 c0ShAddr (4#32 <<< 7),
    [(0x01f0#32, none, .pure), (0x01f2#32, none, .pure)],
    pop8Trace 0x041c 1 c0T0 (w8OfNat M.d2),
    [(0x01f4#32, none, .pure), (0x01f6#32, none, .pure), (0x01f8#32, none, .pure),
     (0x01fa#32, none, .pure)],
    c0Mul2Trace c0CurX c0CurX c0T0 0x01fe#32 M.xFin M.d2,
    [(0x01fe#32, none, .pure), (0x0200#32, none, .pure)],
    push8Trace 0x03f4 2 c0CurX (w8OfNat M.sharedRaw),
    [(0x0202#32, none, .fifoPop 1 0#32),
     (0x0204#32, none, .readClk),
     (0x0206#32, some (false, c0TstartAddr, 4), .pure),
     (0x0208#32, none, .pure), (0x020a#32, none, .pure), (0x020c#32, none, .pure),
     (0x020e#32, none, .fifoPushAny 3),
     (0x0210#32, none, .halt)] ].flatten

noncomputable def core0FullTrace (inp : P256Ecdh4Input) : List CoreStepSpec :=
  core0FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2)
    (mkEcdh4Model (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2))

private theorem getLast?_append_right {α : Type} (xs ys : List α) (hne : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons _ tl ih =>
    rw [List.cons_append, List.getLast?_cons, ih]
    cases hy : ys.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hy) hne
    | some _ => rfl

private theorem getLast?_flatten_of_getLast? {α : Type} :
    ∀ {ls : List (List α)} {last : List α} {y : α},
      ls.getLast? = some last → last.getLast? = some y → ls.flatten.getLast? = some y
  | [], _, _, hl, _ => by cases hl
  | [x], last, y, hl, hy => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    simpa [hl] using hy
  | hd :: m :: tl, last, y, hl, hy => by
    have htl : (m :: tl).flatten.getLast? = some y :=
      getLast?_flatten_of_getLast? (by simpa [List.getLast?_cons] using hl) hy
    rw [List.flatten_cons, getLast?_append_right _ _ (fun h0 => by simp [h0] at htl)]
    exact htl

private theorem core0FullTraceOf_last_halt (k px py : Nat) (M : Ecdh4Model) :
    (core0FullTraceOf k px py M).getLast? = some (0x0210#32, none, .halt) :=
  getLast?_flatten_of_getLast? (ls := _) rfl rfl

theorem core0FullTrace_last_halt (inp : P256Ecdh4Input) :
    (core0FullTrace inp).getLast? = some (0x0210#32, none, .halt) :=
  core0FullTraceOf_last_halt _ _ _ _

/-! ## 3. Secret-Independent Public Observation Trace (`core0_pubObs`) -/

private theorem pubObs_c0_mul2 (outPtr aPtr bPtr retPc : BitVec 32) (a b : Nat) :
    (c0Mul2Trace outPtr aPtr bPtr retPc a b).map CoreStepSpec.pubObs =
    (c0Mul2Trace outPtr aPtr bPtr retPc 0 0).map CoreStepSpec.pubObs := by
  unfold c0Mul2Trace
  exact pubObs_feMul2_indep 0x0b58 0x06b8#32 0x048c#32 0 1 c0Sp outPtr aPtr bPtr retPc
    (fe8OfNat a) (fe8OfNat b) (fe8OfNat 0) (fe8OfNat 0) (mul2HWords a b) (mul2HWords 0 0)

private theorem pubObs_c0_push8 (pc : Nat) (f : FifoId) (ptr : BitVec 32) (x : Nat) :
    (push8Trace pc f ptr (w8OfNat x)).map CoreStepSpec.pubObs =
    (push8Trace pc f ptr (w8OfNat 0)).map CoreStepSpec.pubObs :=
  pubObs_push8_indep pc f ptr _ _ (w8_len x) (w8_len 0)

private theorem pubObs_c0_pop8 (pc : Nat) (f : FifoId) (ptr : BitVec 32) (x : Nat) :
    (pop8Trace pc f ptr (w8OfNat x)).map CoreStepSpec.pubObs =
    (pop8Trace pc f ptr (w8OfNat 0)).map CoreStepSpec.pubObs :=
  pubObs_pop8_indep pc f ptr _ _ (w8_len x) (w8_len 0)

private theorem pubObs_c0DblIter (b : Fin 3) (s₁ s₂ : Ecdh4DblStep) :
    (c0DblIterTrace b s₁).map CoreStepSpec.pubObs =
    (c0DblIterTrace b s₂).map CoreStepSpec.pubObs := by
  unfold c0DblIterTrace
  simp only [List.flatten_cons, List.flatten_nil, List.map_append,
    pubObs_c0_push8, pubObs_c0_pop8, pubObs_c0_mul2]

private theorem pubObs_c0DblLoop : ∀ (b : Fin 3) (xs ys : List Ecdh4DblStep),
    xs.length = ys.length →
    (c0DblLoopTrace b xs).map CoreStepSpec.pubObs = (c0DblLoopTrace b ys).map CoreStepSpec.pubObs
  | _, [], [], _ => rfl
  | b, x :: xr, y :: yr, hlen => by
    simp only [c0DblLoopTrace, List.map_append]
    rw [pubObs_c0DblIter b x y,
      pubObs_c0DblLoop (nextBank3 b) xr yr (by simp only [List.length_cons] at hlen; omega)]
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen

private theorem pubObs_c0DblN (b : Fin 3) (scan : Bool) (win : Nat)
    (x₁ x₂ m₁ m₂ s₁ s₂ : Nat) (zq₁ zq₂ : Bool)
    (xs ys : List Ecdh4DblStep) (hlen : xs.length = ys.length) :
    (c0DblNTrace b scan win x₁ m₁ s₁ zq₁ xs).map CoreStepSpec.pubObs =
    (c0DblNTrace b scan win x₂ m₂ s₂ zq₂ ys).map CoreStepSpec.pubObs := by
  unfold c0DblNTrace
  cases scan <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.flatten_nil,
      List.map_append, List.map_cons, List.map_nil, CoreStepSpec.pubObs, BioIoOp.commKind,
      pubObs_c0_push8, pubObs_c0DblLoop (nextBank3 b) xs ys hlen]

private theorem pubObs_c0Madd (b : Fin 3) (m₁ m₂ : Ecdh4Madd) :
    (c0MaddTrace b m₁).map CoreStepSpec.pubObs = (c0MaddTrace b m₂).map CoreStepSpec.pubObs := by
  unfold c0MaddTrace
  simp only [List.flatten_cons, List.flatten_nil, List.map_append, List.map_cons, List.map_nil,
    CoreStepSpec.pubObs, BioIoOp.commKind, pubObs_c0_push8, pubObs_c0_pop8, pubObs_c0_mul2]

private theorem pubObs_c0ZadduIter (b : Fin 3) (idx : Nat) (z : Ecdh4ZadduStep) :
    (c0ZadduIterTrace b idx z).map CoreStepSpec.pubObs =
    (c0ZadduIterTrace b idx (mkZadduStep 0 0 0 0 0)).map CoreStepSpec.pubObs := by
  unfold c0ZadduIterTrace
  simp only [List.flatten_cons, List.flatten_nil, List.map_append,
    pubObs_c0_push8, pubObs_c0_pop8, pubObs_c0_mul2]

private theorem pubObs_c0BwdIter (b : Fin 3) (idx : Nat) (bs : Ecdh4BwdStep) :
    (c0BwdIterTrace b idx bs).map CoreStepSpec.pubObs =
    (c0BwdIterTrace b idx (ecdh4BwdStepAt (mkEcdh4Model 0 0 0).fwd6 0 0)).map CoreStepSpec.pubObs :=
      by
  unfold c0BwdIterTrace
  simp only [List.flatten_cons, List.flatten_nil, List.map_append,
    pubObs_c0_push8, pubObs_c0_pop8, pubObs_c0_mul2]

private theorem pubObs_c0Win (b : Fin 3) (win : Nat) (a₁ a₂ : Ecdh4Acc) (d₁ d₂ : Ecdh4Dbl4)
    (m₁ m₂ : Ecdh4Madd) (isLast : Bool) :
    (c0WinTrace b win a₁ d₁ m₁ isLast).map CoreStepSpec.pubObs =
    (c0WinTrace b win a₂ d₂ m₂ isLast).map CoreStepSpec.pubObs := by
  unfold c0WinTrace
  cases isLast <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.flatten_nil,
      List.map_append] <;>
    rw [pubObs_c0DblN b true win a₁.x a₂.x d₁.mag d₂.mag d₁.sgn d₂.sgn d₁.zeroQ d₂.zeroQ
        [d₁.s0, d₁.s1, d₁.s2, d₁.s3] [d₂.s0, d₂.s1, d₂.s2, d₂.s3] rfl,
      pubObs_c0Madd (next2Bank3 b) m₁ m₂]

private theorem pubObs_c0WinLoop (k : Nat) (tx ty : Nat → Nat) :
    ∀ (rem : Nat) (b : Fin 3),
      (c0WinLoopTrace k tx ty rem b).map CoreStepSpec.pubObs =
      (c0WinLoopTrace 0 (fun _ => 0) (fun _ => 0) rem b).map CoreStepSpec.pubObs
  | 0, _ => rfl
  | rem + 1, b => by
    dsimp only [c0WinLoopTrace]
    simp only [List.map_append]
    rw [pubObs_c0Win b (63 - (63 - rem)) _ _ _ _ _ _ (rem == 0),
      pubObs_c0WinLoop k tx ty rem (nextBank3 b)]

private theorem core0_pubObs_of (k₁ px₁ py₁ k₂ px₂ py₂ : Nat) (M₁ M₂ : Ecdh4Model) :
    (core0FullTraceOf k₁ px₁ py₁ M₁).map CoreStepSpec.pubObs =
    (core0FullTraceOf k₂ px₂ py₂ M₂).map CoreStepSpec.pubObs := by
  unfold core0FullTraceOf
  simp only [List.flatten_cons, List.flatten_nil, List.map_append, List.map_cons, List.map_nil,
    CoreStepSpec.pubObs, BioIoOp.commKind, pubObs_c0_mul2, pubObs_c0_push8, pubObs_c0_pop8,
    pubObs_c0ZadduIter, pubObs_c0BwdIter, pubObs_c0WinLoop]
  rw [pubObs_c0DblN 1 false 0 M₁.win0Dbl4.accOut.x M₂.win0Dbl4.accOut.x 0 0 0 0 false false
    [M₁.dbl1Step] [M₂.dbl1Step] rfl]

/-- Universal secret-independence of Core 0's full `(pc, memAccess, commKind)` trace! -/
theorem core0_pubObs (inp₁ inp₂ : P256Ecdh4Input) :
    (core0FullTrace inp₁).map CoreStepSpec.pubObs =
    (core0FullTrace inp₂).map CoreStepSpec.pubObs :=
  core0_pubObs_of _ _ _ _ _ _ _ _

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
