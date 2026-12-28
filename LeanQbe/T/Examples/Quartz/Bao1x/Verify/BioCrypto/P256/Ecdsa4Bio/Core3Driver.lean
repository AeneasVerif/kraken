/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsMulti
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256CurveMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256FieldMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core3Phases

/-!
# End-to-End Zero-Kraken-TCB Verification of Core 3 (`p256_4core_c3`) (`Ecdsa4Bio.Core3Driver`)

Top-level ZERO-Kraken-TCB verification contract for `p256_4core_c3`:
`BLEP-001` cert, Kahn-resumable waves (`c3_wave0_bootPushN` .. `c3_wave13_park`),
external interleaving frame transport, and secret-independent constant-time PC traces.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit (BioIoOp CoreIoExec)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

local notation:max "bv32 " n:arg => BitVec.ofNat 32 n
local notation:max "pc2 " h:arg => pcAt 0#32 (2 * h)

/-! ## 1. Headline 1: Static `BLEP-001` Errata Freedom & 4 KiB SRAM Fit (ZERO Kraken TCB) -/

@[expose] public section

/-- **Core 3 Headline 1 (`p256_4core_c3_blep001_cert`, ZERO Kraken TCB):**
`p256_4core_c3` passes Tier-2 `checkBioHalfwords`, strict `BLEP-001` raw errata validation,
exact `.text`/`.rodata` lengths, alignment, and 4 KiB SRAM fit. -/
theorem p256_4core_c3_blep001_cert :
    checkBioHalfwords p256_4core_c3.execHalfwords = true ∧
    checkBlep001RawHalfwords p256_4core_c3.execHalfwords = true ∧
    p256_4core_c3.textRegions.all checkP256TextRegion = true ∧
    p256_4core_c3.textHalfwords.length * 2 = p256_4core_c3.textBytes ∧
    p256_4core_c3.rodataWords.length * 4 =
      ((p256_4core_c3.rodataBytes + 3) / 4) * 4 ∧
    p256_4core_c3.imageBytes + p256_4core_c3.peakStackBytes ≤ 4096 ∧
    p256_4core_c3.rodataBase % 4 = 0 ∧
    p256_4core_c3.imageBytes % 4 = 0 :=
  checkP256CryptoImage_sound p256_4core_c3 p256_4core_c3_cert

/-- Little-endian radix-`2^32` natural number decoded from a 32-bit word list. -/
noncomputable def c3WordsVal : List (BitVec 32) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 32 * c3WordsVal ws

/-- Canonical 8-word P-256 curve order `n256` pushed by Core 3 to `x19` at boot. -/
noncomputable def c3ConstNWords : List (BitVec 32) :=
  [ 0xfc632551#32, 0xf3b9cac2#32, 0xa7179e84#32, 0xbce6faad#32
  , 0xffffffff#32, 0xffffffff#32, 0x00000000#32, 0xffffffff#32 ]

/-- Canonical 9-word P-256 field prime `p256` loaded by Core 3 in Phase 3 (`init_p9`). -/
noncomputable def c3P256Words9 : List (BitVec 32) :=
  [ 0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0x00000000#32
  , 0x00000000#32, 0x00000000#32, 0x00000001#32, 0xffffffff#32, 0x00000000#32 ]

end

/-! ## 2. Zero-Kraken-TCB Public Functional Specs & Secret-Independent PC Traces -/

public noncomputable def c3CombOutPt (w0 w1 : BitVec 32) : XyzzPt := comb4cRunPt 3 w0 w1

public noncomputable def c3Wave0Trace : List (BitVec 32) := c3Wave0Pcs
public noncomputable def c3Wave1Trace : List (BitVec 32) := c3Wave1Pcs
public noncomputable def c3Wave2Trace : List (BitVec 32) := c3Wave2Pcs
public noncomputable def c3Wave3Trace (k : Nat) : List (BitVec 32) := fifoLoopPcs 1219 k
public noncomputable def c3Wave4Trace : List (BitVec 32) := comb4cRunPcs 3
public noncomputable def c3Wave5Trace : List (BitVec 32) := c3Wave5Pcs
public noncomputable def c3Wave6Trace (k : Nat) : List (BitVec 32) := fifoLoopPcs 1282 k
public noncomputable def c3Wave7Trace : List (BitVec 32) := c3Wave7Pcs
public noncomputable def c3FgRoundTrace (mode : Bool) (remAfter : Nat) : List (BitVec 32) :=
  fgRoundPcs mode remAfter
public noncomputable def c3FgLastTrace (mode : Bool) : List (BitVec 32) := fgLastPcs mode
public noncomputable def c3Wave9Trace : List (BitVec 32) := c3Wave9Pcs
public noncomputable def c3Wave10Trace (k : Nat) : List (BitVec 32) := fifoLoopPcs 1307 k
public noncomputable def c3Wave11Trace : List (BitVec 32) := c3Wave11Pcs
public noncomputable def c3Wave13Trace (n : Nat) : List (BitVec 32) :=
  List.replicate n (bv32 (2 * 1316))

/-- Zero-Kraken-TCB public view of a Core 3 SafeGCD `fg_worker` state. -/
public structure C3FgView where
  bufA  : List (BitVec 32)
  bufG  : List (BitVec 32)
  bufB  : List (BitVec 32)
  u     : BitVec 32
  v     : BitVec 32
  q     : BitVec 32
  r     : BitVec 32
  rem   : Nat
  mode  : Bool
  delta : BitVec 32
  ping  : Bool
  deriving DecidableEq, Repr

private noncomputable def FgState.toView (st : FgState) : C3FgView :=
  ⟨st.bufA, st.bufG, st.bufB, st.u, st.v, st.q, st.r, st.rem, st.mode, st.delta, st.ping⟩

private noncomputable def C3FgView.toFg (vw : C3FgView) (ra dsRa : BitVec 32) : FgState :=
  ⟨vw.bufA, vw.bufG, vw.bufB, vw.u, vw.v, vw.q, vw.r, vw.rem, ra, vw.mode, vw.delta, vw.ping, dsRa⟩

public noncomputable def c3FgRoundSpec (vw : C3FgView)
    (in4 : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) : C3FgView × List BioIoOp :=
  let res := fgRoundStep (vw.toFg 0#32 0#32) in4
  (res.1.toView, res.2)

public noncomputable def c3FgLastSpec (vw : C3FgView)
    (in4 : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) :
    C3FgView × List BioIoOp × BitVec 32 :=
  let res := fgLastStep (vw.toFg 0#32 0#32) in4
  (res.1.toView, res.2.1, res.2.2)

/-! ## 3. Private External-Kahn Transport & Memory-Layout Helpers -/

open Kraken Kraken.RISCV LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit in
private theorem bioKrakenRelScratch_same_imem3 {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {ks : MachineState 32}
    (hrel : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c sh₁ ks)
    (hloc : BioLocalSramDom ks.data.dmem)
    (him : sh₂.imems.get 3 = sh₁.imems.get 3) :
    BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c sh₂ ks := by
  have hbyte : ∀ a : BitVec 32, a.toNat < 0x1000 →
      bioReadByte 3 sh₂ a = bioReadByte 3 sh₁ a := fun a ha => by
    have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by
      have haLt : (a &&& ~~~3#32).toNat < 0x1000 := by
        rw [BitVec.toNat_and]
        exact Nat.lt_of_le_of_lt Nat.and_le_left ha
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    simp only [bioReadByte, bioReadWord32, routeAddr, htop, beq_self_eq_true, ↓reduceIte, him]
  have hmemEq : bioMemAgrees 3 sh₂ ks.data.dmem := fun a b hg => by
    have haMem : a ∈ ks.data.dmem := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr
      (by rw [← Std.ExtHashMap.get?_eq_getElem?, hg]; rfl)
    rw [hbyte a (hloc a haMem)]
    exact hrel.memEq a b hg
  have hcode : bioCodeMatchesImage 3 sh₂ (c23TextBytes 3) 0#32 := by
    have hsz : (c23TextBytes 3).size = 4 * 659 := by
      rw [c23TextBytes, wordsToByteArray_size, c23TextWords_length]
      decide
    have hlt : ∀ off, off < (c23TextBytes 3).size → (0#32 + bv32 off).toNat < 0x1000 :=
      fun off hoff => by rw [BitVec.zero_add, BitVec.toNat_ofNat]; omega
    refine ⟨hrel.codeEq.1, fun off hoff => Or.inl (hlt off hoff), fun off hoff => ?_⟩
    rw [hbyte _ (hlt off hoff)]
    exact hrel.codeEq.2.2 off hoff
  exact ⟨⟨hrel.notTrapped, hrel.noPending, hrel.pcEven, hrel.pcEq, hrel.regsEq,
    hmemEq, bioLocalSramDom_implies_noAliasDom hloc, hcode, hrel.codeDisj⟩, hrel.x26Eq, hrel.x27Eq⟩

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit in
private theorem c3WordsVal_eq_evalWords32 (ws : List (BitVec 32)) :
    c3WordsVal ws = evalWords32 ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => rw [c3WordsVal, evalWords32_cons, ih]

open Kraken Kraken.RISCV LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit in
private theorem c3_imem {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {R : Mem 32 → Prop}
    (hR : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c sh ks)
    (hdm : ks.data.dmem =⋆ Core3Rodata ⋆ R) :
    ImemMatchesImage (sh.imems.get 3) p256_4core_c3 :=
  imemMatchesImage_of_rel_rodata (cid := 3) (Or.inr rfl) hR (by
    simp only [show ((3 : CoreId) = 2) = False by decide, ↓reduceIte]; exact hdm)

open Kraken Kraken.RISCV in
private def C3StkMem (ks : MachineState 32) (s : Fin 8 → List (BitVec 32))
    (kBuf : List (BitVec 32)) (w0 w1 : BitVec 32) : Prop :=
  ∃ (pad3 : List (BitVec 32)) (m0 m1 m2 r0 r1 j top : BitVec 32),
    pad3.length = 3 ∧ (∀ i : Fin 8, (s i).length = 8) ∧ kBuf.length = 8 ∧
    (ks.data.dmem =⋆ Core3Rodata ⋆ WordsAt 0x0eb0#32 pad3 ⋆
      Eq ((UInt32.ofBitVec m0).At (c3Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c3Sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (c3Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c3Sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1).At (c3Sp - 4#32)) ⋆ Slots8 c3Sp s ⋆ WordsAt (c3Sp + 256#32) kBuf ⋆
      Eq ((UInt32.ofBitVec w0).At (c3Sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (c3Sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec j).At (c3Sp + 296#32)) ⋆ Eq ((UInt32.ofBitVec top).At (c3Sp + 300#32)))

open Kraken Kraken.RISCV LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit in
private theorem c3StkMem_imem {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {s kBuf w0 w1} (hR : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c sh ks)
    (hM : C3StkMem ks s kBuf w0 w1) :
    ImemMatchesImage (sh.imems.get 3) p256_4core_c3 := by
  rcases hM with ⟨_, _, _, _, _, _, _, _, _, _, _, hdm⟩
  exact c3_imem hR (by ecancel)

private theorem fgState_toView_toFg (st : FgState) : st.toView.toFg st.ra st.dsRa = st := by
  cases st
  rfl

private theorem fgRoundStep_view_spec (vw : C3FgView) (ra dsRa : BitVec 32)
    (in4 : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
    (hA9 : vw.bufA.length = 9) (hG9 : vw.bufG.length = 9) (hB9 : vw.bufB.length = 9)
    (hrem2 : 2 ≤ vw.rem) (hrem20 : vw.rem ≤ 20) :
    (fgRoundStep (vw.toFg ra dsRa) in4).1.toView = (c3FgRoundSpec vw in4).1 ∧
    (fgRoundStep (vw.toFg ra dsRa) in4).2 = (c3FgRoundSpec vw in4).2 ∧
    (fgRoundStep (vw.toFg ra dsRa) in4).1.ra = ra ∧
    (fgRoundStep (vw.toFg ra dsRa) in4).1.wf ∧
    (fgRoundStep (vw.toFg ra dsRa) in4).1.rem = vw.rem - 1 := by
  rcases vw with ⟨bufA, bufG, bufB, u, v, q, r, rem, mode, delta, ping⟩
  dsimp only at hA9 hG9 hB9 hrem2 hrem20
  have ht1B := fgShrinkT1_bounds (rem' := rem - 1) (by omega) (by omega)
  have hTakeF : ((if ping then bufB else bufA).take (fgShrinkT1 (rem - 1) + 1)).length =
      fgShrinkT1 (rem - 1) + 1 := by cases ping <;> simp [hA9, hB9] <;> omega
  have hTakeG : (bufG.take (fgShrinkT1 (rem - 1) + 1)).length = fgShrinkT1 (rem - 1) + 1 := by
    simp [hG9]
    omega
  have hRpL : ∀ (n : Nat) (p o : List (BitVec 32)), n ≤ 9 → p.length = n → o.length = 9 →
      (replacePrefix n p o).length = 9 := fun n p o hn hp ho => by
    simp [replacePrefix, hp, ho]
    omega
  have hSgL : ∀ (s0 s1 : BitVec 32),
      (sgUpdateFgWords s0 s1 ((if ping then bufB else bufA).take (fgShrinkT1 (rem - 1) + 1))
        (bufG.take (fgShrinkT1 (rem - 1) + 1))).1.length = fgShrinkT1 (rem - 1) + 1 := fun s0 s1 =>
    (sgUpdateFgWords_len s0 s1 _ _ (by intro h; rw [h] at hTakeF; simp at hTakeF)
      (by omega)).trans hTakeF
  cases mode <;> cases ping <;>
    simp only [c3FgRoundSpec, fgRoundStep, C3FgView.toFg, FgState.toView, FgState.fBuf, FgState.wf,
      Bool.false_eq_true, ↓reduceIte]
  · have hS := fun s0 s1 => by simpa only [Bool.false_eq_true, ↓reduceIte] using hSgL s0 s1
    exact ⟨trivial, trivial, trivial, ⟨hA9, hRpL _ _ _ (by omega) (hS _ _) hG9,
      hRpL _ _ _ (by omega) (hS _ _) hB9⟩, trivial⟩
  · have hS := fun s0 s1 => by simpa only [↓reduceIte] using hSgL s0 s1
    exact ⟨trivial, trivial, trivial, ⟨hRpL _ _ _ (by omega) (hS _ _) hA9,
      hRpL _ _ _ (by omega) (hS _ _) hG9, hB9⟩, trivial⟩
  · generalize divstepsNSwar delta (bufA.headD 0#32) (bufG.headD 0#32) = ds
    have hS := fun s0 s1 => by simpa only [Bool.false_eq_true, ↓reduceIte] using hSgL s0 s1
    exact ⟨trivial, trivial, trivial, ⟨hA9, hRpL _ _ _ (by omega) (hS _ _) hG9,
      hRpL _ _ _ (by omega) (hS _ _) hB9⟩, trivial⟩
  · generalize divstepsNSwar delta (bufB.headD 0#32) (bufG.headD 0#32) = ds
    have hS := fun s0 s1 => by simpa only [↓reduceIte] using hSgL s0 s1
    exact ⟨trivial, trivial, trivial, ⟨hRpL _ _ _ (by omega) (hS _ _) hA9,
      hRpL _ _ _ (by omega) (hS _ _) hG9, hB9⟩, trivial⟩

private theorem fgLastStep_view_spec (vw : C3FgView) (ra dsRa : BitVec 32)
    (in4 : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
    (hA9 : vw.bufA.length = 9) (hG9 : vw.bufG.length = 9) (hB9 : vw.bufB.length = 9) :
    (fgLastStep (vw.toFg ra dsRa) in4).1.toView = (c3FgLastSpec vw in4).1 ∧
    (fgLastStep (vw.toFg ra dsRa) in4).2.1 = (c3FgLastSpec vw in4).2.1 ∧
    (fgLastStep (vw.toFg ra dsRa) in4).2.2 = (c3FgLastSpec vw in4).2.2 ∧
    (fgLastStep (vw.toFg ra dsRa) in4).1.wf := by
  rcases vw with ⟨bufA, bufG, bufB, u, v, q, r, rem, mode, delta, ping⟩
  dsimp only at hA9 hG9 hB9
  have hTake3F : ((if ping then bufB else bufA).take 3).length = 3 := by
    cases ping <;> simp [hA9, hB9]
  have hTake3G : (bufG.take 3).length = 3 := by simp [hG9]
  have hSgL : ∀ (s0 s1 : BitVec 32),
      (sgUpdateFgWords s0 s1 ((if ping then bufB else bufA).take 3) (bufG.take 3)).1.length = 3 :=
    fun s0 s1 => (sgUpdateFgWords_len s0 s1 _ _ (by intro h; rw [h] at hTake3F; simp at hTake3F)
      (by omega)).trans hTake3F
  cases mode <;> cases ping <;>
    simp only [c3FgLastSpec, fgLastStep, C3FgView.toFg, FgState.toView, FgState.fBuf, FgState.wf,
      Bool.false_eq_true, ↓reduceIte]
  · have hS := fun s0 s1 => by simpa only [Bool.false_eq_true, ↓reduceIte] using hSgL s0 s1
    exact ⟨trivial, trivial, trivial, ⟨hA9, hG9, by simp [replacePrefix, hS, hB9]⟩⟩
  · have hS := fun s0 s1 => by simpa only [↓reduceIte] using hSgL s0 s1
    exact ⟨trivial, trivial, trivial, ⟨by simp [replacePrefix, hS, hA9], hG9, hB9⟩⟩
  · generalize divstepsNSwar delta (bufA.headD 0#32) (bufG.headD 0#32) = ds
    have hS := fun s0 s1 => by simpa only [Bool.false_eq_true, ↓reduceIte] using hSgL s0 s1
    exact ⟨trivial, trivial, trivial, ⟨hA9, hG9, by simp [replacePrefix, hS, hB9]⟩⟩
  · generalize divstepsNSwar delta (bufB.headD 0#32) (bufG.headD 0#32) = ds
    have hS := fun s0 s1 => by simpa only [↓reduceIte] using hSgL s0 s1
    exact ⟨trivial, trivial, trivial, ⟨by simp [replacePrefix, hS, hA9], hG9, hB9⟩⟩

/-! ## 4. Zero-Kraken-TCB Opaque Core 3 Wave Invariants (Kahn-Composable!) -/

/-- Core 3 state right after Boot Wave 0 (`const_N → x19`), waiting for `ev5` (`pc = 0x0974`). -/
public def C3AtEv5 (c : BioCoreState) (sh : BioSharedState) : Prop :=
  ∃ (ks : Kraken.RISCV.MachineState 32) (s : Fin 8 → List (BitVec 32))
    (kBuf : List (BitVec 32)) (w0 w1 : BitVec 32),
    BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pc2 1210 ∧ ks.data.regs.get .sp = c3Sp ∧ C3StkMem ks s kBuf w0 w1

/-- Core 3 state right after `ev5` (`pc = 0x097a`), ready to pop `(w0, w1)` from `x19`. -/
public def C3AtPopW01 (c : BioCoreState) (sh : BioSharedState) : Prop :=
  ∃ (ks : Kraken.RISCV.MachineState 32) (s : Fin 8 → List (BitVec 32))
    (kBuf : List (BitVec 32)) (w0 w1 : BitVec 32),
    BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pc2 1213 ∧ ks.data.regs.get .sp = c3Sp ∧ C3StkMem ks s kBuf w0 w1

/-- Core 3 state ready to pop `rem` remaining words of `rawK` from `x19` (`pc = 0x0986`). -/
public def C3AtPopRawK (c : BioCoreState) (sh : BioSharedState)
    (w0 w1 : BitVec 32) (popped : List (BitVec 32)) : Prop :=
  popped.length ≤ 8 ∧
  ∃ (ks : Kraken.RISCV.MachineState 32) (s : Fin 8 → List (BitVec 32)) (kBuf : List (BitVec 32)),
    BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pc2 1219 ∧ ks.data.regs.get .sp = c3Sp ∧
    ks.data.regs.get .a0 = c3Sp + 256#32 + bv32 (4 * popped.length) ∧
    ks.data.regs.get .a2 = bv32 (8 - popped.length) ∧
    kBuf.take popped.length = popped ∧ C3StkMem ks s kBuf w0 w1

/-- Core 3 state ready for Phase 1 `COMB_RUN_4C` (`pc = 0x0990`). -/
public def C3AtComb (c : BioCoreState) (sh : BioSharedState)
    (w0 w1 : BitVec 32) (rawK : List (BitVec 32)) : Prop :=
  rawK.length = 8 ∧
  ∃ (ks : Kraken.RISCV.MachineState 32) (s : Fin 8 → List (BitVec 32)),
    BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pc2 1224 ∧ ks.data.regs.get .sp = c3Sp ∧ C3StkMem ks s rawK w0 w1

/-- Core 3 state right after `COMB_RUN_4C`, holding exact `Q3` words matching `c3CombOutPt w0 w1`
mod `p256`, waiting for `ev2` (`pc = 0x09fa`). -/
public def C3AtEv2 (c : BioCoreState) (sh : BioSharedState)
    (w0 w1 : BitVec 32) (rawK q3Words : List (BitVec 32)) : Prop :=
  rawK.length = 8 ∧ q3Words.length = 32 ∧
  c3WordsVal (q3Words.take 8) % p256 = (c3CombOutPt w0 w1).X ∧
  c3WordsVal ((q3Words.drop 8).take 8) % p256 = (c3CombOutPt w0 w1).Y ∧
  c3WordsVal ((q3Words.drop 16).take 8) % p256 = (c3CombOutPt w0 w1).ZZ ∧
  c3WordsVal (q3Words.drop 24) % p256 = (c3CombOutPt w0 w1).ZZZ ∧
  ∃ (ks : Kraken.RISCV.MachineState 32) (s : Fin 8 → List (BitVec 32)),
    BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pc2 1277 ∧ ks.data.regs.get .sp = c3Sp ∧
    q3Words = s 0 ++ s 1 ++ s 2 ++ s 3 ∧ C3StkMem ks s rawK w0 w1

/-- Core 3 state pushing 32-word `Q3 → x18` with `sent` words already pushed (`0 ≤ sent ≤ 32`). -/
public def C3AtPushQ3 (c : BioCoreState) (sh : BioSharedState)
    (rawK q3Words : List (BitVec 32)) (sent : Nat) : Prop :=
  rawK.length = 8 ∧ q3Words.length = 32 ∧ sent ≤ 32 ∧
  ∃ (ks : Kraken.RISCV.MachineState 32) (s : Fin 8 → List (BitVec 32)) (w0 w1 : BitVec 32),
    BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pcAt 0#32 (if sent == 32 then 2 * 1287 else 2 * 1282) ∧
    ks.data.regs.get .sp = c3Sp ∧
    ks.data.regs.get .a0 = c3Sp + bv32 (4 * sent) ∧
    ks.data.regs.get .a2 = bv32 (32 - sent) ∧
    q3Words = s 0 ++ s 1 ++ s 2 ++ s 3 ∧ C3StkMem ks s rawK w0 w1

/-- Core 3 state inside `fg_worker` loop (`pc = 0x08b8`) with view `vw` (`1 ≤ vw.rem ≤ 20`). -/
public def C3AtFgLoop (c : BioCoreState) (sh : BioSharedState)
    (vw : C3FgView) (retPc : Nat) : Prop :=
  vw.bufA.length = 9 ∧ vw.bufG.length = 9 ∧ vw.bufB.length = 9 ∧ 1 ≤ vw.rem ∧ vw.rem ≤ 20 ∧
  ∃ (ks : Kraken.RISCV.MachineState 32) (dsRa : BitVec 32) (Rrest : Mem 32 → Prop),
    BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pc2 1116 ∧ ks.data.regs.get .sp = c3Sp ∧
    (ks.data.dmem =⋆ FgFrame c3Sp (vw.toFg (bv32 (2 * retPc)) dsRa) ⋆ Core3Rodata ⋆ Rrest)

/-- Core 3 state right after Phase 2 Mod-`N` `fg_worker` returns (`pc = 0x0a2a`). -/
public def C3AtPhase3Init (c : BioCoreState) (sh : BioSharedState) (vw : C3FgView) : Prop :=
  vw.bufA.length = 9 ∧ vw.bufG.length = 9 ∧ vw.bufB.length = 9 ∧
  ∃ (ks : Kraken.RISCV.MachineState 32) (ra dsRa : BitVec 32) (Rrest : Mem 32 → Prop),
    BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pc2 1301 ∧ ks.data.regs.get .sp = c3Sp ∧
    (ks.data.dmem =⋆ FgFrame c3Sp (vw.toFg ra dsRa) ⋆ Core3Rodata ⋆ Rrest)

/-- Core 3 state popping 8-word `ZZ ← x16` (`pc = 0x0a36` while `popped < 8`, `0x0a40` at `8`). -/
public def C3AtPopZZ (c : BioCoreState) (sh : BioSharedState)
    (vw : C3FgView) (popped : List (BitVec 32)) : Prop :=
  vw.bufA.length = 9 ∧ vw.bufG.length = 9 ∧ vw.bufB.length = 9 ∧ popped.length ≤ 8 ∧
  ∃ (ks : Kraken.RISCV.MachineState 32) (ra dsRa g8Old : BitVec 32)
    (gRem : List (BitVec 32)) (Rrest : Mem 32 → Prop),
    BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pcAt 0#32 (if popped.length == 8 then 2 * 1312 else 2 * 1307) ∧
    ks.data.regs.get .sp = c3Sp ∧
    ks.data.regs.get .a0 = c3Sp + 36#32 + bv32 (4 * popped.length) ∧
    ks.data.regs.get .a2 = bv32 (8 - popped.length) ∧
    gRem.length = 8 - popped.length ∧
    (let st := vw.toFg ra dsRa
     ks.data.dmem =⋆ WordsAt c3Sp st.bufA ⋆ WordsAt (c3Sp + 36#32) popped ⋆
      WordsAt (c3Sp + 36#32 + bv32 (4 * popped.length)) gRem ⋆
      Eq ((UInt32.ofBitVec g8Old).At (c3Sp + 68#32)) ⋆ WordsAt (c3Sp + 72#32) st.bufB ⋆
      Eq ((UInt32.ofBitVec st.u).At (c3Sp + 108#32)) ⋆
      Eq ((UInt32.ofBitVec st.v).At (c3Sp + 112#32)) ⋆
      Eq ((UInt32.ofBitVec st.q).At (c3Sp + 116#32)) ⋆
      Eq ((UInt32.ofBitVec st.r).At (c3Sp + 120#32)) ⋆
      Eq ((UInt32.ofBitVec (bv32 st.rem)).At (c3Sp + 124#32)) ⋆
      Eq ((UInt32.ofBitVec st.ra).At (c3Sp + 128#32)) ⋆
      Eq ((UInt32.ofBitVec st.modeWord).At (c3Sp + 132#32)) ⋆
      Eq ((UInt32.ofBitVec st.delta).At (c3Sp + 136#32)) ⋆
      Eq ((UInt32.ofBitVec st.pingWord).At (c3Sp + 140#32)) ⋆
      Eq ((UInt32.ofBitVec st.dsRa).At (c3Sp - 16#32)) ⋆ Core3Rodata ⋆ Rrest)

/-- Core 3 state parked at `.Lc3_done` (`pc = 0x0a48`). -/
public def C3AtPark (c : BioCoreState) (sh : BioSharedState) : Prop :=
  ∃ (ks : Kraken.RISCV.MachineState 32) (Rrest : Mem 32 → Prop),
    BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pc2 1316 ∧ (ks.data.dmem =⋆ Core3Rodata ⋆ Rrest)

/-! ## 5. External Interleaving Frame Transport Theorems (Zero Kraken TCB) -/

public theorem c3AtEv5_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    (h : C3AtEv5 c sh₁) (him : sh₂.imems.get 3 = sh₁.imems.get 3) : C3AtEv5 c sh₂ := by
  rcases h with ⟨ks, s, kBuf, w0, w1, hrel, hloc, rest⟩
  exact ⟨ks, s, kBuf, w0, w1, bioKrakenRelScratch_same_imem3 hrel hloc him, hloc, rest⟩

public theorem c3AtPopW01_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    (h : C3AtPopW01 c sh₁) (him : sh₂.imems.get 3 = sh₁.imems.get 3) : C3AtPopW01 c sh₂ := by
  rcases h with ⟨ks, s, kBuf, w0, w1, hrel, hloc, rest⟩
  exact ⟨ks, s, kBuf, w0, w1, bioKrakenRelScratch_same_imem3 hrel hloc him, hloc, rest⟩

public theorem c3AtPopRawK_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {w0 w1 popped} (h : C3AtPopRawK c sh₁ w0 w1 popped)
    (him : sh₂.imems.get 3 = sh₁.imems.get 3) : C3AtPopRawK c sh₂ w0 w1 popped := by
  rcases h with ⟨hL, ks, s, kBuf, hrel, hloc, rest⟩
  exact ⟨hL, ks, s, kBuf, bioKrakenRelScratch_same_imem3 hrel hloc him, hloc, rest⟩

public theorem c3AtComb_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {w0 w1 rawK} (h : C3AtComb c sh₁ w0 w1 rawK) (him : sh₂.imems.get 3 = sh₁.imems.get 3) :
    C3AtComb c sh₂ w0 w1 rawK := by
  rcases h with ⟨hL, ks, s, hrel, hloc, rest⟩
  exact ⟨hL, ks, s, bioKrakenRelScratch_same_imem3 hrel hloc him, hloc, rest⟩

public theorem c3AtEv2_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {w0 w1 rawK q3} (h : C3AtEv2 c sh₁ w0 w1 rawK q3) (him : sh₂.imems.get 3 = sh₁.imems.get 3) :
    C3AtEv2 c sh₂ w0 w1 rawK q3 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, ks, s, hrel, hloc, rest⟩
  exact ⟨h1, h2, h3, h4, h5, h6, ks, s, bioKrakenRelScratch_same_imem3 hrel hloc him, hloc, rest⟩

public theorem c3AtPushQ3_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {rawK q3 sent} (h : C3AtPushQ3 c sh₁ rawK q3 sent)
    (him : sh₂.imems.get 3 = sh₁.imems.get 3) : C3AtPushQ3 c sh₂ rawK q3 sent := by
  rcases h with ⟨h1, h2, h3, ks, s, w0, w1, hrel, hloc, rest⟩
  exact ⟨h1, h2, h3, ks, s, w0, w1, bioKrakenRelScratch_same_imem3 hrel hloc him, hloc, rest⟩

public theorem c3AtFgLoop_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {vw retPc} (h : C3AtFgLoop c sh₁ vw retPc) (him : sh₂.imems.get 3 = sh₁.imems.get 3) :
    C3AtFgLoop c sh₂ vw retPc := by
  rcases h with ⟨h1, h2, h3, h4, h5, ks, dsRa, Rrest, hrel, hloc, rest⟩
  exact ⟨h1, h2, h3, h4, h5, ks, dsRa, Rrest, bioKrakenRelScratch_same_imem3 hrel hloc him, hloc,
    rest⟩

public theorem c3AtPhase3Init_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {vw} (h : C3AtPhase3Init c sh₁ vw) (him : sh₂.imems.get 3 = sh₁.imems.get 3) :
    C3AtPhase3Init c sh₂ vw := by
  rcases h with ⟨h1, h2, h3, ks, ra, dsRa, Rrest, hrel, hloc, rest⟩
  exact ⟨h1, h2, h3, ks, ra, dsRa, Rrest, bioKrakenRelScratch_same_imem3 hrel hloc him, hloc, rest⟩

public theorem c3AtPopZZ_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {vw popped} (h : C3AtPopZZ c sh₁ vw popped) (him : sh₂.imems.get 3 = sh₁.imems.get 3) :
    C3AtPopZZ c sh₂ vw popped := by
  rcases h with ⟨h1, h2, h3, h4, ks, ra, dsRa, g8, gRem, Rrest, hrel, hloc, rest⟩
  exact ⟨h1, h2, h3, h4, ks, ra, dsRa, g8, gRem, Rrest,
    bioKrakenRelScratch_same_imem3 hrel hloc him, hloc, rest⟩

public theorem c3AtPark_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    (h : C3AtPark c sh₁) (him : sh₂.imems.get 3 = sh₁.imems.get 3) : C3AtPark c sh₂ := by
  rcases h with ⟨ks, Rrest, hrel, hloc, rest⟩
  exact ⟨ks, Rrest, bioKrakenRelScratch_same_imem3 hrel hloc him, hloc, rest⟩

/-! ## 6. Zero-Kraken-TCB Top-Level Core 3 Wave Contracts (`Wave 0 .. Wave 13`) -/

/-- **Wave 0 (`0x0000 .. 0x0974`, pure `BioIsa` boot):** pushes 8w `c3ConstNWords → FIFO3`. -/
public theorem c3_wave0_bootPushN {core₀ : BioCoreState} {shared₀ : BioSharedState}
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0#32)
    (him : ImemMatchesImage (shared₀.imems.get 3) p256_4core_c3)
    (hf3 : (shared₀.fifos.get 3).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c3Wave0Trace.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' (c3ConstNWords.map
          (.fifoPush 3)) c3Wave0Trace) ∧
      C3AtEv5 core' shared' ∧
      (shared'.fifos.get 3).entries = c3ConstNWords ∧
      (∀ f : FifoId, f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  obtain ⟨c', sh', ks', pad3, m0, m1, m2, r0, r1, w0, w1, j, top, s, kBuf,
    hE, hR, hloc, hpc', hsp', hp3L, hsL, hkL, hdm', hf3', hfo', hev', _, hIm'⟩ :=
    c3Wave0_bootPushN_io hnt hnp hpc him hf3
  exact ⟨c', sh', hE,
    ⟨ks', s, kBuf, w0, w1, hR, hloc, hpc', hsp',
      ⟨pad3, m0, m1, m2, r0, r1, j, top, hp3L, hsL, hkL, hdm'⟩⟩,
    hf3', hfo', hev', hIm'⟩

/-- **Wave 1 (`0x0974 .. 0x097a`):** waits & clears `ev5` (`mask = 32#32`). -/
public theorem c3_wave1_waitEv5 {core₀ : BioCoreState} {shared₀ : BioSharedState}
    (hst : C3AtEv5 core₀ shared₀)
    (hready : (32#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c3Wave1Trace.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared'
          [.evWait 32#32 shared₀.aggregatedEvents,
            .evClr ((32#32).extractLsb' 0 24)] c3Wave1Trace) ∧
      C3AtPopW01 core' shared' ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~((32#32).extractLsb' 0 24) ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  rcases hst with ⟨ks₀, s, kBuf, w0, w1, hR₀, hloc₀, hpc₀, hsp₀, hM₀⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', hf', hev', _, _⟩ :=
    c3Wave1_waitEv5_io hR₀ hloc₀ hpc₀ hsp₀ hready
  have hM' : C3StkMem ks' s kBuf w0 w1 := by
    rcases hM₀ with ⟨p, m0, m1, m2, r0, r1, j, t, rest⟩
    exact ⟨p, m0, m1, m2, r0, r1, j, t, by rw [hdm']; exact rest⟩
  exact ⟨c', sh', hE, ⟨ks', s, kBuf, w0, w1, hR, hdm' ▸ hloc₀, hpc', hsp', hM'⟩,
    hf', hev', c3StkMem_imem hR hM'⟩

/-- **Wave 2 (`0x097a .. 0x0986`):** pops `[w0, w1]` from `x19` (`FIFO3`). -/
public theorem c3_wave2_popW01 {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {w0 w1 : BitVec 32} {rest3 : List (BitVec 32)}
    (hst : C3AtPopW01 core₀ shared₀)
    (hf3 : (shared₀.fifos.get 3).entries = w0 :: w1 :: rest3) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c3Wave2Trace.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [.fifoPop 3 w0, .fifoPop 3 w1] c3Wave2Trace) ∧
      C3AtPopRawK core' shared' w0 w1 [] ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  rcases hst with ⟨ks₀, s, kBuf, w0Old, w1Old, hR₀, hloc₀, hpc₀, hsp₀,
    ⟨pad3, m0, m1, m2, r0, r1, j, top, hp3L, hsL, hkL, hdm₀⟩⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', ha0', ha2', hf3', hfo', hev', _, hdom', _⟩ :=
    c3Wave2_popW01_io (w0Old := w0Old) (w1Old := w1Old) hR₀ hloc₀ hpc₀ hsp₀ (by ecancel) hf3
  have hM' : C3StkMem ks' s kBuf w0 w1 :=
    ⟨pad3, m0, m1, m2, r0, r1, j, top, hp3L, hsL, hkL, by ecancel⟩
  exact ⟨c', sh', hE,
    ⟨by decide, ks', s, kBuf, hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp',
      by simpa using ha0', ha2', rfl, hM'⟩,
    hf3', hfo', hev', c3StkMem_imem hR hM'⟩

/-- **Wave 3 (`0x0986`, resumable `1 ≤ k ≤ 8 - popped.length`):** pops `k` words of `rawK ← x19`.
When `popped.length + vs.length = 8`, transitions directly to `C3AtComb` (`0x0990`). -/
public theorem c3_wave3_popRawKChunk {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {w0 w1 : BitVec 32} {popped vs rest3 : List (BitVec 32)}
    (hst : C3AtPopRawK core₀ shared₀ w0 w1 popped)
    (hne : vs ≠ []) (hle : popped.length + vs.length ≤ 8)
    (hf3 : (shared₀.fifos.get 3).entries = vs ++ rest3) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (c3Wave3Trace vs.length).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' (vs.map (.fifoPop 3))
          (c3Wave3Trace vs.length)) ∧
      (popped.length + vs.length < 8 → C3AtPopRawK core' shared' w0 w1 (popped ++ vs)) ∧
      (popped.length + vs.length = 8 → C3AtComb core' shared' w0 w1 (popped ++ vs)) ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  rcases hst with ⟨hpL, ks₀, s, kBuf, hR₀, hloc₀, hpc₀, hsp₀, ha0₀, ha2₀, hTake,
    ⟨pad3, m0, m1, m2, r0, r1, j, top, hp3L, hsL, hkL, hdm₀⟩⟩
  let ptr := c3Sp + 256#32 + bv32 (4 * popped.length)
  have hAl : Kraken.RISCV.isAligned .W32 ptr = true :=
    isAligned_w32_add (isAligned_w32_add c3Sp_aligned 256 (by decide)) (4 * popped.length)
      (by omega)
  have hSp : WordsAt (c3Sp + 256#32) kBuf = WordsAt (c3Sp + 256#32) popped ⋆
      WordsAt ptr ((kBuf.drop popped.length).take vs.length) ⋆
      WordsAt (ptr + bv32 (4 * vs.length)) (kBuf.drop (popped.length + vs.length)) := by
    rw [wordsAt_split_c3 (c3Sp + 256#32) popped.length kBuf (by omega) (by omega), hTake,
      wordsAt_split_c3 ptr vs.length (kBuf.drop popped.length) (by simp [hkL]; omega)
        (by simp [hkL]; omega), List.drop_drop]
    ac_rfl
  rw [hSp] at hdm₀
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', hf3', hfo', hev', _, hdom', _⟩ :=
    c3Wave3_popRawKChunk_io (rem := 8 - popped.length) (ptr := ptr)
      (olds := (kBuf.drop popped.length).take vs.length) (vs := vs)
      hR₀ hloc₀ hpc₀ hAl hne (by simp [hkL]; omega) (by omega) (by omega) ha0₀ ha2₀ hsp₀
      (by ecancel) hf3
  have hloc' := bioLocalSramDom_of_iff hloc₀ hdom'
  let kBuf' := popped ++ vs ++ kBuf.drop (popped.length + vs.length)
  have hk'L : kBuf'.length = 8 := by
    simp [kBuf', hkL]
    omega
  have hPtr' : ptr + bv32 (4 * vs.length) = c3Sp + 256#32 + bv32 (4 * (popped ++ vs).length) := by
    dsimp only [ptr]
    rw [BitVec.add_assoc, List.length_append, Nat.mul_add, BitVec.ofNat_add]
  have hRejoin : WordsAt (c3Sp + 256#32) kBuf' = WordsAt (c3Sp + 256#32) popped ⋆ WordsAt ptr vs ⋆
      WordsAt (ptr + bv32 (4 * vs.length)) (kBuf.drop (popped.length + vs.length)) := by
    dsimp only [kBuf']
    rw [wordsAt_append (c3Sp + 256#32) (popped ++ vs) _ (by simp [hkL]; omega),
      wordsAt_append (c3Sp + 256#32) popped vs (by omega), ← hPtr']
  have hM' : C3StkMem ks' s kBuf' w0 w1 :=
    ⟨pad3, m0, m1, m2, r0, r1, j, top, hp3L, hsL, hk'L, by rw [hRejoin]; ecancel⟩
  refine ⟨c', sh', hE, ?_, ?_, hf3', hfo', hev', c3StkMem_imem hR hM'⟩
  · intro hlt
    rw [beq_false_of_ne (by omega : 8 - popped.length ≠ vs.length),
      ite_eq_right Bool.false_ne_true] at hpc'
    exact ⟨by simp; omega, ks', s, kBuf', hR, hloc', hpc', hsp', by rw [ha0', hPtr'],
      by rw [ha2', List.length_append]; congr 1; omega, List.take_left' rfl, hM'⟩
  · intro heq8
    rw [beq_iff_eq.mpr (by omega : 8 - popped.length = vs.length), ite_eq_left rfl] at hpc'
    have hEqK : kBuf' = popped ++ vs := by
      dsimp only [kBuf']
      rw [List.drop_eq_nil_iff.mpr (by omega), List.append_nil]
    rw [hEqK] at hM'
    exact ⟨by simp; omega, ks', s, hR, hloc', hpc', hsp', hM'⟩

/-- **Wave 4 (`0x0990 .. 0x09fa`, Phase 1 Comb):** runs `COMB_RUN_4C` (using private `FIFO3` empty
before and after) and computes Montgomery XYZZ `Q3 = c3CombOutPt w0 w1`. -/
public theorem c3_wave4_comb {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {w0 w1 : BitVec 32} {rawK : List (BitVec 32)}
    (hst : C3AtComb core₀ shared₀ w0 w1 rawK)
    (hf3 : (shared₀.fifos.get 3).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (q3Words : List (BitVec 32))
      (u : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c3Wave4Trace.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [.fifoPush 3 u, .fifoPop 3 u] c3Wave4Trace) ∧
      C3AtEv2 core' shared' w0 w1 rawK q3Words ∧
      (shared'.fifos.get 3).entries = [] ∧
      (∀ f : FifoId, f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  rcases hst with ⟨hkL, ks₀, s, hR₀, hloc₀, hpc₀, hsp₀,
    ⟨pad3, m0, m1, m2, r0, r1, j, top, hp3L, hsL, _, hdm₀⟩⟩
  have hRoComb : Core3Rodata =
      HalfwordsAt ((c23BcDblOff 3).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
      HalfwordsAt ((c23BcMmaddOff 3).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆
      CombTableAt 0x0ab0#32 (c23TblLo 3) ⋆ CombTableAt 0x0cb0#32 (c23TblHi 3) ⋆
      (HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords ⋆ WordsAt 0x0a90#32 constNWords) := by
    rw [show (c23BcDblOff 3).toBitVec.setWidth 32 + 0x1000#32 = 0x0a4c#32 by decide,
      show (c23BcMmaddOff 3).toBitVec.setWidth 32 + 0x1000#32 = 0x0a72#32 by decide]
    unfold Core3Rodata
    generalize HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords = P
    ac_rfl
  obtain ⟨c', sh', ks', s', r0', r1', m0', m1', m2', u, hE, hR, hpc', hs'L, hX, hY, hZZ, hZZZ,
    hsp', hdm', hf3', hfo', hev', _, hdom', _⟩ :=
    comb4cRun_io (cid := 3) (Or.inr rfl) (sp := c3Sp) (w0 := w0) (w1 := w1)
      (jOld := j) (r0Old := r0) (r1Old := r1) (m0 := m0) (m1 := m1) (m2 := m2)
      (R := HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords ⋆ WordsAt 0x0a90#32 constNWords ⋆
        WordsAt 0x0eb0#32 pad3 ⋆ WordsAt (c3Sp + 256#32) rawK ⋆
        Eq ((UInt32.ofBitVec top).At (c3Sp + 300#32)))
      hR₀ hloc₀ hpc₀ c3Sp_aligned c3SlotNe0 hsL hsp₀
      (by rw [hRoComb] at hdm₀; generalize HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords = P at hdm₀ ⊢
          ecancel) hf3
  have hM' : C3StkMem ks' s' rawK w0 w1 :=
    ⟨pad3, m0', m1', m2', r0', r1', 0xffffffff#32, top, hp3L, hs'L, hkL,
      by rw [hRoComb]; generalize HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords = P at hdm' ⊢
         ecancel⟩
  let q3 := s' 0 ++ s' 1 ++ s' 2 ++ s' 3
  have ht0 : q3.take 8 = s' 0 := by
    simp only [q3, List.append_assoc]
    exact List.take_left' (hs'L 0)
  have ht1 : (q3.drop 8).take 8 = s' 1 := by
    simp only [q3, List.append_assoc]
    rw [List.drop_left' (hs'L 0), List.take_left' (hs'L 1)]
  have ht2 : (q3.drop 16).take 8 = s' 2 := by
    simp only [q3]; rw [List.append_assoc (s' 0 ++ s' 1),
      List.drop_left' (by simp [hs'L 0, hs'L 1]), List.take_left' (hs'L 2)]
  have ht3 : q3.drop 24 = s' 3 := List.drop_left' (by simp [hs'L 0, hs'L 1, hs'L 2])
  exact ⟨c', sh', q3, u, hE,
    ⟨hkL, by simp [q3, hs'L 0, hs'L 1, hs'L 2, hs'L 3],
      by rw [ht0, c3WordsVal_eq_evalWords32]; exact hX,
      by rw [ht1, c3WordsVal_eq_evalWords32]; exact hY,
      by rw [ht2, c3WordsVal_eq_evalWords32]; exact hZZ,
      by rw [ht3, c3WordsVal_eq_evalWords32]; exact hZZZ,
      ks', s', hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp', rfl, hM'⟩,
    hf3', hfo', hev', c3StkMem_imem hR hM'⟩

/-- **Wave 5 (`0x09fa .. 0x0a04`):** waits & clears `ev2`, prepares 32-word `Q3 → x18` push loop. -/
public theorem c3_wave5_waitEv2 {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {w0 w1 : BitVec 32} {rawK q3 : List (BitVec 32)}
    (hst : C3AtEv2 core₀ shared₀ w0 w1 rawK q3)
    (hready : (4#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c3Wave5Trace.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared'
          [.evWait 4#32 shared₀.aggregatedEvents, .evClr ((4#32).extractLsb' 0 24)] c3Wave5Trace) ∧
      C3AtPushQ3 core' shared' rawK q3 0 ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~((4#32).extractLsb' 0 24) ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  rcases hst with ⟨hkL, hq3L, _, _, _, _, ks₀, s, hR₀, hloc₀, hpc₀, hsp₀, hq3Eq, hM₀⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', ha0', ha2', hf', hev', _, _⟩ :=
    c3Wave5_waitEv2SetupQ3_io hR₀ hloc₀ hpc₀ hsp₀ hready
  have hM' : C3StkMem ks' s rawK w0 w1 := by
    rcases hM₀ with ⟨p, m0, m1, m2, r0, r1, j, t, rest⟩
    exact ⟨p, m0, m1, m2, r0, r1, j, t, by rw [hdm']; exact rest⟩
  exact ⟨c', sh', hE,
    ⟨hkL, hq3L, by decide, ks', s, w0, w1, hR, hdm' ▸ hloc₀, hpc', hsp',
      by simpa using ha0', ha2', hq3Eq, hM'⟩,
    hf', hev', c3StkMem_imem hR hM'⟩

/-- **Wave 6 (`0x0a04`, resumable `1 ≤ k ≤ 32 - sent`, depth-8 FIFO safe!):**
pushes `k` words of `Q3` (`(q3.drop sent).take k`) to `x18` (`FIFO2`). Call 4× with `k = 8`. -/
public theorem c3_wave6_pushQ3Chunk {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {rawK q3 es2 : List (BitVec 32)} {sent k : Nat}
    (hst : C3AtPushQ3 core₀ shared₀ rawK q3 sent)
    (hk1 : 1 ≤ k) (hkle : sent + k ≤ 32)
    (hf2 : (shared₀.fifos.get 2).entries = es2) (hcap : es2.length + k ≤ 8) :
    let chunk := (q3.drop sent).take k
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (c3Wave6Trace k).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' (chunk.map (.fifoPush 2)) (c3Wave6Trace k)) ∧
      C3AtPushQ3 core' shared' rawK q3 (sent + k) ∧
      (shared'.fifos.get 2).entries = es2 ++ chunk ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  intro chunk
  rcases hst with ⟨hkL, hq3L, hsentLe, ks₀, s, w0, w1, hR₀, hloc₀, hpc₀, hsp₀, ha0₀, ha2₀, hq3Eq,
    ⟨pad3, m0, m1, m2, r0, r1, j, top, hp3L, hsL, _, hdm₀⟩⟩
  rw [beq_false_of_ne (by omega : sent ≠ 32), ite_eq_right Bool.false_ne_true] at hpc₀
  have hchL : chunk.length = k := by
    simp [chunk, hq3L]
    omega
  let ptr := c3Sp + bv32 (4 * sent)
  have hq3Sp : Slots8 c3Sp s = WordsAt c3Sp (q3.take sent) ⋆ WordsAt ptr chunk ⋆
      WordsAt (ptr + bv32 (4 * k)) (q3.drop (sent + k)) ⋆
      WordsAt (c3Sp + 128#32) (s 4 ++ s 5 ++ s 6 ++ s 7) := by
    rw [wordsAt_slots8_eq c3Sp s hsL, ← hq3Eq,
      wordsAt_split_c3 c3Sp sent q3 (by omega) (by omega),
      wordsAt_split_c3 ptr k (q3.drop sent) (by simp [hq3L]; omega) (by simp [hq3L]; omega),
      List.drop_drop]
    ac_rfl
  rw [hq3Sp] at hdm₀
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', hf2', hfo', hev', _, _⟩ :=
    c3Wave6_pushQ3Chunk_io (rem := 32 - sent) (ptr := ptr) (ws := chunk) (es2 := es2)
      hR₀ hloc₀ hpc₀ (isAligned_w32_add c3Sp_aligned (4 * sent) (by omega))
      (by intro h; rw [h] at hchL; simp at hchL; omega) (by omega) (by omega) (by omega)
      ha0₀ ha2₀ hsp₀ (by ecancel) hf2
  have hM' : C3StkMem ks' s rawK w0 w1 :=
    ⟨pad3, m0, m1, m2, r0, r1, j, top, hp3L, hsL, hkL, by rw [hdm', hq3Sp]; exact hdm₀⟩
  have hpcEq : (if (32 - sent == chunk.length) = true then 2 * 1287 else 2 * 1282) =
      (if (sent + k == 32) = true then 2 * 1287 else 2 * 1282) := by
    rw [hchL]
    by_cases h : sent + k = 32
    · rw [beq_iff_eq.mpr (by omega), beq_iff_eq.mpr h]
    · rw [beq_false_of_ne (by omega), beq_false_of_ne h]
  exact ⟨c', sh', by rw [hchL] at hE; exact hE,
    ⟨hkL, hq3L, hkle, ks', s, w0, w1, hR, hdm' ▸ hloc₀, by rw [hpc', hpcEq], hsp',
      by rw [ha0', hchL]; dsimp only [ptr]; rw [BitVec.add_assoc,
        ← BitVec.ofNat_add]; congr 2; omega,
      by rw [ha2', hchL]; congr 1; omega, hq3Eq, hM'⟩,
    hf2', hfo', hev', c3StkMem_imem hR hM'⟩

/-- **Wave 7 (`0x0a0e .. 0x0a28 → 0x08b8`, Phase 2 Mod-`N` SafeGCD init):**
initializes Master SafeGCD mod `N` (`bufA = n256`, `bufG = rawK ++ [0]`, `mode = true`, `rem = 20`).
-/
public theorem c3_wave7_phase2Init {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {rawK q3 : List (BitVec 32)}
    (hst : C3AtPushQ3 core₀ shared₀ rawK q3 32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (vw0 : C3FgView),
      (∀ clks : List (BitVec 30), clks.length = c3Wave7Trace.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] c3Wave7Trace) ∧
      C3AtFgLoop core' shared' vw0 1301 ∧
      vw0.bufA = c3ConstNWords ++ [0#32] ∧ vw0.bufG = rawK ++ [0#32] ∧
      vw0.rem = 20 ∧ vw0.mode = true ∧ vw0.delta = 0xffffffff#32 ∧ vw0.ping = false ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  rcases hst with ⟨hkL, _, _, ks₀, s, w0, w1, hR₀, hloc₀, hpc₀, hsp₀, _, _, _,
    ⟨pad3, m0, m1, m2, r0, r1, j, top, hp3L, hsL, _, hdm₀⟩⟩
  simp only [beq_self_eq_true, ↓reduceIte] at hpc₀
  have hRoFocus : Core3Rodata = WordsAt 0x0a90#32 constNWords ⋆
      (HalfwordsAt 0x0a4c#32 (encodeBc bcDblProg) ⋆ HalfwordsAt 0x0a72#32 (encodeBc bcMmaddProg) ⋆
       HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords ⋆ CombTableAt 0x0ab0#32 (c23TblLo 3) ⋆
       CombTableAt 0x0cb0#32 (c23TblHi 3)) := by
    unfold Core3Rodata
    generalize HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords = P
    ac_rfl
  obtain ⟨c', sh', ks', stN0, tail28, hE, hR, hpc', hwf, hA, hG, hrem, hra, hmode, hd, hping,
    ht28L, hdm', hsp', hdom', _⟩ :=
    c3Wave7_phase2Init_io (rawK := rawK) (s := s) (dsRa := m1)
      (R := (HalfwordsAt 0x0a4c#32 (encodeBc bcDblProg) ⋆
        HalfwordsAt 0x0a72#32 (encodeBc bcMmaddProg) ⋆
        HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords ⋆ CombTableAt 0x0ab0#32 (c23TblLo 3) ⋆
        CombTableAt 0x0cb0#32 (c23TblHi 3)) ⋆ WordsAt 0x0eb0#32 pad3 ⋆
        Eq ((UInt32.ofBitVec m0).At (c3Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m2).At (c3Sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec r0).At (c3Sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1).At (c3Sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec w0).At (c3Sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec w1).At (c3Sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec j).At (c3Sp + 296#32)) ⋆ Eq ((UInt32.ofBitVec top).At (c3Sp + 300#32)))
      hR₀ hloc₀ hpc₀ hsp₀ hkL hsL
      (by rw [hRoFocus] at hdm₀; generalize HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords = P at hdm₀ ⊢
          ecancel)
  have ⟨hf', hev', _⟩ := coreIoExec_comm_nil hE
  have hStEq : stN0.toView.toFg (bv32 (2 * 1301)) stN0.dsRa = stN0 := by
    cases stN0
    dsimp only [FgState.toView, C3FgView.toFg] at hra ⊢
    rw [hra]
  have hdm'' : ∃ Rrest, ks'.data.dmem =⋆
      FgFrame c3Sp (stN0.toView.toFg (bv32 (2 * 1301)) stN0.dsRa) ⋆ Core3Rodata ⋆ Rrest := by
    rw [hStEq, hRoFocus]
    generalize HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords = P at hdm' ⊢
    exact ⟨_, by ecancel⟩
  obtain ⟨Rrest, hdmR⟩ := hdm''
  exact ⟨c', sh', stN0.toView, hE,
    ⟨hwf.1, hwf.2.1, hwf.2.2, by simp [FgState.toView, hrem], by simp [FgState.toView, hrem],
      ks', stN0.dsRa, Rrest, hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp', hdmR⟩,
    hA, hG, hrem, hmode, hd, hping, hf', hev', c3_imem hR (by ecancel)⟩

/-- **Waves 8a..8s / 12a..12s (`fg_worker` non-last round, `2 ≤ vw.rem ≤ 20`, depth-8 safe):**
executes 1 round of master (`mode = true`, pushes 4w → `FIFO1`) or worker (`mode = false`,
pops 4w ← `FIFO3`, pushes 2w → `FIFO1`) and loops cleanly back to `C3AtFgLoop`. -/
public theorem c3_wave_fgRound {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {vw : C3FgView} {retPc : Nat} {in4 : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32}
    {es1 rest3 : List (BitVec 32)}
    (hst : C3AtFgLoop core₀ shared₀ vw retPc) (hrem2 : 2 ≤ vw.rem)
    (hf1 : (shared₀.fifos.get 1).entries = es1)
    (hcap1 : es1.length + (if vw.mode then 4 else 2) ≤ 8)
    (hpop3 : vw.mode = false →
      (shared₀.fifos.get 3).entries = [in4.1, in4.2.1, in4.2.2.1, in4.2.2.2] ++ rest3) :
    let res := c3FgRoundSpec vw in4
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (c3FgRoundTrace vw.mode (vw.rem - 1)).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' res.2 (c3FgRoundTrace vw.mode (vw.rem - 1))) ∧
      C3AtFgLoop core' shared' res.1 retPc ∧
      (vw.mode = true →
        (shared'.fifos.get 1).entries = es1 ++ [res.1.u, res.1.v, res.1.q, res.1.r]) ∧
      (vw.mode = false → (shared'.fifos.get 3).entries = rest3 ∧
        (shared'.fifos.get 1).entries.length = es1.length + 2) ∧
      (∀ f : FifoId, f ≠ 1 → (vw.mode = true ∨ f ≠ 3) → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  intro res
  rcases hst with ⟨hA9, hG9, hB9, _, hrem20, ks₀, dsRa, Rrest, hR₀, hloc₀, hpc₀, hsp₀, hdm₀⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', hf1', hf3', hfo', hev', _, hdom', _⟩ :=
    fgWorkerRound_io (sp := c3Sp) (st := vw.toFg (bv32 (2 * retPc)) dsRa)
      (uIn := in4.1) (vIn := in4.2.1) (qIn := in4.2.2.1) (rIn := in4.2.2.2)
      (es1 := es1) (rest3 := rest3) (R := Core3Rodata ⋆ Rrest)
      hR₀ hloc₀ hpc₀ c3Sp_aligned ⟨hA9, hG9, hB9⟩ hrem2 hrem20 hsp₀
      (by ecancel) hf1 hcap1 hpop3
  have hStepEq :=
    fgRoundStep_view_spec vw (bv32 (2 * retPc)) dsRa in4 hA9 hG9 hB9 hrem2 hrem20
  have hFgRe : (fgRoundStep (vw.toFg (bv32 (2 * retPc)) dsRa) in4).1 =
      res.1.toFg (bv32 (2 * retPc))
        (fgRoundStep (vw.toFg (bv32 (2 * retPc)) dsRa) in4).1.dsRa := by
    have h := (fgState_toView_toFg (fgRoundStep (vw.toFg (bv32 (2 * retPc)) dsRa) in4).1).symm
    rwa [hStepEq.1, hStepEq.2.2.1] at h
  rw [hFgRe] at hdm'
  have hRemEq : res.1.rem = vw.rem - 1 := by
    rw [← hStepEq.1]
    exact hStepEq.2.2.2.2
  exact ⟨c', sh', by rw [← hStepEq.2.1]; exact hE,
    ⟨by rw [← hStepEq.1]; exact hStepEq.2.2.2.1.1,
     by rw [← hStepEq.1]; exact hStepEq.2.2.2.1.2.1,
     by rw [← hStepEq.1]; exact hStepEq.2.2.2.1.2.2,
     by omega, by omega,
     ks', _, Rrest, hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp', by ecancel⟩,
    fun hm => by rw [hf1', ← hStepEq.1]; simp [hm, C3FgView.toFg, FgState.toView],
    fun hm => ⟨hf3' hm, by rw [hf1']; simp [hm, C3FgView.toFg]⟩, hfo', hev',
    c3_imem hR (by ecancel)⟩

/-- **Wave 8t (`fg_worker` final round in Phase 2, `vw.rem = 1`, `retPc = 1301`):**
runs final 3-limb update, pushes top sign word → `FIFO1`, and returns to `C3AtPhase3Init`
(`0x0a2a`). -/
public theorem c3_wave8t_phase2Last {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {vw : C3FgView} {in4 : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32}
    {es1 rest3 : List (BitVec 32)}
    (hst : C3AtFgLoop core₀ shared₀ vw 1301) (hrem1 : vw.rem = 1)
    (hf1 : (shared₀.fifos.get 1).entries = es1)
    (hcap1 : es1.length + (if vw.mode then 5 else 1) ≤ 8)
    (hpop3 : vw.mode = false →
      (shared₀.fifos.get 3).entries = [in4.1, in4.2.1, in4.2.2.1, in4.2.2.2] ++ rest3) :
    let res := c3FgLastSpec vw in4
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (c3FgLastTrace vw.mode).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' res.2.1 (c3FgLastTrace vw.mode)) ∧
      C3AtPhase3Init core' shared' res.1 ∧
      (shared'.fifos.get 1).entries =
        (if vw.mode then es1 ++ [res.1.u, res.1.v, res.1.q, res.1.r, res.2.2] else es1 ++
          [res.2.2]) ∧
      (vw.mode = false → (shared'.fifos.get 3).entries = rest3) ∧
      (∀ f : FifoId, f ≠ 1 → (vw.mode = true ∨ f ≠ 3) → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  intro res
  rcases hst with ⟨hA9, hG9, hB9, _, _, ks₀, dsRa, Rrest, hR₀, hloc₀, hpc₀, hsp₀, hdm₀⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', _, hf1', hf3', hfo', hev', _, hdom', _⟩ :=
    fgWorkerLast_io (sp := c3Sp) (st := vw.toFg (bv32 (2 * 1301)) dsRa)
      (uIn := in4.1) (vIn := in4.2.1) (qIn := in4.2.2.1) (rIn := in4.2.2.2)
      (es1 := es1) (rest3 := rest3) (R := Core3Rodata ⋆ Rrest)
      hR₀ hloc₀ hpc₀ c3Sp_aligned (by dsimp [C3FgView.toFg]) ⟨hA9, hG9, hB9⟩ hrem1 hsp₀
      (by ecancel) hf1 hcap1 hpop3
  have hLastEq := fgLastStep_view_spec vw (bv32 (2 * 1301)) dsRa in4 hA9 hG9 hB9
  have hFgRe : (fgLastStep (vw.toFg (bv32 (2 * 1301)) dsRa) in4).1 =
      res.1.toFg (fgLastStep (vw.toFg (bv32 (2 * 1301)) dsRa) in4).1.ra
                 (fgLastStep (vw.toFg (bv32 (2 * 1301)) dsRa) in4).1.dsRa := by
    have h := (fgState_toView_toFg (fgLastStep (vw.toFg (bv32 (2 * 1301)) dsRa) in4).1).symm
    rwa [hLastEq.1] at h
  rw [hFgRe] at hdm'
  exact ⟨c', sh', by rw [← hLastEq.2.1]; exact hE,
    ⟨by rw [← hLastEq.1]; exact hLastEq.2.2.2.1,
     by rw [← hLastEq.1]; exact hLastEq.2.2.2.2.1,
     by rw [← hLastEq.1]; exact hLastEq.2.2.2.2.2,
     ks', _, _, Rrest, hR, bioLocalSramDom_of_iff hloc₀ hdom',
     by rw [hpc']; dsimp only [C3FgView.toFg]; decide, hsp', by ecancel⟩,
    by rw [hf1', ← hLastEq.1, ← hLastEq.2.2.1]; rfl, hf3', hfo', hev',
    c3_imem hR (by ecancel)⟩

/-- **Wave 9 (`0x0a2a .. 0x0a36`, Phase 3 Mod-`P` init + `ev3` wait):**
initializes `bufA := p256Words9`, waits & clears `ev3`, ready to pop 8w `ZZ ← x16`. -/
public theorem c3_wave9_phase3Init {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {vw : C3FgView}
    (hst : C3AtPhase3Init core₀ shared₀ vw)
    (hready : (8#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c3Wave9Trace.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared'
          [.evWait 8#32 shared₀.aggregatedEvents, .evClr ((8#32).extractLsb' 0 24)] c3Wave9Trace) ∧
      C3AtPopZZ core' shared' { vw with bufA := c3P256Words9 } [] ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~((8#32).extractLsb' 0 24) ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  rcases hst with ⟨hA9, hG9, hB9, ks₀, ra, dsRa, Rrest, hR₀, hloc₀, hpc₀, hsp₀, hdm₀⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', ha0', ha2', hf', hev', _, hdom', _⟩ :=
    c3Wave9_phase3InitWaitEv3_io (st := vw.toFg ra dsRa) (R := Core3Rodata ⋆ Rrest)
      hR₀ hloc₀ hpc₀ hsp₀ ⟨hA9, hG9, hB9⟩ (by ecancel) hready
  have hgSplit : WordsAt (c3Sp + 36#32) vw.bufG = WordsAt (c3Sp + 36#32) (vw.bufG.take 8) ⋆
      Eq ((UInt32.ofBitVec (vw.bufG.getD 8 0#32)).At (c3Sp + 68#32)) := by
    rw [wordsAt_split_c3 (c3Sp + 36#32) 8 vw.bufG (by omega) (by omega)]
    have hdrop : vw.bufG.drop 8 = [vw.bufG.getD 8 0#32] := by
      have hL1 : (vw.bufG.drop 8).length = 1 := by simp [hG9]
      match hd : vw.bufG.drop 8, hL1 with
      | [x], _ =>
        have hget : vw.bufG[8]'(by omega) = x := by
          have := congrArg (fun l => l[0]?) hd
          simp [List.getElem?_drop,
            List.getElem?_eq_getElem (by omega : 8 < vw.bufG.length)] at this
          exact this
        simp [List.getD, List.getElem?_eq_getElem (by omega : 8 < vw.bufG.length), hget]
    rw [hdrop, show c3Sp + 36#32 + bv32 (4 * 8) = c3Sp + 68#32 by decide,
      wordsAt_eq_words32ToBytes _ [_] (by simp)]
    simp only [words32ToBytes, List.append_nil, u32ToLEBytes_eq_toBytes]
    rfl
  have hNil : WordsAt (c3Sp + 36#32) [] ⋆
      WordsAt (c3Sp + 36#32 + bv32 (4 * ([] : List (BitVec 32)).length)) (vw.bufG.take 8) =
      WordsAt (c3Sp + 36#32) (vw.bufG.take 8) :=
    (wordsAt_append (c3Sp + 36#32) [] (vw.bufG.take 8) (by simp [hG9])).symm
  refine ⟨c', sh', hE,
    ⟨rfl, hG9, hB9, by decide, ks', ra, dsRa, vw.bufG.getD 8 0#32, vw.bufG.take 8, Rrest,
      hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp', by simpa using ha0', ha2',
      by simp [hG9], ?_⟩,
    hf', hev', c3_imem hR (by ecancel)⟩
  dsimp only [C3FgView.toFg] at hdm' ⊢
  unfold FgFrame at hdm'
  dsimp only at hdm'
  rw [hgSplit, ← hNil] at hdm'
  rw [show c3P256Words9 = p256Words9 from rfl]
  ecancel

/-- **Wave 10 (`0x0a36`, resumable `1 ≤ k ≤ 8 - popped.length`):** pops `k` words of `ZZ ← x16`. -/
public theorem c3_wave10_popZZChunk {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {vw : C3FgView} {popped vs rest0 : List (BitVec 32)}
    (hst : C3AtPopZZ core₀ shared₀ vw popped)
    (hne : vs ≠ []) (hle : popped.length + vs.length ≤ 8)
    (hf0 : (shared₀.fifos.get 0).entries = vs ++ rest0) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (c3Wave10Trace vs.length).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' (vs.map (.fifoPop 0))
          (c3Wave10Trace vs.length)) ∧
      C3AtPopZZ core' shared' vw (popped ++ vs) ∧
      (shared'.fifos.get 0).entries = rest0 ∧
      (∀ f : FifoId, f ≠ 0 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  rcases hst with ⟨hA9, hG9, hB9, hpL, ks₀, ra, dsRa, g8Old, gRem, Rrest,
    hR₀, hloc₀, hpc₀, hsp₀, ha0₀, ha2₀, hgRemL, hdm₀⟩
  have hvsPos : 0 < vs.length := by cases vs with | nil => exact absurd rfl hne | cons _ _ => simp
  rw [beq_false_of_ne (by omega : popped.length ≠ 8), ite_eq_right Bool.false_ne_true] at hpc₀
  let ptr := c3Sp + 36#32 + bv32 (4 * popped.length)
  have hAl : Kraken.RISCV.isAligned .W32 ptr = true :=
    isAligned_w32_add (isAligned_w32_add c3Sp_aligned 36 (by decide)) (4 * popped.length) (by omega)
  dsimp only at hdm₀
  rw [wordsAt_split_c3 ptr vs.length gRem (by omega) (by omega)] at hdm₀
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', hf0', hfo', hev', _, hdom', _⟩ :=
    c3Wave10_popZZChunk_io (rem := 8 - popped.length) (ptr := ptr)
      (olds := gRem.take vs.length) (vs := vs)
      hR₀ hloc₀ hpc₀ hAl hne (by simp [hgRemL]; omega) (by omega) (by omega) ha0₀ ha2₀ hsp₀
      (by ecancel) hf0
  have hJoinPop : WordsAt (c3Sp + 36#32) (popped ++ vs) =
      WordsAt (c3Sp + 36#32) popped ⋆ WordsAt ptr vs :=
    wordsAt_append (c3Sp + 36#32) popped vs (by omega)
  have hPtr' : ptr + bv32 (4 * vs.length) = c3Sp + 36#32 + bv32 (4 * (popped ++ vs).length) := by
    dsimp only [ptr]
    rw [BitVec.add_assoc, List.length_append, Nat.mul_add, BitVec.ofNat_add]
  have hpcEq : (if (8 - popped.length == vs.length) = true then 2 * 1312 else 2 * 1307) =
      (if ((popped ++ vs).length == 8) = true then 2 * 1312 else 2 * 1307) := by
    rw [List.length_append]
    by_cases h8 : popped.length + vs.length = 8
    · rw [beq_iff_eq.mpr (by omega), beq_iff_eq.mpr h8]
    · rw [beq_false_of_ne (by omega), beq_false_of_ne h8]
  exact ⟨c', sh', hE,
    ⟨hA9, hG9, hB9, by simp; omega, ks', ra, dsRa, g8Old, gRem.drop vs.length, Rrest,
      hR, bioLocalSramDom_of_iff hloc₀ hdom', by rw [hpc', hpcEq], hsp', by rw [ha0', hPtr'],
      by rw [ha2', List.length_append]; congr 1; omega, by simp [hgRemL]; omega,
      by dsimp only; rw [hJoinPop, ← hPtr']; ecancel⟩,
    hf0', hfo', hev', c3_imem hR (by ecancel)⟩

/-- **Wave 11 (`0x0a40 .. 0x0a46 → 0x08b8`, Phase 3 Worker `fg_worker` entry):**
zeros `68(sp)`, pushes `zz.headD 0 → FIFO1`, and enters worker `fg_worker` (`mode = false`, `rem =
20`). -/
public theorem c3_wave11_phase3Prol {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {vw : C3FgView} {zz es1 : List (BitVec 32)}
    (hst : C3AtPopZZ core₀ shared₀ vw zz) (hzzL : zz.length = 8)
    (hf1 : (shared₀.fifos.get 1).entries = es1) (hcap1 : es1.length < 8) :
    let vwP0 : C3FgView :=
      { vw with
        bufG := zz ++ [0#32], rem := 20, mode := false, delta := 0xffffffff#32, ping := false }
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c3Wave11Trace.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [.fifoPush 1 (zz.headD 0#32)] c3Wave11Trace) ∧
      C3AtFgLoop core' shared' vwP0 1316 ∧
      (shared'.fifos.get 1).entries = es1 ++ [zz.headD 0#32] ∧
      (∀ f : FifoId, f ≠ 1 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  intro vwP0
  rcases hst with ⟨hA9, _, hB9, _, ks₀, ra, dsRa, g8Old, gRem, Rrest,
    hR₀, hloc₀, hpc₀, hsp₀, _, _, hgRemL, hdm₀⟩
  rw [hzzL] at hpc₀ hgRemL
  simp only [beq_self_eq_true, ↓reduceIte] at hpc₀
  rw [List.eq_nil_of_length_eq_zero hgRemL] at hdm₀
  have hElim : WordsAt (c3Sp + 36#32) zz ⋆ WordsAt (c3Sp + 36#32 + bv32 (4 * zz.length)) [] =
      WordsAt (c3Sp + 36#32) zz := by
    have h := wordsAt_append (c3Sp + 36#32) zz [] (by simp [hzzL])
    rw [List.append_nil] at h
    exact h.symm
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', hf1', hfo', hev', _, hdom', _⟩ :=
    c3Wave11_phase3Prol_io (st := vw.toFg ra dsRa) (zz := zz) (es1 := es1) (g8Old := g8Old)
      (R := Core3Rodata ⋆ Rrest) hR₀ hloc₀ hpc₀ hsp₀ hzzL hf1 hcap1
      (by dsimp only at hdm₀; rw [← hElim]; ecancel)
  exact ⟨c', sh', hE,
    ⟨hA9, by simp [vwP0, hzzL], hB9, by show 1 ≤ 20; decide, by show 20 ≤ 20; decide,
      ks', dsRa, Rrest, hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp',
      by dsimp only [vwP0, C3FgView.toFg] at hdm' ⊢; ecancel⟩,
    hf1', hfo', hev', c3_imem hR (by ecancel)⟩

/-- **Wave 12t (`fg_worker` final round in Phase 3, `vw.rem = 1`, `retPc = 1316`):**
runs final 3-limb update, pushes top sign word → `FIFO1`, and returns to `.Lc3_done` park
(`0x0a48`). -/
public theorem c3_wave12t_phase3Last {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {vw : C3FgView} {in4 : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32}
    {es1 rest3 : List (BitVec 32)}
    (hst : C3AtFgLoop core₀ shared₀ vw 1316) (hrem1 : vw.rem = 1)
    (hf1 : (shared₀.fifos.get 1).entries = es1)
    (hcap1 : es1.length + (if vw.mode then 5 else 1) ≤ 8)
    (hpop3 : vw.mode = false →
      (shared₀.fifos.get 3).entries = [in4.1, in4.2.1, in4.2.2.1, in4.2.2.2] ++ rest3) :
    let res := c3FgLastSpec vw in4
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (c3FgLastTrace vw.mode).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' res.2.1 (c3FgLastTrace vw.mode)) ∧
      C3AtPark core' shared' ∧
      (shared'.fifos.get 1).entries =
        (if vw.mode then es1 ++ [res.1.u, res.1.v, res.1.q, res.1.r, res.2.2] else es1 ++
          [res.2.2]) ∧
      (vw.mode = false → (shared'.fifos.get 3).entries = rest3) ∧
      (∀ f : FifoId, f ≠ 1 → (vw.mode = true ∨ f ≠ 3) → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  intro res
  rcases hst with ⟨hA9, hG9, hB9, _, _, ks₀, dsRa, Rrest, hR₀, hloc₀, hpc₀, hsp₀, hdm₀⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', _, _, hf1', hf3', hfo', hev', _, hdom', _⟩ :=
    fgWorkerLast_io (sp := c3Sp) (st := vw.toFg (bv32 (2 * 1316)) dsRa)
      (uIn := in4.1) (vIn := in4.2.1) (qIn := in4.2.2.1) (rIn := in4.2.2.2)
      (es1 := es1) (rest3 := rest3) (R := Core3Rodata ⋆ Rrest)
      hR₀ hloc₀ hpc₀ c3Sp_aligned (by dsimp [C3FgView.toFg]) ⟨hA9, hG9, hB9⟩ hrem1 hsp₀
      (by ecancel) hf1 hcap1 hpop3
  have hLastEq := fgLastStep_view_spec vw (bv32 (2 * 1316)) dsRa in4 hA9 hG9 hB9
  exact ⟨c', sh', by rw [← hLastEq.2.1]; exact hE,
    ⟨ks', _, hR, bioLocalSramDom_of_iff hloc₀ hdom',
      by rw [hpc']; dsimp only [C3FgView.toFg]; decide, by ecancel⟩,
    by rw [hf1', ← hLastEq.1, ← hLastEq.2.2.1]; rfl, hf3', hfo', hev',
    c3_imem hR (by ecancel)⟩

/-- **Wave 13 (`0x0a48`, `.Lc3_done` park):** parks idempotently for any `n` cycles. -/
public theorem c3_wave13_park {core₀ : BioCoreState} {shared₀ : BioSharedState}
    (hst : C3AtPark core₀ shared₀) (n : Nat) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (c3Wave13Trace n).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] (c3Wave13Trace n)) ∧
      C3AtPark core' shared' ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  rcases hst with ⟨ks₀, Rrest, hR₀, hloc₀, hpc₀, hdm₀⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', _, hdm', hf', hev', _⟩ :=
    c3Wave13_park_io hR₀ hloc₀ hpc₀ n
  exact ⟨c', sh', fun clks hlen => hE clks (by simpa [c3Wave13Trace] using hlen),
    ⟨ks', Rrest, hR, hdm' ▸ hloc₀, hpc', hdm' ▸ hdm₀⟩, hf', hev', c3_imem hR (hdm' ▸ hdm₀)⟩

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
