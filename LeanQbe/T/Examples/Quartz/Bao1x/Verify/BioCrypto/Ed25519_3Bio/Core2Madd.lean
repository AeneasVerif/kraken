/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core2MaddMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFieldMulTop
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFifoUtil
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core1Comb
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Core 2 Arithmetic, `c2_madd_fg`, W0/W1-W2, & Phase 4 Prep (`Ed25519_3Bio.Core2Madd`)

Zero-Kraken-TCB `CoreIoExec` verification of Core 2's dedicated field & comb kernels
(`ed25519_3core_c2.S`):
1. `fe_dbl_mem_exec` (`0x0008..0x0044`) & `fe_dbl_fifo_exec` (`0x0008..0x0060`): `2 * a mod p25519`
2. `c2_add_prefold7_exec` (`0x04d4..0x04f6`): top-limb prefold helper
3. `c2_madd_fg_exec` (`0x04f8..0x0590`): CT-swapped `F = D - C`, `G = D + C`, FIFO push, `Z = F*G`
4. `c2_w0_add_exec` (`0x05e0..0x0606`): W0 `S0 = pop(X0<-x18) + pop(Y0<-x19)`
5. `c2_w1w2_dbl_add_exec` (`0x0614..0x0672`): W1->W2 fused `F' = 2*Z2 + pop(G'<-x19)` -> `x16`,
  `x19`
6. `c2_phase4_prep_exec` (`0x06ca..0x070c`) & `c2_park_end` (`0x072a`): Phase 4 Z-fold +
  `inv2_590` push
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_getElem imemAgreeOutside imemAgreeOutside_writeWord
   bv32_even_and_not1)

@[expose] public section

/-! ## 1. Pure IO Traces & Secret-Independence of PCs -/

/-- Pure PC offsets of one `fe_dbl` memory-mode iteration (`0x0024..0x003c`). -/
noncomputable def feDblMemIterOffs : List Nat :=
  [0x0024, 0x0026, 0x0028, 0x002a, 0x002c, 0x002e, 0x0030, 0x0034, 0x0036, 0x0038, 0x003a, 0x003c]

/-- Exact IO trace of Core 2's `fe_dbl` in memory mode (`a1 ≠ 0`, `0x0008..0x0044`). -/
noncomputable def feDblMemTrace : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace 0 (
    [0x0008, 0x000a, 0x000c, 0x0010, 0x0012, 0x0016, 0x001a, 0x001c, 0x001e, 0x0020, 0x0022] ++
    feDblMemIterOffs ++ feDblMemIterOffs ++ feDblMemIterOffs ++ feDblMemIterOffs ++
    feDblMemIterOffs ++ feDblMemIterOffs ++ feDblMemIterOffs ++
    [0x003e, 0x0040, 0x0042, 0x0044])

/-- Exact IO trace of one `fe_dbl` FIFO-mode step popping `w` from `FIFO3` (`0x0048..0x005e`). -/
noncomputable def feDblFifoIterTrace (w : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  (BitVec.ofNat 32 0x0048, .fifoPop ⟨3, by decide⟩ w) ::
  pureOffsTrace 0 [0x004a, 0x004c, 0x004e, 0x0050, 0x0052, 0x0054, 0x0058, 0x005a, 0x005c, 0x005e]

/-- Exact IO trace of the 7-iteration `fe_dbl` FIFO-mode loop (`0x0048..0x005e`). -/
noncomputable def feDblFifoLoopTrace : List (BitVec 32) → List (BitVec 32 × BioIoOp)
  | [] => []
  | w :: rest => feDblFifoIterTrace w ++ feDblFifoLoopTrace rest

/-- Exact IO trace of Core 2's `fe_dbl` in FIFO mode (`a1 = 0`, 7-first pop from `FIFO3`). -/
noncomputable def feDblFifoTrace (as : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 0x0008, .pure),
   (BitVec.ofNat 32 0x000e, .fifoPop ⟨3, by decide⟩ (as.getD 7 0#32))] ++
  pureOffsTrace 0 [0x0010, 0x0012, 0x0016, 0x001a, 0x001c, 0x001e, 0x0020] ++
  feDblFifoLoopTrace (as.take 7) ++
  pureOffsTrace 0 [0x0060, 0x003e, 0x0040, 0x0042, 0x0044]

/-- Exact IO trace of `c2_add_prefold7` (`0x04d4..0x04f6`). -/
noncomputable def c2AddPrefold7Trace : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace 0
    [0x04d4, 0x04d8, 0x04dc, 0x04e0, 0x04e2, 0x04e4, 0x04e8, 0x04ea, 0x04ec, 0x04f0,
     0x04f2, 0x04f4, 0x04f6]

/-- Exact IO trace of `.Lfg_push` (`0x0554..0x0568`) pushing `(fVal, gVal)` to `(FIFO2, FIFO3)`. -/
noncomputable def fgPushTrace (fVal gVal : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace 0 [0x0554, 0x0558, 0x055c, 0x055e] ++
  [(BitVec.ofNat 32 0x0560, .fifoPush ⟨2, by decide⟩ fVal),
   (BitVec.ofNat 32 0x0562, .fifoPush ⟨3, by decide⟩ gVal),
   (BitVec.ofNat 32 0x0564, .pure),
   (BitVec.ofNat 32 0x0566, .pure),
   (BitVec.ofNat 32 0x0568, .pure)]

/-- Pure PC offsets of `.Lfg_loop` compute body (`0x0528..0x0550`). -/
noncomputable def fgLoopBodyOffs : List Nat :=
  [0x0528, 0x052a, 0x052c, 0x0530, 0x0534, 0x0538, 0x053c, 0x0540, 0x0544, 0x0546,
   0x0548, 0x054c, 0x054e, 0x0550]

/-- Exact IO trace of the 7-iteration `.Lfg_loop` pushing `(fOut[0..6], gOut[0..6])`. -/
noncomputable def fgLoopTrace : List (BitVec 32) → List (BitVec 32) → List (BitVec 32 × BioIoOp)
  | f :: fs, g :: gs =>
    pureOffsTrace 0 fgLoopBodyOffs ++ fgPushTrace f g ++ fgLoopTrace fs gs
  | _, _ => []

/-- Exact IO trace of `c2_madd_fg` (`0x04f8..0x0590`). -/
noncomputable def c2MaddFgTrace (fOut gOut : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace 0 [0x04f8, 0x04fc, 0x04fe, 0x0500, 0x0502] ++
  c2AddPrefold7Trace ++
  pureOffsTrace 0
    [0x0504, 0x0506, 0x0508, 0x050c, 0x050e, 0x0510, 0x0514, 0x0516, 0x0518,
     0x051c, 0x0520, 0x0524, 0x0526] ++
  fgLoopTrace (fOut.take 7) (gOut.take 7) ++
  pureOffsTrace 0 [0x056c, 0x0570, 0x0574, 0x0578, 0x057a, 0x057c] ++
  fgPushTrace (fOut.getD 7 0#32) (gOut.getD 7 0#32) ++
  [(BitVec.ofNat 32 0x056c, .pure),
   (BitVec.ofNat 32 0x057e, .pure),
   (BitVec.ofNat 32 0x0580, .evSet 1#24),
   (BitVec.ofNat 32 0x0582, .pure),
   (BitVec.ofNat 32 0x0584, .evSet 4#24),
   (BitVec.ofNat 32 0x0586, .pure),
   (BitVec.ofNat 32 0x0588, .pure),
   (BitVec.ofNat 32 0x058a, .pure),
   (BitVec.ofNat 32 0x058c, .pure)] ++
  feMulMemTrace 2 ++
  pureOffsTrace 0 [0x058e, 0x0590]

/-- Exact IO trace of one W0 add-loop iteration (`0x05e6..0x05fe`). -/
noncomputable def c2W0AddIterTrace (x y : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 0x05e6, .fifoPop ⟨2, by decide⟩ x),
   (BitVec.ofNat 32 0x05e8, .fifoPop ⟨3, by decide⟩ y)] ++
  pureOffsTrace 0 [0x05ea, 0x05ec, 0x05f0, 0x05f2, 0x05f4, 0x05f8, 0x05fa, 0x05fc, 0x05fe]

/-- Exact IO trace of the 7-iteration W0 add loop (`0x05e6..0x05fe`). -/
noncomputable def c2W0AddLoopTrace : List (BitVec 32) → List (BitVec 32) →
    List (BitVec 32 × BioIoOp)
  | x :: xs, y :: ys => c2W0AddIterTrace x y ++ c2W0AddLoopTrace xs ys
  | _, _ => []

/-- Exact IO trace of Core 2 W0 `S0 = pop(X0<-x18) + pop(Y0<-x19)` (`0x05e0..0x0606`). -/
noncomputable def c2W0AddTrace (xs ys : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 0x05e0, .fifoPop ⟨2, by decide⟩ (xs.getD 7 0#32)),
   (BitVec.ofNat 32 0x05e2, .fifoPop ⟨3, by decide⟩ (ys.getD 7 0#32)),
   (BitVec.ofNat 32 0x05e4, .pure)] ++
  c2AddPrefold7Trace ++
  c2W0AddLoopTrace (xs.take 7) (ys.take 7) ++
  pureOffsTrace 0 [0x0600, 0x0602, 0x0604, 0x0606]

/-- Exact IO trace of one W1->W2 fused `2*Z2 + G'` iteration (`0x0644..0x0666`). -/
noncomputable def c2W1W2IterTrace (g f : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 0x0644, .pure),
   (BitVec.ofNat 32 0x0646, .fifoPop ⟨3, by decide⟩ g)] ++
  pureOffsTrace 0 [0x0648, 0x064c, 0x064e, 0x0650, 0x0654] ++
  [(BitVec.ofNat 32 0x0656, .fifoPush ⟨0, by decide⟩ f)] ++
  pureOffsTrace 0 [0x0658, 0x065c, 0x065e, 0x0660, 0x0662, 0x0664, 0x0666]

/-- Exact IO trace of the 7-iteration W1->W2 fused loop (`0x0644..0x0666`). -/
noncomputable def c2W1W2LoopTrace : List (BitVec 32) → List (BitVec 32) → List (BitVec 32 × BioIoOp)
  | g :: gs, f :: fs => c2W1W2IterTrace g f ++ c2W1W2LoopTrace gs fs
  | _, _ => []

/-- Exact IO trace of Core 2 W1->W2 fused `F' = 2*Z2 + G'` (`0x0614..0x0672`). -/
noncomputable def c2W1W2DblAddTrace (g f : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 0x0614, .pure),
   (BitVec.ofNat 32 0x0616, .fifoPop ⟨3, by decide⟩ (g.getD 7 0#32))] ++
  pureOffsTrace 0
    [0x0618, 0x061c, 0x061e, 0x0620, 0x0624, 0x0626, 0x0628, 0x062c, 0x0630,
     0x0632, 0x0634, 0x0636, 0x0638, 0x063c, 0x063e, 0x0640, 0x0642] ++
  c2W1W2LoopTrace (g.take 7) (f.take 7) ++
  [(BitVec.ofNat 32 0x0668, .pure),
   (BitVec.ofNat 32 0x066a, .pure),
   (BitVec.ofNat 32 0x066c, .fifoPush ⟨0, by decide⟩ (f.getD 7 0#32)),
   (BitVec.ofNat 32 0x066e, .pure),
   (BitVec.ofNat 32 0x0670, .pure)] ++
  fifoPushCTrace 0x04b0 ⟨3, by decide⟩ f

/-- Exact IO trace of `.Lc2_sg_z` loop pushing folded `Z` limbs to `FIFO1` (`0x06de..0x06ee`). -/
noncomputable def c2SgZLoopTrace : List (BitVec 32) → List (BitVec 32 × BioIoOp)
  | [] => []
  | w :: rest =>
    pureOffsTrace 0 [0x06de, 0x06e0, 0x06e2, 0x06e6] ++
    [(BitVec.ofNat 32 0x06e8, .fifoPush ⟨1, by decide⟩ w),
     (BitVec.ofNat 32 0x06ea, .pure),
     (BitVec.ofNat 32 0x06ec, .pure),
     (BitVec.ofNat 32 0x06ee, .pure)] ++ c2SgZLoopTrace rest

/-- Exact IO trace of `const_inv2_590` push loop to `FIFO0` (`0x06fa..0x0702`). -/
noncomputable def c2Inv2LoopTrace : List (BitVec 32) → List (BitVec 32 × BioIoOp)
  | [] => []
  | w :: rest =>
    [(BitVec.ofNat 32 0x06fa, .pure),
     (BitVec.ofNat 32 0x06fc, .fifoPush ⟨0, by decide⟩ w),
     (BitVec.ofNat 32 0x06fe, .pure),
     (BitVec.ofNat 32 0x0700, .pure),
     (BitVec.ofNat 32 0x0702, .pure)] ++ c2Inv2LoopTrace rest

/-- Exact IO trace of Core 2 Phase 4 preparation (`0x06ca..0x070c`). -/
noncomputable def c2Phase4PrepTrace (zf : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace 0 [0x06ca, 0x06cc, 0x06d0, 0x06d2, 0x06d4, 0x06d6, 0x06d8, 0x06da, 0x06dc] ++
  c2SgZLoopTrace zf ++
  pureOffsTrace 0 [0x06f0, 0x06f4, 0x06f8] ++
  c2Inv2LoopTrace c2ConstInv2Words ++
  pureOffsTrace 0 [0x0704, 0x0706, 0x0708, 0x070a]

theorem feDblFifoTrace_pcs_indep (a₁ a₂ : List (BitVec 32)) (h1 : a₁.length = 8)
    (h2 : a₂.length = 8) :
    (feDblFifoTrace a₁).map Prod.fst = (feDblFifoTrace a₂).map Prod.fst := by
  match a₁, h1, a₂, h2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

theorem c2MaddFgTrace_pcs_indep (f₁ g₁ f₂ g₂ : List (BitVec 32))
    (hf1 : f₁.length = 8) (hg1 : g₁.length = 8) (hf2 : f₂.length = 8) (hg2 : g₂.length = 8) :
    (c2MaddFgTrace f₁ g₁).map Prod.fst = (c2MaddFgTrace f₂ g₂).map Prod.fst := by
  match f₁, hf1, g₁, hg1, f₂, hf2, g₂, hg2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c2MaddFgTrace, List.map_append]
    rfl

theorem c2W0AddTrace_pcs_indep (x₁ y₁ x₂ y₂ : List (BitVec 32))
    (hx1 : x₁.length = 8) (hy1 : y₁.length = 8) (hx2 : x₂.length = 8) (hy2 : y₂.length = 8) :
    (c2W0AddTrace x₁ y₁).map Prod.fst = (c2W0AddTrace x₂ y₂).map Prod.fst := by
  match x₁, hx1, y₁, hy1, x₂, hx2, y₂, hy2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

theorem c2W1W2DblAddTrace_pcs_indep (g₁ f₁ g₂ f₂ : List (BitVec 32))
    (hg1 : g₁.length = 8) (hf1 : f₁.length = 8) (hg2 : g₂.length = 8) (hf2 : f₂.length = 8) :
    (c2W1W2DblAddTrace g₁ f₁).map Prod.fst = (c2W1W2DblAddTrace g₂ f₂).map Prod.fst := by
  match g₁, hg1, f₁, hf1, g₂, hg2, f₂, hf2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

theorem c2Phase4PrepTrace_pcs_indep (z₁ z₂ : List (BitVec 32))
    (h1 : z₁.length = 8) (h2 : z₂.length = 8) :
    (c2Phase4PrepTrace z₁).map Prod.fst = (c2Phase4PrepTrace z₂).map Prod.fst := by
  match z₁, h1, z₂, h2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

end

/-! ## 2. Private Utilities & `fe_dbl` (`0x0008..0x0064`) -/

private theorem bv32_add_const_toNat_c2 {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem readWords_writeWord_outside_c2 (m : Imem) (wAddr base : BitVec 32) (n : Nat)
    (v : BitVec 32)
    (hdisj : ∀ j, j < n →
      wAddr.extractLsb' 2 10 ≠ (base + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) :
    readWords (m.writeWord (wAddr.extractLsb' 2 10) v) base n = readWords m base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readWords]
    have h0 : wAddr.extractLsb' 2 10 ≠ base.extractLsb' 2 10 := by
      have := hdisj 0 (Nat.zero_lt_succ k)
      simpa using this
    rw [WordMem.readWord_writeWord_ne m h0 v]
    congr 1
    apply ih
    intro j hj
    have h := hdisj (j + 1) (Nat.succ_lt_succ hj)
    have hadd : base + 4#32 + BitVec.ofNat 32 (4 * j) = base + BitVec.ofNat 32 (4 * (j + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rwa [hadd]

private theorem isLocal_add4 (p : BitVec 32) (k : Nat)
    (hpAl : p.toNat % 4 = 0) (hpLt : p.toNat + k < 0x1000) (hkAl : k % 4 = 0) :
    isLocalWordAddr (p + (Int64.ofNat k).toBitVec.setWidth 32) := by
  have h4 : (Int64.ofNat k).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  rw [h4]
  have := bv32_add_const_toNat_c2 (a := p) (k := k) (by omega)
  exact ⟨by omega, by omega⟩

private theorem isStack_add4_c2 (p : BitVec 32) (k : Nat)
    (hpLo : coreStackBase 2 ≤ p.toNat) (hpAl : p.toNat % 4 = 0)
    (hpLt : p.toNat + k < 0x1000) (hkAl : k % 4 = 0) :
    isCoreStackAddr 2 (p + (Int64.ofNat k).toBitVec.setWidth 32) := by
  have h4 : (Int64.ofNat k).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  rw [h4]
  have := bv32_add_const_toNat_c2 (a := p) (k := k) (by omega)
  exact ⟨by omega, by omega, by omega⟩

private theorem sshiftRight31_msb_c2 (x : BitVec 32) :
    x.sshiftRight 31 = if x.msb then 0xffffffff#32 else 0#32 := by
  have hx := x.isLt
  have htoInt : (x.sshiftRight 31).toInt = x.toInt / 2 ^ 31 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rfl
  have hmsb : x.msb = decide (2 ^ 31 ≤ x.toNat) := by
    rw [BitVec.msb_eq_toNat]
  rw [hmsb]
  by_cases h : 2 ^ 31 ≤ x.toNat
  · simp only [decide_eq_true h, ↓reduceIte]
    apply BitVec.eq_of_toInt_eq
    rw [htoInt, BitVec.toInt]
    have h2 : ¬ (2 * x.toNat < 2 ^ 32) := by omega
    simp only [h2, ↓reduceIte]
    have : ((x.toNat : Int) - ((2 ^ 32 : Nat) : Int)) / 2 ^ 31 = -1 := by omega
    rw [this]
    decide
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toInt_eq
    rw [htoInt, BitVec.toInt]
    have h2 : 2 * x.toNat < 2 ^ 32 := by omega
    simp only [h2, ↓reduceIte]
    have : (x.toNat : Int) / 2 ^ 31 = 0 := by omega
    rw [this]
    decide

private theorem ctSwap32_eq (a b : BitVec 32) (neg : Bool) :
    let m : BitVec 32 := if neg then 0xffffffff#32 else 0#32
    let d := (a ^^^ b) &&& m
    (a ^^^ d) = (if neg then b else a) ∧ (b ^^^ d) = (if neg then a else b) := by
  cases neg
  · simp [BitVec.and_zero, BitVec.xor_zero]
  · simp only [↓reduceIte]
    have h1 : (a ^^^ b) &&& 0xffffffff#32 = a ^^^ b := by
      have hall : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := by decide
      rw [hall, BitVec.and_allOnes]
    rw [h1]
    constructor <;>
      (apply BitVec.eq_of_getLsbD_eq
       intro i _
       simp only [BitVec.getLsbD_xor]
       cases a.getLsbD i <;> cases b.getLsbD i <;> rfl)

-- Decode certificates for `fe_dbl`
private theorem chk_feDbl_beqz1 : checkBranchAt 2 0x0008 0 .x11 .x0 6 2 = true := by decide +kernel
private theorem dec_feDbl_lw7 :
    decodeSLBlock 2 0x000a 1 = some [(0x000a, .lw .x15 .x11 28, 2)] := by decide +kernel
private theorem chk_feDbl_j10 : checkJalAt 2 0x000c .x0 4 2 = true := by decide +kernel
private theorem dec_feDbl_pop7 :
    decodeSLBlock 2 0x000e 1 = some [(0x000e, .fifoPop .x15 ⟨3, by decide⟩, 2)] := by decide +kernel
private theorem dec_feDbl_pre :
    decodeSLBlock 2 0x0010 6 = some
      [(0x0010, .imm .addi .x9 .x0 19, 2), (0x0012, .imm .srli .x5 .x15 30, 4),
       (0x0016, .bin .mul .x5 .x5 .x9, 4), (0x001a, .imm .slli .x15 .x15 2, 2),
       (0x001c, .imm .srli .x15 .x15 1, 2), (0x001e, .imm .addi .x8 .x0 7, 2)] := by decide +kernel
private theorem chk_feDbl_beqz2 : checkBranchAt 2 0x0020 0 .x11 .x0 40 2 = true := by decide +kernel
private theorem dec_feDbl_nop22 :
    decodeSLBlock 2 0x0022 1 = some [(0x0022, .nop, 2)] := by decide +kernel
private theorem dec_feDbl_memBody :
    decodeSLBlock 2 0x0024 11 = some
      [(0x0024, .lw .x13 .x11 0, 2), (0x0026, .bin .add .x14 .x0 .x13, 2),
       (0x0028, .imm .srli .x14 .x14 31, 2), (0x002a, .imm .slli .x13 .x13 1, 2),
       (0x002c, .bin .add .x13 .x13 .x5, 2), (0x002e, .sw .x13 .x10 0, 2),
       (0x0030, .bin .sltu .x5 .x13 .x5, 4), (0x0034, .bin .add .x5 .x5 .x14, 2),
       (0x0036, .imm .addi .x11 .x11 4, 2), (0x0038, .imm .addi .x10 .x10 4, 2),
       (0x003a, .imm .addi .x8 .x8 (-1), 2)] := by decide +kernel
private theorem chk_feDbl_memBne : checkBranchAt 2 0x003c 1 .x8 .x0 (-24) 2 = true := by
  decide +kernel
private theorem dec_feDbl_epi :
    decodeSLBlock 2 0x003e 3 = some
      [(0x003e, .bin .add .x15 .x15 .x5, 2), (0x0040, .sw .x15 .x10 0, 2),
       (0x0042, .imm .addi .x10 .x10 (-28), 2)] := by decide +kernel
private theorem chk_feDbl_ret : checkRetAt 2 0x0044 = true := by decide +kernel
private theorem dec_feDbl_fifoBody :
    decodeSLBlock 2 0x0048 10 = some
      [(0x0048, .fifoPop .x13 ⟨3, by decide⟩, 2), (0x004a, .bin .add .x14 .x0 .x13, 2),
       (0x004c, .imm .srli .x14 .x14 31, 2), (0x004e, .imm .slli .x13 .x13 1, 2),
       (0x0050, .bin .add .x13 .x13 .x5, 2), (0x0052, .sw .x13 .x10 0, 2),
       (0x0054, .bin .sltu .x5 .x13 .x5, 4), (0x0058, .bin .add .x5 .x5 .x14, 2),
       (0x005a, .imm .addi .x10 .x10 4, 2), (0x005c, .imm .addi .x8 .x8 (-1), 2)] := by
         decide +kernel
private theorem chk_feDbl_fifoBne : checkBranchAt 2 0x005e 1 .x8 .x0 (-22) 2 = true := by
  decide +kernel
private theorem chk_feDbl_j3e : checkJalAt 2 0x0060 .x0 (-34) 2 = true := by decide +kernel

private theorem feDblMemLoop_exec (n : Nat) :
    ∀ (as : List (BitVec 32)) (st : BioCoreState) (im : Imem)
      (dst src cin : BitVec 32),
      1 ≤ n → n ≤ 7 → as.length = n →
      isCoreStackRange 2 dst n → isLocalWordRange src n →
      (dst = src ∨ rangesDisjoint dst (4 * n) src (4 * n)) →
      readWords im src n = as →
      coreImemLoaded 2 im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x0024#32 → st.regs.X5 = cin → st.regs.X8 = BitVec.ofNat 32 n →
      st.regs.X10 = dst → st.regs.X11 = src →
      CoreIoExec (activeCoreId 2) (pureOffsTrace 0 (List.replicate n feDblMemIterOffs).flatten)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          let (ws, cout) := feDblLoop as cin
          readWords m dst n = ws ∧
          imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + n) ∧
          coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x003e#32 ∧ s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X5 = cout ∧ s.regs.X10 = dst + BitVec.ofNat 32 (4 * n) ∧
          s.regs.X15 = st.regs.X15) := by
  induction n with
  | zero =>
    intro _ _ _ _ _ _ hge
    omega
  | succ k ih =>
    intro as st im dst src cin _ hle hlen hdst hsrc hal hrd hld hnt hnp hpc hx5 hx8 hx10 hx11
    cases as with
    | nil => simp at hlen
    | cons a rest =>
    rcases hdst with ⟨hdLo, hdAl, hdLt⟩
    rcases hsrc with ⟨hsAl, hsLt⟩
    have ha0 : im.readWord (src.extractLsb' 2 10) = a := by
      have := congrArg List.head? hrd
      simpa [readWords] using this
    have hrest : readWords im (src + 4#32) k = rest := by
      have := congrArg List.tail hrd
      simpa [readWords] using this
    have hsLoc : isLocalWordAddr (src + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hsAl⟩
    have hdStk : isCoreStackAddr 2 (dst + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨hdLo, by omega, hdAl⟩
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only at hnt hnp hpc hx5 hx8 hx10 hx11
    subst tr
    subst pwb
    subst hpc
    subst r5
    subst r8
    subst r10
    subst r11
    let st0 : BioCoreState :=
      ⟨0x0024#32, ⟨r1, r2, r3, r4, cin, r6, r7, BitVec.ofNat 32 (k + 1), r9, dst, src,
        r12, r13, r14, r15⟩, r26, r27, false, none⟩
    have hBody := coreIoExec_of_slBlock 2 0x0024 11 _ st0 im [] dec_feDbl_memBody
      hld rfl rfl rfl (by
        dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨hsLoc, trivial, trivial, trivial, trivial, hdStk, trivial, trivial,
          trivial, trivial, trivial, trivial⟩)
    dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
      X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hBody
    have hTr : pureOffsTrace 0 (List.replicate (k + 1) feDblMemIterOffs).flatten =
        pureOffsTrace 0 [0x0024, 0x0026, 0x0028, 0x002a, 0x002c, 0x002e, 0x0030, 0x0034, 0x0036,
          0x0038, 0x003a] ++
        ([(0x003c#32, .pure)] ++ pureOffsTrace 0 (List.replicate k feDblMemIterOffs).flatten) := by
      simp only [List.replicate_succ, List.flatten_cons, pureOffsTrace,
        feDblMemIterOffs, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [hTr]
    refine hBody.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    have hs1Vals :
        s1.pc = 0x003c#32 ∧ s1.regs.X1 = r1 ∧ s1.regs.X2 = r2 ∧
        s1.regs.X5 = (feDblStep a cin).2 ∧ s1.regs.X8 = BitVec.ofNat 32 k ∧
        s1.regs.X10 = dst + 4#32 ∧ s1.regs.X11 = src + 4#32 ∧ s1.regs.X15 = r15 ∧
        m1 = im.writeWord (dst.extractLsb' 2 10) (feDblStep a cin).1 := by
      have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
      have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
      have hm1i : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
      have hs31 : (31 : Int64).toBitVec.toNat = 31 := rfl
      have hs1' : (1 : Int64).toBitVec.toNat = 1 := rfl
      have hpc3c : (0x0024#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 +
          4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x003c#32 := by decide
      have hkDec : BitVec.ofNat 32 (k + 1) + (-1#32 : BitVec 32) = BitVec.ofNat 32 k := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]; omega
      rw [hs1, hm1]
      dsimp only
      rw [h0i, h4i, hm1i, hs31, hs1', BitVec.add_zero, BitVec.add_zero, ha0, BitVec.zero_add, hpc3c,
        hkDec]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hBne := coreIoExec_branch 2 0x003c 1 .x8 .x0 (-24) 2 0x0024#32 0x003e#32 s1 m1
      chk_feDbl_memBne (by decide) (by decide) hld1 hnt1 hnp1 hs1Vals.1
    refine hBne.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    subst m2
    have hAgree1 : imemAgreeOutside im m1 (dst.toNat / 4) (dst.toNat / 4 + (k + 1)) := by
      rw [hs1Vals.2.2.2.2.2.2.2.2]
      exact imemAgreeOutside_writeWord
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega)
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega) _
    cases k with
    | zero =>
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
        have hs2Pc : s2.pc = 0x003e#32 := by
          simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1Vals.2.2.2.2.1]
          decide
        exact .nil fun s m ⟨hs, hm⟩ => by
          subst s
          subst m
          dsimp only [feDblLoop]
          have hrd1 : readWords m1 dst 1 = [(feDblStep a cin).1] := by
            simp only [readWords, hs1Vals.2.2.2.2.2.2.2.2, WordMem.readWord_writeWord_same]
          refine ⟨hrd1, hAgree1, hld2, hnt2, hnp2, hs2Pc, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hs2]
            exact hs1Vals.2.1
          · rw [hs2]
            exact hs1Vals.2.2.1
          · rw [hs2]
            exact hs1Vals.2.2.2.1
          · rw [hs2]
            exact hs1Vals.2.2.2.2.2.1
          · rw [hs2]
            exact hs1Vals.2.2.2.2.2.2.2.1
    | succ k' =>
      have hs2Pc : s2.pc = 0x0024#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1Vals.2.2.2.2.1]
        have hne0 : BitVec.ofNat 32 (k' + 1) ≠ 0#32 := by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        simp [bne_iff_ne, hne0]
      have hd4ToNat : (dst + 4#32).toNat = dst.toNat + 4 :=
        bv32_add_const_toNat_c2 (by omega)
      have hs4ToNat : (src + 4#32).toNat = src.toNat + 4 :=
        bv32_add_const_toNat_c2 (by omega)
      have hrdNext : readWords m1 (src + 4#32) (k' + 1) = rest := by
        rw [hs1Vals.2.2.2.2.2.2.2.2, readWords_writeWord_outside_c2 _ _ _ _ _ (fun j hj => by
          intro heq
          have h1 := congrArg BitVec.toNat heq
          have h2 := bv32_add_const_toNat_c2 (a := src + 4#32) (k := 4 * j) (by omega)
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2,
            hs4ToNat] at h1
          rcases hal with rfl | hdisj
          · omega
          · rcases hdisj with hle' | hle' <;> omega)]
        exact hrest
      have halNext : dst + 4#32 = src + 4#32 ∨
          rangesDisjoint (dst + 4#32) (4 * (k' + 1)) (src + 4#32) (4 * (k' + 1)) := by
        rcases hal with rfl | hdisj
        · left
          rfl
        · right
          rcases hdisj with h1 | h2
          · left
            omega
          · right
            omega
      have hRec := ih rest s2 m1 (dst + 4#32) (src + 4#32)
        (feDblStep a cin).2 (by omega) (by omega) (by simpa using hlen)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩ halNext hrdNext hld2 hnt2 hnp2
        hs2Pc (by rw [hs2]; exact hs1Vals.2.2.2.1) (by rw [hs2]; exact hs1Vals.2.2.2.2.1)
        (by rw [hs2]; exact hs1Vals.2.2.2.2.2.1) (by rw [hs2]; exact hs1Vals.2.2.2.2.2.2.1)
      refine hRec.conseq (fun _ _ h => h) fun s m hmPost => ?_
      dsimp only [feDblLoop] at hmPost ⊢
      rcases hl : feDblLoop rest (feDblStep a cin).2 with ⟨ws, cout⟩
      rw [hl] at hmPost
      dsimp only at hmPost
      rcases hmPost with ⟨hrdM, hAgM, hldM, hntM, hnpM, hpcM, hx1M, hx2M, hx5M, hx10M, hx15M⟩
      have hrd0 : m.readWord (dst.extractLsb' 2 10) = (feDblStep a cin).1 := by
        rw [hAgM (dst.extractLsb' 2 10) (Or.inl (by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            hd4ToNat]; omega)),
          hs1Vals.2.2.2.2.2.2.2.2, WordMem.readWord_writeWord_same]
      have hAgAll : imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + (k' + 2)) :=
        fun idx hOut => by
        have hOutM : idx.toNat < (dst + 4#32).toNat / 4 ∨
          (dst + 4#32).toNat / 4 + (k' + 1) ≤ idx.toNat := by
          rw [hd4ToNat]
          omega
        rw [hAgM idx hOutM]
        exact hAgree1 idx hOut
      have hx10Eq : dst + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) = dst +
        BitVec.ofNat 32 (4 * (k' + 2)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hx10Eq] at hx10M
      rw [hs2] at hx1M hx2M hx15M
      dsimp only at hx1M hx2M hx15M
      rw [hs1Vals.2.1] at hx1M
      rw [hs1Vals.2.2.1] at hx2M
      rw [hs1Vals.2.2.2.2.2.2.2.1] at hx15M
      exact ⟨by
          show m.readWord (dst.extractLsb' 2 10) :: readWords m (dst + 4#32) (k' + 1) = _
          rw [hrd0, hrdM],
        hAgAll, hldM, hntM, hnpM, hpcM, hx1M, hx2M, hx5M, hx10M, hx15M⟩

private theorem feDblFifoLoop_exec (n : Nat) :
    ∀ (as : List (BitVec 32)) (st : BioCoreState) (im : Imem)
      (dst cin : BitVec 32),
      1 ≤ n → n ≤ 7 → as.length = n →
      isCoreStackRange 2 dst n →
      coreImemLoaded 2 im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x0048#32 → st.regs.X5 = cin → st.regs.X8 = BitVec.ofNat 32 n →
      st.regs.X10 = dst →
      CoreIoExec (activeCoreId 2) (feDblFifoLoopTrace as)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          let (ws, cout) := feDblLoop as cin
          readWords m dst n = ws ∧
          imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + n) ∧
          coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x0060#32 ∧ s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X5 = cout ∧ s.regs.X10 = dst + BitVec.ofNat 32 (4 * n) ∧
          s.regs.X15 = st.regs.X15) := by
  induction n with
  | zero =>
    intro _ _ _ _ _ hge
    omega
  | succ k ih =>
    intro as st im dst cin _ hle hlen hdst hld hnt hnp hpc hx5 hx8 hx10
    cases as with
    | nil => simp at hlen
    | cons a rest =>
    rcases hdst with ⟨hdLo, hdAl, hdLt⟩
    have hdStk : isCoreStackAddr 2 (dst + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨hdLo, by omega, hdAl⟩
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only at hnt hnp hpc hx5 hx8 hx10
    subst tr
    subst pwb
    subst hpc
    subst r5
    subst r8
    subst r10
    let st0 : BioCoreState :=
      ⟨0x0048#32, ⟨r1, r2, r3, r4, cin, r6, r7, BitVec.ofNat 32 (k + 1), r9, dst, r11,
        r12, r13, r14, r15⟩, r26, r27, false, none⟩
    have hBody := coreIoExec_of_slBlock 2 0x0048 10 _ st0 im [a] dec_feDbl_fifoBody
      hld rfl rfl rfl (by
        dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, hdStk, trivial,
          trivial, trivial, trivial, trivial⟩)
    dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
      X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail] at hBody
    have hTr : feDblFifoLoopTrace (a :: rest) =
        ((0x0048#32, .fifoPop ⟨3, by decide⟩ a) ::
          pureOffsTrace 0 [0x004a, 0x004c, 0x004e, 0x0050, 0x0052, 0x0054, 0x0058, 0x005a,
            0x005c]) ++
        ([(0x005e#32, .pure)] ++ feDblFifoLoopTrace rest) := by
      simp only [feDblFifoLoopTrace, feDblFifoIterTrace, pureOffsTrace, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append]
    rw [hTr]
    refine hBody.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    have hs1Vals :
        s1.pc = 0x005e#32 ∧ s1.regs.X1 = r1 ∧ s1.regs.X2 = r2 ∧
        s1.regs.X5 = (feDblStep a cin).2 ∧ s1.regs.X8 = BitVec.ofNat 32 k ∧
        s1.regs.X10 = dst + 4#32 ∧ s1.regs.X15 = r15 ∧
        m1 = im.writeWord (dst.extractLsb' 2 10) (feDblStep a cin).1 := by
      have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
      have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
      have hm1i : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
      have hs31 : (31 : Int64).toBitVec.toNat = 31 := rfl
      have hs1' : (1 : Int64).toBitVec.toNat = 1 := rfl
      have hpc5e : (0x0048#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 +
          4#32 + 2#32 + 2#32 + 2#32 = 0x005e#32 := by decide
      have hkDec : BitVec.ofNat 32 (k + 1) + (-1#32 : BitVec 32) = BitVec.ofNat 32 k := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]; omega
      rw [hs1, hm1]
      dsimp only
      rw [h0i, h4i, hm1i, hs31, hs1', BitVec.add_zero, BitVec.zero_add, hpc5e, hkDec]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hBne := coreIoExec_branch 2 0x005e 1 .x8 .x0 (-22) 2 0x0048#32 0x0060#32 s1 m1
      chk_feDbl_fifoBne (by decide) (by decide) hld1 hnt1 hnp1 hs1Vals.1
    refine hBne.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    subst m2
    have hAgree1 : imemAgreeOutside im m1 (dst.toNat / 4) (dst.toNat / 4 + (k + 1)) := by
      rw [hs1Vals.2.2.2.2.2.2.2]
      exact imemAgreeOutside_writeWord
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega)
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega) _
    cases k with
    | zero =>
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
        have hs2Pc : s2.pc = 0x0060#32 := by
          simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1Vals.2.2.2.2.1]
          decide
        exact .nil fun s m ⟨hs, hm⟩ => by
          subst s
          subst m
          dsimp only [feDblLoop]
          have hrd1 : readWords m1 dst 1 = [(feDblStep a cin).1] := by
            simp only [readWords, hs1Vals.2.2.2.2.2.2.2, WordMem.readWord_writeWord_same]
          refine ⟨hrd1, hAgree1, hld2, hnt2, hnp2, hs2Pc, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hs2]
            exact hs1Vals.2.1
          · rw [hs2]
            exact hs1Vals.2.2.1
          · rw [hs2]
            exact hs1Vals.2.2.2.1
          · rw [hs2]
            exact hs1Vals.2.2.2.2.2.1
          · rw [hs2]
            exact hs1Vals.2.2.2.2.2.2.1
    | succ k' =>
      have hs2Pc : s2.pc = 0x0048#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1Vals.2.2.2.2.1]
        have hne0 : BitVec.ofNat 32 (k' + 1) ≠ 0#32 := by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        simp [bne_iff_ne, hne0]
      have hd4ToNat : (dst + 4#32).toNat = dst.toNat + 4 :=
        bv32_add_const_toNat_c2 (by omega)
      have hRec := ih rest s2 m1 (dst + 4#32)
        (feDblStep a cin).2 (by omega) (by omega) (by simpa using hlen)
        ⟨by omega, by omega, by omega⟩ hld2 hnt2 hnp2
        hs2Pc (by rw [hs2]; exact hs1Vals.2.2.2.1) (by rw [hs2]; exact hs1Vals.2.2.2.2.1)
        (by rw [hs2]; exact hs1Vals.2.2.2.2.2.1)
      refine hRec.conseq (fun _ _ h => h) fun s m hmPost => ?_
      dsimp only [feDblLoop] at hmPost ⊢
      rcases hl : feDblLoop rest (feDblStep a cin).2 with ⟨ws, cout⟩
      rw [hl] at hmPost
      dsimp only at hmPost
      rcases hmPost with ⟨hrdM, hAgM, hldM, hntM, hnpM, hpcM, hx1M, hx2M, hx5M, hx10M, hx15M⟩
      have hrd0 : m.readWord (dst.extractLsb' 2 10) = (feDblStep a cin).1 := by
        rw [hAgM (dst.extractLsb' 2 10) (Or.inl (by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            hd4ToNat]; omega)),
          hs1Vals.2.2.2.2.2.2.2, WordMem.readWord_writeWord_same]
      have hAgAll : imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + (k' + 2)) :=
        fun idx hOut => by
        have hOutM : idx.toNat < (dst + 4#32).toNat / 4 ∨
          (dst + 4#32).toNat / 4 + (k' + 1) ≤ idx.toNat := by
          rw [hd4ToNat]
          omega
        rw [hAgM idx hOutM]
        exact hAgree1 idx hOut
      have hx10Eq : dst + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) = dst +
        BitVec.ofNat 32 (4 * (k' + 2)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hx10Eq] at hx10M
      rw [hs2] at hx1M hx2M hx15M
      dsimp only at hx1M hx2M hx15M
      rw [hs1Vals.2.1] at hx1M
      rw [hs1Vals.2.2.1] at hx2M
      rw [hs1Vals.2.2.2.2.2.2.1] at hx15M
      exact ⟨by
          show m.readWord (dst.extractLsb' 2 10) :: readWords m (dst + 4#32) (k' + 1) = _
          rw [hrd0, hrdM],
        hAgAll, hldM, hntM, hnpM, hpcM, hx1M, hx2M, hx5M, hx10M, hx15M⟩

private theorem feDblEpi_exec (st : BioCoreState) (im : Imem)
    (dst retPc rem7 c7 : BitVec 32) (lo7 : List (BitVec 32))
    (hdst : isCoreStackRange 2 dst 8) (hloLen : lo7.length = 7)
    (hloRd : readWords im dst 7 = lo7) (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x003e#32) (hx1 : st.regs.X1 = retPc)
    (hx5 : st.regs.X5 = c7) (hx10 : st.regs.X10 = dst + 28#32) (hx15 : st.regs.X15 = rem7) :
    CoreIoExec (activeCoreId 2) (pureOffsTrace 0 [0x003e, 0x0040, 0x0042, 0x0044])
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m dst 8 = lo7 ++ [rem7 + c7] ∧
        imemAgreeOutside im m (dst.toNat / 4 + 7) (dst.toNat / 4 + 8) ∧
        coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X10 = dst) := by
  rcases hdst with ⟨hdLo, hdAl, hdLt⟩
  have hd28 : (dst + 28#32).toNat = dst.toNat + 28 := bv32_add_const_toNat_c2 (by omega)
  have hdStk : isCoreStackAddr 2 (dst + 28#32 + (0 : Int64).toBitVec.setWidth 32) := by
    have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
    rw [h0, BitVec.add_zero]
    exact ⟨by omega, by omega, by omega⟩
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx1 hx5 hx10 hx15
  subst tr
  subst pwb
  subst hpc
  subst r1
  subst r5
  subst r10
  subst r15
  let st0 : BioCoreState :=
    ⟨0x003e#32, ⟨retPc, r2, r3, r4, c7, r6, r7, r8, r9, dst + 28#32, r11, r12, r13, r14, rem7⟩,
     r26, r27, false, none⟩
  have hEpi := coreIoExec_of_slBlock 2 0x003e 3 _ st0 im [] dec_feDbl_epi
    hload rfl rfl rfl (by
      dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨trivial, hdStk, trivial, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hEpi
  have hTr : pureOffsTrace 0 [0x003e, 0x0040, 0x0042, 0x0044] =
      [(0x003e#32, .pure), (0x0040#32, .pure), (0x0042#32, .pure)] ++
      [(0x0044#32, .pure)] := by decide
  rw [hTr]
  refine hEpi.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  have hs1V : s1.pc = 0x0044#32 ∧ s1.regs.X1 = retPc ∧ s1.regs.X2 = r2 ∧ s1.regs.X10 = dst ∧
      m1 = im.writeWord ((dst + 28#32).extractLsb' 2 10) (rem7 + c7) := by
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
    have hm28 : (-28 : Int64).toBitVec.setWidth 32 = (-28#32 : BitVec 32) := by decide
    have hdstBack : dst + 28#32 + (-28#32 : BitVec 32) = dst := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, show (28#32 : BitVec 32).toNat = 28 from rfl,
        show (-28#32 : BitVec 32).toNat = 2 ^ 32 - 28 by decide]; omega
    rw [hs1, hm1]
    dsimp only
    rw [h0i, hm28, BitVec.add_zero, hdstBack]
    exact ⟨by decide, rfl, rfl, rfl, rfl⟩
  have hRet := coreIoExec_ret 2 0x0044 s1 m1 chk_feDbl_ret hld1 hnt1 hnp1 hs1V.1
  refine hRet.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  have hpcRet : s.pc = retPc := by
    rw [hs]
    dsimp only
    rw [hs1V.2.1]
    simpa [BitVec.ofNat_toNat] using bv32_even_and_not1 hretEven retPc.isLt
  have hAg : imemAgreeOutside im m1 (dst.toNat / 4 + 7) (dst.toNat / 4 + 8) := by
    rw [hs1V.2.2.2.2]
    exact imemAgreeOutside_writeWord
      (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, hd28]; omega)
      (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, hd28]; omega) _
  have hrd8 : readWords m1 dst 8 = lo7 ++ [rem7 + c7] := by
    apply List.ext_getElem
    · simp [readWords_length, hloLen]
    · intro k hk1 hk2
      have hk : k < 8 := by
        rw [readWords_length] at hk1
        exact hk1
      rw [readWords_getElem m1 dst 8 k hk (by omega)]
      by_cases h7 : k < 7
      · have hne : (dst + 28#32).extractLsb' 2 10 ≠
          (dst + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 := by
          intro h
          have h1 := congrArg BitVec.toNat h
          have h2 := bv32_add_const_toNat_c2 (a := dst) (k := 4 * k) (by omega)
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hd28,
            h2] at h1
          omega
        have hRd := readWords_getElem im dst 7 k h7 (by omega)
        have hEq : (readWords im dst 7)[k]'(by rw [readWords_length]; omega) = lo7[k]'(by omega) :=
          by
          simp only [hloRd]
        rw [hs1V.2.2.2.2, WordMem.readWord_writeWord_ne im hne, ← hRd, hEq,
          List.getElem_append_left (by omega)]
      · have hk7 : k = 7 := by omega
        subst hk7
        have h28 : BitVec.ofNat 32 (4 * 7) = 28#32 := rfl
        rw [h28, hs1V.2.2.2.2, WordMem.readWord_writeWord_same,
          List.getElem_append_right (by omega)]
        simp [hloLen]
  refine ⟨hrd8, hAg, hld, hnt', hnp', hpcRet, ?_, ?_⟩
  · rw [hs]
    exact hs1V.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.1

@[expose] public section

/-- Full `CoreIoExec` spec for Core 2 `fe_dbl` in memory mode (`a1 ≠ 0`, `0x0008..0x0044`). -/
theorem fe_dbl_mem_exec (st : BioCoreState) (im : Imem)
    (dst src retPc : BitVec 32) (as : List (BitVec 32))
    (haLen : as.length = 8) (hdst : isCoreStackRange 2 dst 8) (hsrc : isLocalWordRange src 8)
    (hsrcNe0 : src ≠ 0#32) (hal : dst = src ∨ rangesDisjoint dst 32 src 32)
    (hrd : readWords im src 8 = as) (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0008#32) (hx1 : st.regs.X1 = retPc)
    (hx10 : st.regs.X10 = dst) (hx11 : st.regs.X11 = src) :
    CoreIoExec (activeCoreId 2) feDblMemTrace
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m dst 8 = feDbl8Words as ∧
        imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + 8) ∧
        coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X10 = dst) := by
  rcases hsrc with ⟨hsAl, hsLt⟩
  rcases hdst with ⟨hdLo, hdAl, hdLt⟩
  have ha7 : im.readWord ((src + 28#32).extractLsb' 2 10) = as.getD 7 0#32 := by
    have h1 := readWords_getElem im src 8 7 (by omega) (by omega)
    have h2 : as.getD 7 0#32 = as[7]'(by omega) := by simp [List.getD, haLen]
    have h3 : (readWords im src 8)[7]'(by rw [readWords_length]; omega) = as[7]'(by omega) := by
      simp only [hrd]
    rw [h2, ← h3, h1]
  have hlo7 : readWords im src 7 = as.take 7 := by
    apply List.ext_getElem
    · simp [readWords_length, haLen]
    · intro k hk1 hk2
      have hk : k < 7 := by
        rw [readWords_length] at hk1
        exact hk1
      have h1 := readWords_getElem im src 8 k (by omega) (by omega)
      have h2 : (readWords im src 8)[k]'(by rw [readWords_length]; omega) = as[k]'(by omega) := by
        simp only [hrd]
      rw [readWords_getElem im src 7 k hk (by omega), ← h1, h2, List.getElem_take]
  have hB1 := coreIoExec_branch 2 0x0008 0 .x11 .x0 6 2 0x000e#32 0x000a#32 st im
    chk_feDbl_beqz1 (by decide) (by decide) hload hnt hnp hpc
  have hTr : feDblMemTrace =
      [(0x0008#32, .pure)] ++
      ([(0x000a#32, .pure)] ++
       ([(0x000c#32, .pure)] ++
        (pureOffsTrace 0 [0x0010, 0x0012, 0x0016, 0x001a, 0x001c, 0x001e] ++
         ([(0x0020#32, .pure)] ++
          ([(0x0022#32, .pure)] ++
           (pureOffsTrace 0 (List.replicate 7 feDblMemIterOffs).flatten ++
            pureOffsTrace 0 [0x003e, 0x0040, 0x0042, 0x0044])))))) := by
    simp only [feDblMemTrace, pureOffsTrace, List.replicate, List.flatten_cons, List.flatten_nil,
      List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.append_assoc]
  rw [hTr]
  refine hB1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hs1Pc : s1.pc = 0x000a#32 := by
    simp only [hs1, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hx11, beq_iff_eq, hsrcNe0]
    decide
  have hLw := coreIoExec_of_slBlock 2 0x000a 1 _ s1 im [] dec_feDbl_lw7
    hld1 hnt1 hnp1 hs1Pc (by
      dsimp only [SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      rw [hs1]; dsimp only; rw [hx11]
      exact ⟨isLocal_add4 src 28 hsAl (by omega) (by decide), trivial⟩)
  dsimp only [evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get,
    BioRegs.set] at hLw
  refine hLw.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hs2V : s2.pc = 0x000c#32 ∧ s2.regs.X15 = as.getD 7 0#32 := by
    have h28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := rfl
    refine ⟨by rw [hs2]; dsimp only; rw [hs1Pc]; decide, ?_⟩
    rw [hs2]
    dsimp only
    rw [hs1]
    dsimp only
    rw [hx11, h28, ha7]
  have hJ := coreIoExec_jal 2 0x000c .x0 4 2 0x000e#32 0x0010#32 s2 im
    chk_feDbl_j10 (by decide) (by decide) hld2 hnt2 hnp2 hs2V.1
  refine hJ.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst m3
  have hs3Regs : s3.pc = 0x0010#32 ∧ s3.regs.X1 = retPc ∧ s3.regs.X2 = st.regs.X2 ∧
      s3.regs.X10 = dst ∧ s3.regs.X11 = src ∧ s3.regs.X15 = as.getD 7 0#32 := by
    refine ⟨by rw [hs3], ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs3]
      dsimp only [X25519_1Bio.setSReg]
      rw [hs2]
      dsimp only
      rw [hs1]
      exact hx1
    · rw [hs3]
      dsimp only [X25519_1Bio.setSReg]
      rw [hs2]
      dsimp only
      rw [hs1]
    · rw [hs3]
      dsimp only [X25519_1Bio.setSReg]
      rw [hs2]
      dsimp only
      rw [hs1]
      exact hx10
    · rw [hs3]
      dsimp only [X25519_1Bio.setSReg]
      rw [hs2]
      dsimp only
      rw [hs1]
      exact hx11
    · rw [hs3]
      dsimp only [X25519_1Bio.setSReg]
      exact hs2V.2
  rcases s3 with ⟨pc3, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr3, pwb3⟩
  dsimp only at hnt3 hnp3 hs3Regs
  rcases hs3Regs with ⟨hpc3, hr1, hr2, hr10, hr11, hr15⟩
  subst tr3
  subst pwb3
  subst hpc3
  subst r1
  subst r10
  subst r11
  subst r15
  let st3 : BioCoreState :=
    ⟨0x0010#32, ⟨retPc, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, r12, r13, r14, as.getD 7 0#32⟩,
     r26, r27, false, none⟩
  have hPre := coreIoExec_of_slBlock 2 0x0010 6 _ st3 im [] dec_feDbl_pre
    hld3 rfl rfl rfl
      (by dsimp only [st3, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
        trivial, trivial, trivial, trivial⟩)
  dsimp only [st3, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPre
  refine hPre.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hs4V : s4.pc = 0x0020#32 ∧ s4.regs.X1 = retPc ∧ s4.regs.X2 = r2 ∧
      s4.regs.X5 = (feDblPre (as.getD 7 0#32)).1 ∧ s4.regs.X8 = 7#32 ∧
      s4.regs.X10 = dst ∧ s4.regs.X11 = src ∧ s4.regs.X15 = (feDblPre (as.getD 7 0#32)).2 := by
    have h19 : (0#32 : BitVec 32) + (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
    have h7 : (0#32 : BitVec 32) + (7 : Int64).toBitVec.setWidth 32 = 7#32 := by decide
    have h30 : (30 : Int64).toBitVec.toNat = 30 := rfl
    have h2' : (2 : Int64).toBitVec.toNat = 2 := rfl
    have h1' : (1 : Int64).toBitVec.toNat = 1 := rfl
    rw [hs4]
    dsimp only [feDblPre]
    rw [h19, h7, h30, h2', h1']
    exact ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hB2 := coreIoExec_branch 2 0x0020 0 .x11 .x0 40 2 0x0048#32 0x0022#32 s4 im
    chk_feDbl_beqz2 (by decide) (by decide) hld4 hnt4 hnp4 hs4V.1
  refine hB2.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  subst m5
  have hs5Pc : s5.pc = 0x0022#32 := by
    simp only [hs5, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs4V.2.2.2.2.2.2.1,
      beq_iff_eq, hsrcNe0]
    decide
  have hNop := coreIoExec_of_slBlock 2 0x0022 1 _ s5 im [] dec_feDbl_nop22
    hld5 hnt5 hnp5 hs5Pc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, X25519_1Bio.setSReg] at hNop
  refine hNop.bind fun s6 m6 ⟨hs6, hm6, hld6, hnt6, hnp6⟩ => ?_
  subst m6
  have hal7 : dst = src ∨ rangesDisjoint dst 28 src 28 := by
    rcases hal with rfl | hdisj
    · left
      rfl
    · right
      rcases hdisj with h1 | h2
      · left
        omega
      · right
        omega
  have hLp := feDblMemLoop_exec 7 (as.take 7) s6 im dst src (feDblPre (as.getD 7 0#32)).1
    (by omega) (by omega) (by simp [haLen]) ⟨hdLo, hdAl, by omega⟩ ⟨hsAl, by omega⟩ hal7 hlo7
    hld6 hnt6 hnp6 (by rw [hs6]; dsimp only; rw [hs5Pc]; decide)
    (by rw [hs6, hs5]; exact hs4V.2.2.2.1) (by rw [hs6, hs5]; exact hs4V.2.2.2.2.1)
    (by rw [hs6, hs5]; exact hs4V.2.2.2.2.2.1) (by rw [hs6, hs5]; exact hs4V.2.2.2.2.2.2.1)
  refine hLp.bind fun s7 m7 hPost7 => ?_
  dsimp only [feDbl8Words]
  rcases hl : feDblLoop (as.take 7) (feDblPre (as.getD 7 0#32)).1 with ⟨lo7, c7⟩
  rw [hl] at hPost7
  dsimp only at hPost7
  rcases hPost7 with ⟨hrd7, hAg7, hld7, hnt7, hnp7, hpc7, hx1_7, hx2_7, hx5_7, hx10_7, hx15_7⟩
  have hlo7Len : lo7.length = 7 := by
    have := congrArg List.length hrd7
    simpa [readWords_length] using this.symm
  rw [hs6, hs5] at hx1_7 hx2_7 hx15_7
  dsimp only at hx1_7 hx2_7 hx15_7
  rw [hs4V.2.1] at hx1_7
  rw [hs4V.2.2.1, hr2] at hx2_7
  rw [hs4V.2.2.2.2.2.2.2] at hx15_7
  have hEpi := feDblEpi_exec s7 m7 dst retPc (feDblPre (as.getD 7 0#32)).2 c7 lo7
    ⟨hdLo, hdAl, hdLt⟩ hlo7Len hrd7 hretEven hld7 hnt7 hnp7 hpc7 hx1_7 hx5_7 hx10_7 hx15_7
  refine hEpi.conseq (fun _ _ h => h) fun s m ⟨hrd8, hAg8, hld8, hnt8, hnp8, hpc8, hx2_8, hx10_8⟩ =>
    ?_
  have hAgAll : imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + 8) := fun idx hOut => by
    rw [hAg8 idx (by omega), hAg7 idx (by omega)]
  rw [hx2_7] at hx2_8
  exact ⟨hrd8, hAgAll, hld8, hnt8, hnp8, hpc8, hx2_8, hx10_8⟩

/-- Full `CoreIoExec` spec for Core 2 `fe_dbl` in FIFO mode (`a1 = 0`, 7-first pop `FIFO3`). -/
theorem fe_dbl_fifo_exec (st : BioCoreState) (im : Imem)
    (dst retPc : BitVec 32) (as : List (BitVec 32))
    (haLen : as.length = 8) (hdst : isCoreStackRange 2 dst 8)
    (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0008#32) (hx1 : st.regs.X1 = retPc)
    (hx10 : st.regs.X10 = dst) (hx11 : st.regs.X11 = 0#32) :
    CoreIoExec (activeCoreId 2) (feDblFifoTrace as)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m dst 8 = feDbl8Words as ∧
        imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + 8) ∧
        coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X10 = dst) := by
  rcases hdst with ⟨hdLo, hdAl, hdLt⟩
  have hB1 := coreIoExec_branch 2 0x0008 0 .x11 .x0 6 2 0x000e#32 0x000a#32 st im
    chk_feDbl_beqz1 (by decide) (by decide) hload hnt hnp hpc
  have hTr : feDblFifoTrace as =
      [(0x0008#32, .pure)] ++
      ([(0x000e#32, .fifoPop ⟨3, by decide⟩ (as.getD 7 0#32))] ++
       (pureOffsTrace 0 [0x0010, 0x0012, 0x0016, 0x001a, 0x001c, 0x001e] ++
        ([(0x0020#32, .pure)] ++
         (feDblFifoLoopTrace (as.take 7) ++
          ([(0x0060#32, .pure)] ++
           pureOffsTrace 0 [0x003e, 0x0040, 0x0042, 0x0044]))))) := by
    simp only [feDblFifoTrace, pureOffsTrace, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
  rw [hTr]
  refine hB1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hs1Pc : s1.pc = 0x000e#32 := by
    simp only [hs1, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hx11]
    decide
  have hPop := coreIoExec_of_slBlock 2 0x000e 1 _ s1 im [as.getD 7 0#32] dec_feDbl_pop7
    hld1 hnt1 hnp1 hs1Pc
      (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨List.cons_ne_nil _ _, trivial⟩)
  dsimp only [evalSLBlock, execMini, X25519_1Bio.setSReg, BioRegs.set, List.headD,
    List.tail] at hPop
  refine hPop.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hs2Regs : s2.pc = 0x0010#32 ∧ s2.regs.X1 = retPc ∧ s2.regs.X2 = st.regs.X2 ∧
      s2.regs.X10 = dst ∧ s2.regs.X11 = 0#32 ∧ s2.regs.X15 = as.getD 7 0#32 := by
    refine ⟨by rw [hs2]; dsimp only; rw [hs1Pc]; decide, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs2]
      dsimp only
      rw [hs1]
      exact hx1
    · rw [hs2]
      dsimp only
      rw [hs1]
    · rw [hs2]
      dsimp only
      rw [hs1]
      exact hx10
    · rw [hs2]
      dsimp only
      rw [hs1]
      exact hx11
    · rw [hs2]
  rcases s2 with ⟨pc2, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr2, pwb2⟩
  dsimp only at hnt2 hnp2 hs2Regs
  rcases hs2Regs with ⟨hpc2, hr1, hr2, hr10, hr11, hr15⟩
  subst tr2
  subst pwb2
  subst hpc2
  subst r1
  subst r10
  subst r11
  subst r15
  let st2 : BioCoreState :=
    ⟨0x0010#32, ⟨retPc, r2, r3, r4, r5, r6, r7, r8, r9, dst, 0#32, r12, r13, r14, as.getD 7 0#32⟩,
     r26, r27, false, none⟩
  have hPre := coreIoExec_of_slBlock 2 0x0010 6 _ st2 im [] dec_feDbl_pre
    hld2 rfl rfl rfl
      (by dsimp only [st2, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
        trivial, trivial, trivial, trivial⟩)
  dsimp only [st2, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPre
  refine hPre.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst m3
  have hs3V : s3.pc = 0x0020#32 ∧ s3.regs.X1 = retPc ∧ s3.regs.X2 = r2 ∧
      s3.regs.X5 = (feDblPre (as.getD 7 0#32)).1 ∧ s3.regs.X8 = 7#32 ∧
      s3.regs.X10 = dst ∧ s3.regs.X11 = 0#32 ∧ s3.regs.X15 = (feDblPre (as.getD 7 0#32)).2 := by
    have h19 : (0#32 : BitVec 32) + (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
    have h7 : (0#32 : BitVec 32) + (7 : Int64).toBitVec.setWidth 32 = 7#32 := by decide
    have h30 : (30 : Int64).toBitVec.toNat = 30 := rfl
    have h2' : (2 : Int64).toBitVec.toNat = 2 := rfl
    have h1' : (1 : Int64).toBitVec.toNat = 1 := rfl
    rw [hs3]
    dsimp only [feDblPre]
    rw [h19, h7, h30, h2', h1']
    exact ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hB2 := coreIoExec_branch 2 0x0020 0 .x11 .x0 40 2 0x0048#32 0x0022#32 s3 im
    chk_feDbl_beqz2 (by decide) (by decide) hld3 hnt3 hnp3 hs3V.1
  refine hB2.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hs4Pc : s4.pc = 0x0048#32 := by
    simp only [hs4, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs3V.2.2.2.2.2.2.1]
    decide
  have hLp := feDblFifoLoop_exec 7 (as.take 7) s4 im dst (feDblPre (as.getD 7 0#32)).1
    (by omega) (by omega) (by simp [haLen]) ⟨hdLo, hdAl, by omega⟩ hld4 hnt4 hnp4 hs4Pc
    (by rw [hs4]; exact hs3V.2.2.2.1) (by rw [hs4]; exact hs3V.2.2.2.2.1)
    (by rw [hs4]; exact hs3V.2.2.2.2.2.1)
  refine hLp.bind fun s5 m5 hPost5 => ?_
  dsimp only [feDbl8Words]
  rcases hl : feDblLoop (as.take 7) (feDblPre (as.getD 7 0#32)).1 with ⟨lo7, c7⟩
  rw [hl] at hPost5
  dsimp only at hPost5
  rcases hPost5 with ⟨hrd5, hAg5, hld5, hnt5, hnp5, hpc5, hx1_5, hx2_5, hx5_5, hx10_5, hx15_5⟩
  have hlo7Len : lo7.length = 7 := by
    have := congrArg List.length hrd5
    simpa [readWords_length] using this.symm
  rw [hs4] at hx1_5 hx2_5 hx15_5
  dsimp only at hx1_5 hx2_5 hx15_5
  rw [hs3V.2.1] at hx1_5
  rw [hs3V.2.2.1, hr2] at hx2_5
  rw [hs3V.2.2.2.2.2.2.2] at hx15_5
  have hJ3e := coreIoExec_jal 2 0x0060 .x0 (-34) 2 0x0062#32 0x003e#32 s5 m5
    chk_feDbl_j3e (by decide) (by decide) hld5 hnt5 hnp5 hpc5
  refine hJ3e.bind fun s6 m6 ⟨hs6, hm6, hld6, hnt6, hnp6⟩ => ?_
  subst m6
  have hEpi := feDblEpi_exec s6 m5 dst retPc (feDblPre (as.getD 7 0#32)).2 c7 lo7
    ⟨hdLo, hdAl, hdLt⟩ hlo7Len hrd5 hretEven hld6 hnt6 hnp6
    (by rw [hs6]) (by rw [hs6]; exact hx1_5) (by rw [hs6]; exact hx5_5)
    (by rw [hs6]; exact hx10_5) (by rw [hs6]; exact hx15_5)
  refine hEpi.conseq (fun _ _ h => h) fun s m ⟨hrd8, hAg8, hld8, hnt8, hnp8, hpc8, hx2_8, hx10_8⟩ =>
    ?_
  have hAgAll : imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + 8) := fun idx hOut => by
    rw [hAg8 idx (by omega), hAg5 idx (by omega)]
  rw [hs6] at hx2_8
  dsimp only [X25519_1Bio.setSReg] at hx2_8
  rw [hx2_5] at hx2_8
  exact ⟨hrd8, hAgAll, hld8, hnt8, hnp8, hpc8, hx2_8, hx10_8⟩

end

/-! ## 3. `c2_add_prefold7` (`0x04d4..0x04f6`) & `c2_madd_fg` (`0x04f8..0x0590`) -/

private theorem dec_c2Prefold7 :
    decodeSLBlock 2 0x04d4 12 = some
      [(0x04d4, .bin .add .x15 .x13 .x14, 4), (0x04d8, .bin .sltu .x5 .x15 .x14, 4),
       (0x04dc, .imm .srli .x13 .x15 31, 4), (0x04e0, .imm .slli .x5 .x5 1, 2),
       (0x04e2, .imm .slli .x15 .x15 1, 2), (0x04e4, .bin .or .x5 .x5 .x13, 4),
       (0x04e8, .imm .addi .x9 .x0 19, 2), (0x04ea, .imm .srli .x15 .x15 1, 2),
       (0x04ec, .bin .mul .x5 .x5 .x9, 4), (0x04f0, .imm .addi .x10 .x2 32, 2),
       (0x04f2, .imm .addi .x8 .x0 7, 2), (0x04f4, .bin .add .x6 .x0 .x15, 2)] := by decide +kernel
private theorem chk_c2Prefold7_ret : checkRetAt 2 0x04f6 = true := by decide +kernel

@[expose] public section

/-- Full `CoreIoExec` specification for Core 2's `c2_add_prefold7` (`0x04d4..0x04f6`). -/
theorem c2_add_prefold7_exec (st : BioCoreState) (im : Imem)
    (retPc sp a7 b7 : BitVec 32) (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x04d4#32) (hx1 : st.regs.X1 = retPc) (hx2 : st.regs.X2 = sp)
    (hx13 : st.regs.X13 = a7) (hx14 : st.regs.X14 = b7) :
    CoreIoExec (activeCoreId 2) c2AddPrefold7Trace
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = im ∧ coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = sp ∧
        s.regs.X5 = (pfAddPre a7 b7).1 ∧ s.regs.X6 = (pfAddPre a7 b7).2 ∧
        s.regs.X8 = 7#32 ∧ s.regs.X9 = 19#32 ∧ s.regs.X10 = sp + 32#32 ∧
        s.regs.X14 = b7 ∧ s.regs.X15 = (pfAddPre a7 b7).2 ∧
        s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask) := by
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx1 hx2 hx13 hx14
  subst tr
  subst pwb
  subst hpc
  subst r1
  subst r2
  subst r13
  subst r14
  let st0 : BioCoreState :=
    ⟨0x04d4#32, ⟨retPc, sp, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, a7, b7, r15⟩,
     r26, r27, false, none⟩
  have hBlk := coreIoExec_of_slBlock 2 0x04d4 12 _ st0 im [] dec_c2Prefold7
    hload rfl rfl rfl (by
      dsimp only [st0, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hBlk
  have hTr : c2AddPrefold7Trace =
      pureOffsTrace 0 [0x04d4, 0x04d8, 0x04dc, 0x04e0, 0x04e2, 0x04e4, 0x04e8, 0x04ea,
        0x04ec, 0x04f0, 0x04f2, 0x04f4] ++ [(0x04f6#32, .pure)] := by decide
  rw [hTr]
  refine hBlk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hs1V : s1.pc = 0x04f6#32 ∧ s1.regs.X1 = retPc ∧ s1.regs.X2 = sp ∧
      s1.regs.X5 = (pfAddPre a7 b7).1 ∧ s1.regs.X6 = (pfAddPre a7 b7).2 ∧
      s1.regs.X8 = 7#32 ∧ s1.regs.X9 = 19#32 ∧ s1.regs.X10 = sp + 32#32 ∧
      s1.regs.X14 = b7 ∧ s1.regs.X15 = (pfAddPre a7 b7).2 ∧
      s1.gpioMask = r26 ∧ s1.eventMask = r27 := by
    have h19 : (0#32 : BitVec 32) + (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
    have h7 : (0#32 : BitVec 32) + (7 : Int64).toBitVec.setWidth 32 = 7#32 := by decide
    have h32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := rfl
    have hs1' : (1 : Int64).toBitVec.toNat = 1 := rfl
    have hs31 : (31 : Int64).toBitVec.toNat = 31 := rfl
    have hpcF6 : (0x04d4#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 +
        2#32 + 4#32 + 2#32 + 2#32 + 2#32 = 0x04f6#32 := by decide
    rw [hs1]
    dsimp only [pfAddPre]
    rw [h19, h7, h32, hs1', hs31, BitVec.zero_add, hpcF6]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hRet := coreIoExec_ret 2 0x04f6 s1 im chk_c2Prefold7_ret hld1 hnt1 hnp1 hs1V.1
  refine hRet.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  have hpcRet : s.pc = retPc := by
    rw [hs]
    dsimp only
    rw [hs1V.2.1]
    simpa [BitVec.ofNat_toNat] using bv32_even_and_not1 hretEven retPc.isLt
  refine ⟨rfl, hld, hnt', hnp', hpcRet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]
    exact hs1V.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.2.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.2.2.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.2.2.2.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.2.2.2.2.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.2.2.2.2.2.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.2.2.2.2.2.2.2.2

end

-- Decode certificates for `c2_madd_fg`
private theorem dec_fgPro1 :
    decodeSLBlock 2 0x04f8 4 = some
      [(0x04f8, .imm .srai .x26 .x14 31, 4), (0x04fc, .sw .x1 .x2 100, 2),
       (0x04fe, .lw .x13 .x2 28, 2), (0x0500, .lw .x14 .x2 92, 2)] := by decide +kernel
private theorem chk_fgCallPre : checkJalAt 2 0x0502 .x1 (-46) 2 = true := by decide +kernel
private theorem dec_fgPro2 :
    decodeSLBlock 2 0x0504 13 = some
      [(0x0504, .lw .x13 .x2 28, 2), (0x0506, .bin .add .x10 .x0 .x2, 2),
       (0x0508, .bin .sltu .x8 .x13 .x14, 4), (0x050c, .bin .sub .x13 .x13 .x14, 2),
       (0x050e, .imm .slli .x8 .x8 1, 2), (0x0510, .imm .srli .x14 .x13 31, 4),
       (0x0514, .bin .sub .x8 .x8 .x14, 2), (0x0516, .imm .addi .x8 .x8 1, 2),
       (0x0518, .bin .mul .x8 .x8 .x9, 4), (0x051c, .imm .lui .x7 .x0 524288, 4),
       (0x0520, .bin .or .x7 .x7 .x13, 4), (0x0524, .imm .addi .x27 .x0 7, 2),
       (0x0526, .nop, 2)] := by decide +kernel
private theorem dec_fgBody :
    decodeSLBlock 2 0x0528 14 = some
      [(0x0528, .lw .x13 .x10 0, 2), (0x052a, .lw .x14 .x10 64, 2),
       (0x052c, .bin .add .x15 .x14 .x5, 4), (0x0530, .bin .sltu .x4 .x15 .x5, 4),
       (0x0534, .bin .add .x9 .x13 .x15, 4), (0x0538, .bin .sltu .x15 .x9 .x15, 4),
       (0x053c, .bin .add .x5 .x4 .x15, 4), (0x0540, .bin .sltu .x3 .x13 .x8, 4),
       (0x0544, .sw .x9 .x10 64, 2), (0x0546, .bin .sub .x13 .x13 .x8, 2),
       (0x0548, .bin .sltu .x8 .x13 .x14, 4), (0x054c, .bin .sub .x13 .x13 .x14, 2),
       (0x054e, .sw .x13 .x10 32, 2), (0x0550, .bin .add .x8 .x8 .x3, 4)] := by decide +kernel
private theorem dec_fgPush :
    decodeSLBlock 2 0x0554 8 = some
      [(0x0554, .bin .xor .x14 .x13 .x9, 4), (0x0558, .bin .and .x14 .x14 .x26, 4),
       (0x055c, .bin .xor .x13 .x13 .x14, 2), (0x055e, .bin .xor .x9 .x9 .x14, 2),
       (0x0560, .fifoPush ⟨2, by decide⟩ .x13, 2), (0x0562, .fifoPush ⟨3, by decide⟩ .x9, 2),
       (0x0564, .imm .addi .x10 .x10 4, 2), (0x0566, .imm .addi .x27 .x27 (-1), 2)] := by
         decide +kernel
private theorem chk_fgBgtz : checkBranchAt 2 0x0568 2 .x0 .x27 (-64) 4 = true := by decide +kernel
private theorem chk_fgBltz : checkBranchAt 2 0x056c 2 .x27 .x0 18 4 = true := by decide +kernel
private theorem dec_fgTop :
    decodeSLBlock 2 0x0570 4 = some
      [(0x0570, .bin .add .x9 .x6 .x5, 4), (0x0574, .bin .sub .x13 .x7 .x8, 4),
       (0x0578, .sw .x13 .x10 32, 2), (0x057a, .sw .x9 .x10 64, 2)] := by decide +kernel
private theorem chk_fgJpush : checkJalAt 2 0x057c .x0 (-40) 2 = true := by decide +kernel
private theorem dec_fgMulPre :
    decodeSLBlock 2 0x057e 7 = some
      [(0x057e, .imm .addi .x10 .x0 1, 2), (0x0580, .evSet .x10, 2),
       (0x0582, .imm .addi .x10 .x0 4, 2), (0x0584, .evSet .x10, 2),
       (0x0586, .bin .add .x10 .x0 .x2, 2), (0x0588, .imm .addi .x11 .x2 32, 2),
       (0x058a, .imm .addi .x12 .x2 64, 2)] := by decide +kernel
private theorem chk_fgCallMul : checkJalAt 2 0x058c .x1 (-1316) 2 = true := by decide +kernel
private theorem dec_fgLwRa :
    decodeSLBlock 2 0x058e 1 = some [(0x058e, .lw .x1 .x2 100, 2)] := by decide +kernel
private theorem chk_fgRet : checkRetAt 2 0x0590 = true := by decide +kernel

private theorem fgPush_exec (st : BioCoreState) (im : Imem)
    (a0Val fRaw gRaw : BitVec 32) (neg : Bool) (cnt : Nat) (hcnt : cnt ≤ 7)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0554#32) (hx9 : st.regs.X9 = gRaw) (hx10 : st.regs.X10 = a0Val)
    (hx13 : st.regs.X13 = fRaw)
    (hx26 : st.gpioMask = if neg then 0xffffffff#32 else 0#32)
    (hx27 : st.eventMask = BitVec.ofNat 32 cnt) :
    CoreIoExec (activeCoreId 2)
      (fgPushTrace (if neg then gRaw else fRaw) (if neg then fRaw else gRaw))
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = im ∧ coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if cnt > 1 then 0x0528#32 else 0x056c#32) ∧
        s.regs.X2 = st.regs.X2 ∧ s.regs.X5 = st.regs.X5 ∧ s.regs.X6 = st.regs.X6 ∧
        s.regs.X7 = st.regs.X7 ∧ s.regs.X8 = st.regs.X8 ∧ s.regs.X10 = a0Val + 4#32 ∧
        s.gpioMask = st.gpioMask ∧
        s.eventMask = (if cnt = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (cnt - 1))) := by
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx9 hx10 hx13 hx26 hx27
  subst tr
  subst pwb
  subst hpc
  subst r9
  subst r10
  subst r13
  subst r26
  subst r27
  let st0 : BioCoreState :=
    ⟨0x0554#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, gRaw, a0Val, r11, r12, fRaw, r14, r15⟩,
     if neg then 0xffffffff#32 else 0#32, BitVec.ofNat 32 cnt, false, none⟩
  have hBlk := coreIoExec_of_slBlock 2 0x0554 8 _ st0 im [] dec_fgPush
    hload rfl rfl rfl (by
      dsimp only [st0, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hBlk
  have hSwap := ctSwap32_eq fRaw gRaw neg
  dsimp only at hSwap
  rw [hSwap.1, hSwap.2] at hBlk
  have hTr : fgPushTrace (if neg then gRaw else fRaw) (if neg then fRaw else gRaw) =
      [(0x0554#32, .pure), (0x0558#32, .pure), (0x055c#32, .pure), (0x055e#32, .pure),
       (0x0560#32, .fifoPush ⟨2, by decide⟩ (if neg then gRaw else fRaw)),
       (0x0562#32, .fifoPush ⟨3, by decide⟩ (if neg then fRaw else gRaw)),
       (0x0564#32, .pure), (0x0566#32, .pure)] ++ [(0x0568#32, .pure)] := by
    simp only [fgPushTrace, pureOffsTrace, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
  rw [hTr]
  refine hBlk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hCnt : BitVec.ofNat 32 cnt + (-1 : Int64).toBitVec.setWidth 32 =
      if cnt = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (cnt - 1) := by
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
    rw [hm1]
    cases cnt with
    | zero => decide
    | succ c' =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]; omega
  have hs1V : s1.pc = 0x0568#32 ∧ s1.regs.X2 = r2 ∧ s1.regs.X5 = r5 ∧ s1.regs.X6 = r6 ∧
      s1.regs.X7 = r7 ∧ s1.regs.X8 = r8 ∧ s1.regs.X10 = a0Val + 4#32 ∧
      s1.gpioMask = (if neg then 0xffffffff#32 else 0#32) ∧
      s1.eventMask = (if cnt = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (cnt - 1)) := by
    have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
    have hpc68 : (0x0554#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
        0x0568#32 := by decide
    rw [hs1]
    dsimp only
    rw [h4i, hpc68, hCnt]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hBr := coreIoExec_branch 2 0x0568 2 .x0 .x27 (-64) 4 0x0528#32 0x056c#32 s1 im
    chk_fgBgtz (by decide) (by decide) hld1 hnt1 hnp1 hs1V.1
  refine hBr.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  have hpcBr : s.pc = if cnt > 1 then 0x0528#32 else 0x056c#32 := by
    simp only [hs, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.2.2.2.2.2.2]
    rcases (by omega : cnt = 0 ∨ cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 ∨ cnt = 5 ∨ cnt = 6 ∨
      cnt = 7)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨rfl, hld, hnt', hnp', hpcBr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]
    exact hs1V.2.1
  · rw [hs]
    exact hs1V.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.2.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.2.2.2.2.1
  · rw [hs]
    exact hs1V.2.2.2.2.2.2.2.2

private theorem fgLoop_exec (n : Nat) :
    ∀ (ds cs : List (BitVec 32)) (st : BioCoreState) (im : Imem)
      (ptr addC subB : BitVec 32) (neg : Bool),
      1 ≤ n → n ≤ 7 → ds.length = n → cs.length = n →
      isCoreStackRange 2 ptr n → ptr.toNat + 64 + 4 * n ≤ 0x1000 →
      readWords im ptr n = ds → readWords im (ptr + 64#32) n = cs →
      coreImemLoaded 2 im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x0528#32 → st.regs.X5 = addC → st.regs.X8 = subB →
      st.regs.X10 = ptr → st.gpioMask = (if neg then 0xffffffff#32 else 0#32) →
      st.eventMask = BitVec.ofNat 32 n →
      let (gs, addOut) := pfAddLoop ds cs addC
      let (fs, subOut) := pfSubLoop ds cs subB
      let fOut := if neg then gs else fs
      let gOut := if neg then fs else gs
      CoreIoExec (activeCoreId 2) (fgLoopTrace fOut gOut)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          readWords m (ptr + 32#32) n = fs ∧
          readWords m (ptr + 64#32) n = gs ∧
          (∀ idx : BitVec 10,
            ¬ (ptr.toNat / 4 + 8 ≤ idx.toNat ∧ idx.toNat < ptr.toNat / 4 + 8 + n) →
            ¬ (ptr.toNat / 4 + 16 ≤ idx.toNat ∧ idx.toNat < ptr.toNat / 4 + 16 + n) →
            m.readWord idx = im.readWord idx) ∧
          coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x056c#32 ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X5 = addOut ∧ s.regs.X6 = st.regs.X6 ∧ s.regs.X7 = st.regs.X7 ∧
          s.regs.X8 = subOut ∧ s.regs.X10 = ptr + BitVec.ofNat 32 (4 * n) ∧
          s.gpioMask = st.gpioMask ∧ s.eventMask = 0#32) := by
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ _ hge
    omega
  | succ k ih =>
    intro ds cs st im ptr addC subB neg _ hle hdLen hcLen hptr hptr64 hrdD hrdC hld hnt hnp
      hpc hx5 hx8 hx10 hx26 hx27
    cases ds with
    | nil => simp at hdLen
    | cons d dRest =>
    cases cs with
    | nil => simp at hcLen
    | cons c cRest =>
    rcases hptr with ⟨hpLo, hpAl, hpLt⟩
    have hd0 : im.readWord (ptr.extractLsb' 2 10) = d := by
      have := congrArg List.head? hrdD
      simpa [readWords] using this
    have hc0 : im.readWord ((ptr + 64#32).extractLsb' 2 10) = c := by
      have := congrArg List.head? hrdC
      simpa [readWords] using this
    have hdRest : readWords im (ptr + 4#32) k = dRest := by
      have := congrArg List.tail hrdD
      simpa [readWords] using this
    have hcRest : readWords im (ptr + 64#32 + 4#32) k = cRest := by
      have := congrArg List.tail hrdC
      simpa [readWords] using this
    have hLoc0 : isLocalWordAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hpAl⟩
    have hLoc64 : isLocalWordAddr (ptr + (64 : Int64).toBitVec.setWidth 32) :=
      isLocal_add4 ptr 64 hpAl (by omega) (by decide)
    have hStk64 : isCoreStackAddr 2 (ptr + (64 : Int64).toBitVec.setWidth 32) :=
      isStack_add4_c2 ptr 64 hpLo hpAl (by omega) (by decide)
    have hStk32 : isCoreStackAddr 2 (ptr + (32 : Int64).toBitVec.setWidth 32) :=
      isStack_add4_c2 ptr 32 hpLo hpAl (by omega) (by decide)
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only at hnt hnp hpc hx5 hx8 hx10 hx26 hx27
    subst tr
    subst pwb
    subst hpc
    subst r5
    subst r8
    subst r10
    subst r26
    subst r27
    let st0 : BioCoreState :=
      ⟨0x0528#32, ⟨r1, r2, r3, r4, addC, r6, r7, subB, r9, ptr, r11, r12, r13, r14, r15⟩,
       if neg then 0xffffffff#32 else 0#32, BitVec.ofNat 32 (k + 1), false, none⟩
    have hBody := coreIoExec_of_slBlock 2 0x0528 14 _ st0 im [] dec_fgBody
      hld rfl rfl rfl (by
        dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨hLoc0, hLoc64, trivial, trivial, trivial, trivial, trivial, trivial,
          hStk64, trivial, trivial, trivial, hStk32, trivial, trivial⟩)
    dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
      X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hBody
    dsimp only [pfAddLoop, pfSubLoop]
    rcases hpa : pfAddLoop dRest cRest (pfAddStep d c addC).2 with ⟨gsR, addOut⟩
    rcases hps : pfSubLoop dRest cRest (pfSubStep d c subB).2 with ⟨fsR, subOut⟩
    have hTr : fgLoopTrace
      (if neg then (pfAddStep d c addC).1 :: gsR else (pfSubStep d c subB).1 :: fsR)
          (if neg then (pfSubStep d c subB).1 :: fsR else (pfAddStep d c addC).1 :: gsR) =
        pureOffsTrace 0 fgLoopBodyOffs ++
        (fgPushTrace (if neg then (pfAddStep d c addC).1 else (pfSubStep d c subB).1)
           (if neg then (pfSubStep d c subB).1 else (pfAddStep d c addC).1) ++
         fgLoopTrace (if neg then gsR else fsR) (if neg then fsR else gsR)) := by
      cases neg <;> simp only [↓reduceIte, Bool.false_eq_true, fgLoopTrace, List.append_assoc]
    rw [hTr]
    refine hBody.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    have hs1V : s1.pc = 0x0554#32 ∧ s1.regs.X2 = r2 ∧
        s1.regs.X5 = (pfAddStep d c addC).2 ∧ s1.regs.X6 = r6 ∧ s1.regs.X7 = r7 ∧
        s1.regs.X8 = (pfSubStep d c subB).2 ∧ s1.regs.X9 = (pfAddStep d c addC).1 ∧
        s1.regs.X10 = ptr ∧ s1.regs.X13 = (pfSubStep d c subB).1 ∧
        s1.gpioMask = (if neg then 0xffffffff#32 else 0#32) ∧
        s1.eventMask = BitVec.ofNat 32 (k + 1) ∧
        m1 = (im.writeWord ((ptr + 64#32).extractLsb' 2 10) (pfAddStep d c addC).1).writeWord
          ((ptr + 32#32).extractLsb' 2 10) (pfSubStep d c subB).1 := by
      have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
      have h32i : (32 : Int64).toBitVec.setWidth 32 = 32#32 := rfl
      have h64i : (64 : Int64).toBitVec.setWidth 32 = 64#32 := rfl
      have hpc54 : (0x0528#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 +
          4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 = 0x0554#32 := by decide
      rw [hs1, hm1]
      dsimp only [pfAddStep, pfSubStep]
      rw [h0i, h32i, h64i, BitVec.add_zero, hd0, hc0, hpc54]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hPush := fgPush_exec s1 m1 ptr (pfSubStep d c subB).1 (pfAddStep d c addC).1 neg
      (k + 1) hle hld1 hnt1 hnp1 hs1V.1 hs1V.2.2.2.2.2.2.1 hs1V.2.2.2.2.2.2.2.1
      hs1V.2.2.2.2.2.2.2.2.1 hs1V.2.2.2.2.2.2.2.2.2.1 hs1V.2.2.2.2.2.2.2.2.2.2.1
    refine hPush.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx2_2, hx5_2, hx6_2, hx7_2,
      hx8_2, hx10_2, hx26_2, hx27_2⟩ => ?_
    subst m2
    rw [hs1V.2.1] at hx2_2
    rw [hs1V.2.2.1] at hx5_2
    rw [hs1V.2.2.2.1] at hx6_2
    rw [hs1V.2.2.2.2.1] at hx7_2
    rw [hs1V.2.2.2.2.2.1] at hx8_2
    rw [hs1V.2.2.2.2.2.2.2.2.2.1] at hx26_2
    have hp32ToNat : (ptr + 32#32).toNat = ptr.toNat + 32 := bv32_add_const_toNat_c2 (by omega)
    have hp64ToNat : (ptr + 64#32).toNat = ptr.toNat + 64 := bv32_add_const_toNat_c2 (by omega)
    have hIdxNe3264 : (ptr + 32#32).extractLsb' 2 10 ≠ (ptr + 64#32).extractLsb' 2 10 := by
      intro h
      have h1 := congrArg BitVec.toNat h
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
        hp32ToNat, hp64ToNat] at h1; omega
    have hM1Frame : ∀ idx : BitVec 10,
        idx ≠ (ptr + 32#32).extractLsb' 2 10 → idx ≠ (ptr + 64#32).extractLsb' 2 10 →
        m1.readWord idx = im.readWord idx := by
      intro idx hne32 hne64
      rw [hs1V.2.2.2.2.2.2.2.2.2.2.2, WordMem.readWord_writeWord_ne _ hne32.symm,
        WordMem.readWord_writeWord_ne _ hne64.symm]
    cases k with
    | zero =>
      cases dRest with
      | cons _ _ => simp at hdLen
      | nil =>
      cases cRest with
      | cons _ _ => simp at hcLen
      | nil =>
      dsimp only [pfAddLoop] at hpa
      injection hpa with hgsR haddOut
      subst hgsR
      subst haddOut
      dsimp only [pfSubLoop] at hps
      injection hps with hfsR hsubOut
      subst hfsR
      subst hsubOut
      have hTrNil : fgLoopTrace (if neg then ([] : List (BitVec 32)) else [])
          (if neg then [] else []) = [] := by cases neg <;> rfl
      rw [hTrNil]
      exact .nil fun s m ⟨hs, hm⟩ => by
        subst s
        subst m
        have hrdF : readWords m1 (ptr + 32#32) 1 = [(pfSubStep d c subB).1] := by
          simp only [readWords, hs1V.2.2.2.2.2.2.2.2.2.2.2, WordMem.readWord_writeWord_same]
        have hrdG : readWords m1 (ptr + 64#32) 1 = [(pfAddStep d c addC).1] := by
          simp only [readWords, hs1V.2.2.2.2.2.2.2.2.2.2.2,
            WordMem.readWord_writeWord_ne _ hIdxNe3264, WordMem.readWord_writeWord_same]
        refine ⟨hrdF, hrdG, fun idx h1 h2 => hM1Frame idx ?_ ?_, hld2, hnt2, hnp2,
          by simpa using hpc2, hx2_2, hx5_2, hx6_2, hx7_2, hx8_2, hx10_2, hx26_2,
          by simpa using hx27_2⟩
        · intro heq
          apply h1
          rw [heq]
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hp32ToNat]
          omega
        · intro heq
          apply h2
          rw [heq]
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hp64ToNat]
          omega
    | succ k' =>
      have hp4ToNat : (ptr + 4#32).toNat = ptr.toNat + 4 := bv32_add_const_toNat_c2 (by omega)
      have hpc2' : s2.pc = 0x0528#32 := by simpa using hpc2
      have hx27_2' : s2.eventMask = BitVec.ofNat 32 (k' + 1) := by simpa using hx27_2
      have hrdDNext : readWords m1 (ptr + 4#32) (k' + 1) = dRest := by
        rw [hs1V.2.2.2.2.2.2.2.2.2.2.2,
          readWords_writeWord_outside_c2 _ _ _ _ _ (fun j hj heq => by
            have h1 := congrArg BitVec.toNat heq
            have h2 := bv32_add_const_toNat_c2 (a := ptr + 4#32) (k := 4 * j) (by omega)
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
              hp32ToNat, h2, hp4ToNat] at h1; omega),
          readWords_writeWord_outside_c2 _ _ _ _ _ (fun j hj heq => by
            have h1 := congrArg BitVec.toNat heq
            have h2 := bv32_add_const_toNat_c2 (a := ptr + 4#32) (k := 4 * j) (by omega)
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
              hp64ToNat, h2, hp4ToNat] at h1; omega),
          hdRest]
      have hptr64Add : ptr + 4#32 + 64#32 = ptr + 64#32 + 4#32 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hrdCNext : readWords m1 (ptr + 4#32 + 64#32) (k' + 1) = cRest := by
        rw [hptr64Add, hs1V.2.2.2.2.2.2.2.2.2.2.2,
          readWords_writeWord_outside_c2 _ _ _ _ _ (fun j hj heq => by
            have h1 := congrArg BitVec.toNat heq
            have h2 := bv32_add_const_toNat_c2 (a := ptr + 64#32 + 4#32) (k := 4 * j)
              (by rw [bv32_add_const_toNat_c2 (by omega), hp64ToNat]; omega)
            have h3 := bv32_add_const_toNat_c2 (a := ptr + 64#32) (k := 4) (by omega)
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
              hp32ToNat, h2, h3, hp64ToNat] at h1; omega),
          readWords_writeWord_outside_c2 _ _ _ _ _ (fun j hj heq => by
            have h1 := congrArg BitVec.toNat heq
            have h2 := bv32_add_const_toNat_c2 (a := ptr + 64#32 + 4#32) (k := 4 * j)
              (by rw [bv32_add_const_toNat_c2 (by omega), hp64ToNat]; omega)
            have h3 := bv32_add_const_toNat_c2 (a := ptr + 64#32) (k := 4) (by omega)
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
              h2, h3, hp64ToNat] at h1; omega),
          hcRest]
      have hRec :=
        ih dRest cRest s2 m1 (ptr + 4#32) (pfAddStep d c addC).2 (pfSubStep d c subB).2 neg
        (by omega) (by omega) (by simpa using hdLen) (by simpa using hcLen)
        ⟨by omega, by omega, by omega⟩ (by omega) hrdDNext hrdCNext hld2 hnt2 hnp2
        hpc2' hx5_2 hx8_2 hx10_2 hx26_2 hx27_2'
      rw [hpa, hps] at hRec
      dsimp only at hRec
      refine hRec.conseq (fun _ _ h => h) fun s m ⟨hrdFR, hrdGR, hFrR, hldM, hntM, hnpM,
        hpcM, hx2M, hx5M, hx6M, hx7M, hx8M, hx10M, hx26M, hx27M⟩ => ?_
      have hptr32Add : ptr + 4#32 + 32#32 = ptr + 32#32 + 4#32 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hptr32Add] at hrdFR
      rw [hptr64Add] at hrdGR
      have hF0 : m.readWord ((ptr + 32#32).extractLsb' 2 10) = (pfSubStep d c subB).1 := by
        rw [hFrR _
          (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, hp32ToNat, hp4ToNat]; omega)
          (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, hp32ToNat, hp4ToNat]; omega),
          hs1V.2.2.2.2.2.2.2.2.2.2.2, WordMem.readWord_writeWord_same]
      have hG0 : m.readWord ((ptr + 64#32).extractLsb' 2 10) = (pfAddStep d c addC).1 := by
        rw [hFrR _
          (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, hp64ToNat, hp4ToNat]; omega)
          (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, hp64ToNat, hp4ToNat]; omega),
          hs1V.2.2.2.2.2.2.2.2.2.2.2, WordMem.readWord_writeWord_ne _ hIdxNe3264,
          WordMem.readWord_writeWord_same]
      have hx10Eq : ptr + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) = ptr +
        BitVec.ofNat 32 (4 * (k' + 2)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hx10Eq] at hx10M
      rw [hx2_2] at hx2M
      rw [hx6_2] at hx6M
      rw [hx7_2] at hx7M
      rw [hx26_2] at hx26M
      refine ⟨?_, ?_, fun idx hOut1 hOut2 => ?_, hldM, hntM, hnpM, hpcM, hx2M, hx5M, hx6M,
        hx7M, hx8M, hx10M, hx26M, hx27M⟩
      · show m.readWord ((ptr + 32#32).extractLsb' 2 10) :: readWords m (ptr + 32#32 + 4#32)
          (k' + 1) = _
        rw [hF0, hrdFR]
      · show m.readWord ((ptr + 64#32).extractLsb' 2 10) :: readWords m (ptr + 64#32 + 4#32)
          (k' + 1) = _
        rw [hG0, hrdGR]
      · rw [hFrR idx (by rw [hp4ToNat]; omega) (by rw [hp4ToNat]; omega)]
        exact hM1Frame idx
          (fun heq =>
            hOut1 (by rw [heq]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow,
              hp32ToNat]; omega))
          (fun heq =>
            hOut2 (by rw [heq]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow,
              hp64ToNat]; omega))

private theorem pfSubAdd_split7 (cmd : BitVec 32) (ds cs : List (BitVec 32))
    (hdLen : ds.length = 8) (hcLen : cs.length = 8) :
    let d7 := ds.getD 7 0#32
    let c7 := cs.getD 7 0#32
    let fLp := pfSubLoop (ds.take 7) (cs.take 7) (pfSubPre d7 c7).1
    let gLp := pfAddLoop (ds.take 7) (cs.take 7) (pfAddPre d7 c7).1
    fLp.1.length = 7 ∧ gLp.1.length = 7 ∧
    (if cmd.msb then pfAdd8Words ds cs else pfSub8Words ds cs).take 7 =
      (if cmd.msb then gLp.1 else fLp.1) ∧
    (if cmd.msb then pfSub8Words ds cs else pfAdd8Words ds cs).take 7 =
      (if cmd.msb then fLp.1 else gLp.1) ∧
    (if cmd.msb then pfAdd8Words ds cs else pfSub8Words ds cs).getD 7 0#32 =
      (if cmd.msb then (pfAddPre d7 c7).2 + gLp.2 else (pfSubPre d7 c7).2 - fLp.2) ∧
    (if cmd.msb then pfSub8Words ds cs else pfAdd8Words ds cs).getD 7 0#32 =
      (if cmd.msb then (pfSubPre d7 c7).2 - fLp.2 else (pfAddPre d7 c7).2 + gLp.2) := by
  have hfLen7 :
    (pfSubLoop (ds.take 7) (cs.take 7) (pfSubPre (ds.getD 7 0#32) (cs.getD 7 0#32)).1).1.length =
      7 := by
    have h := (pfSub8Words_spec ds cs hdLen hcLen).1
    dsimp only [pfSub8Words] at h
    simp only [List.length_append, List.length_singleton] at h
    omega
  have hgLen7 :
    (pfAddLoop (ds.take 7) (cs.take 7) (pfAddPre (ds.getD 7 0#32) (cs.getD 7 0#32)).1).1.length =
      7 := by
    have h := (pfAdd8Words_spec ds cs hdLen hcLen).1
    dsimp only [pfAdd8Words] at h
    simp only [List.length_append, List.length_singleton] at h
    omega
  refine ⟨hfLen7, hgLen7, ?_, ?_, ?_, ?_⟩
  · cases cmd.msb <;> simp only [Bool.false_eq_true, ↓reduceIte, pfSub8Words, pfAdd8Words] <;>
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · cases cmd.msb <;> simp only [Bool.false_eq_true, ↓reduceIte, pfSub8Words, pfAdd8Words] <;>
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · cases cmd.msb
    · simp only [Bool.false_eq_true, ↓reduceIte, pfSub8Words]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hfLen7]
      rfl
    · simp only [↓reduceIte, pfAdd8Words]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hgLen7]
      rfl
  · cases cmd.msb
    · simp only [Bool.false_eq_true, ↓reduceIte, pfAdd8Words]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hgLen7]
      rfl
    · simp only [↓reduceIte, pfSub8Words]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hfLen7]
      rfl

private theorem readWords_m7_combine (m5 : Imem) (base : BitVec 32)
    (lo7 : List (BitVec 32)) (w7 aF aG : BitVec 32)
    (hLen : lo7.length = 7) (hAlign : base.toNat % 4 = 0 ∧ base.toNat + 32 ≤ 4096)
    (hrd7 : readWords m5 base 7 = lo7)
    (hloNe : ∀ k < 7,
      (0x0fec#32 : BitVec 32).extractLsb' 2 10 ≠
        (base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 ∧
      (0x0fcc#32 : BitVec 32).extractLsb' 2 10 ≠
        (base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10)
    (hTop : ((m5.writeWord ((0x0fcc#32 : BitVec 32).extractLsb' 2 10) aF).writeWord
        ((0x0fec#32 : BitVec 32).extractLsb' 2 10) aG).readWord
        ((base + BitVec.ofNat 32 (4 * 7)).extractLsb' 2 10) = w7) :
    readWords ((m5.writeWord ((0x0fcc#32 : BitVec 32).extractLsb' 2 10) aF).writeWord
        ((0x0fec#32 : BitVec 32).extractLsb' 2 10) aG) base 8 = lo7 ++ [w7] := by
  apply List.ext_getElem
  · simp [readWords_length, hLen]
  · intro k hk1 _
    have hk : k < 8 := by
      rw [readWords_length] at hk1
      exact hk1
    rw [readWords_getElem _ base 8 k hk (by omega)]
    by_cases h7 : k < 7
    · have ⟨hne1, hne2⟩ := hloNe k h7
      have hRd := readWords_getElem m5 base 7 k h7 (by omega)
      have hEq : (readWords m5 base 7)[k]'(by rw [readWords_length]; omega) =
          lo7[k]'(by omega) := by
        simp only [hrd7]
      rw [WordMem.readWord_writeWord_ne _ hne1, WordMem.readWord_writeWord_ne _ hne2,
        ← hRd, hEq, List.getElem_append_left (by omega)]
    · have hk7 : k = 7 := by omega
      subst hk7
      rw [hTop, List.getElem_append_right (by omega)]
      simp [hLen]

@[expose] public section

/-- Full `CoreIoExec` specification for Core 2's `c2_madd_fg` (`0x04f8..0x0590`, `sp = 0x0f90`):
reads `D` at `0(sp)` and `C` at `64(sp)`, computes `F_raw = pfSub8Words D C`,
`G_raw = pfAdd8Words D C`, CT-swaps on `cmd.msb`, pushes `(F_out, G_out)` interleaved to
`(FIFO2, FIFO3)`, signals `ev0` (`1`) and `ev2` (`4`), computes `Z = feMulWords F_raw G_raw`
at `0(sp)`, and preserves `96(sp)` (`j`) and `104(sp)` (`cmd_lo`). -/
theorem c2_madd_fg_exec (st : BioCoreState) (im : Imem)
    (retPc cmd : BitVec 32) (ds cs : List (BitVec 32))
    (hdLen : ds.length = 8) (hcLen : cs.length = 8)
    (hrdD : readWords im 0x0f90#32 8 = ds) (hrdC : readWords im 0x0fd0#32 8 = cs)
    (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x04f8#32) (hx1 : st.regs.X1 = retPc) (hx2 : st.regs.X2 = 0x0f90#32)
    (hx14 : st.regs.X14 = cmd) :
    let fRaw := pfSub8Words ds cs
    let gRaw := pfAdd8Words ds cs
    let fOut := if cmd.msb then gRaw else fRaw
    let gOut := if cmd.msb then fRaw else gRaw
    CoreIoExec (activeCoreId 2) (c2MaddFgTrace fOut gOut)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = feMulWords fRaw gRaw ∧
        m.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
          im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) ∧
        m.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) =
          im.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) ∧
        coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = 0x0f90#32) := by
  have hd7 : im.readWord ((0x0fac#32 : BitVec 32).extractLsb' 2 10) = ds.getD 7 0#32 := by
    have h1 := readWords_getElem im 0x0f90#32 8 7 (by omega) (by decide)
    have h2 : ds.getD 7 0#32 = ds[7]'(by omega) := by simp [List.getD, hdLen]
    have h3 : (readWords im 0x0f90#32 8)[7]'(by rw [readWords_length]; omega) = ds[7]'(by omega) :=
      by
      simp only [hrdD]
    rw [h2, ← h3, h1]
    rfl
  have hc7 : im.readWord ((0x0fec#32 : BitVec 32).extractLsb' 2 10) = cs.getD 7 0#32 := by
    have h1 := readWords_getElem im 0x0fd0#32 8 7 (by omega) (by decide)
    have h2 : cs.getD 7 0#32 = cs[7]'(by omega) := by simp [List.getD, hcLen]
    have h3 : (readWords im 0x0fd0#32 8)[7]'(by rw [readWords_length]; omega) = cs[7]'(by omega) :=
      by
      simp only [hrdC]
    rw [h2, ← h3, h1]
    rfl
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx1 hx2 hx14
  subst tr
  subst pwb
  subst hpc
  subst r1
  subst r2
  subst r14
  let st0 : BioCoreState :=
    ⟨0x04f8#32, ⟨retPc, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, cmd, r15⟩,
     r26, r27, false, none⟩
  have hPro1 := coreIoExec_of_slBlock 2 0x04f8 4 _ st0 im [] dec_fgPro1
    hload rfl rfl rfl (by
      dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      refine ⟨trivial, ?_, ?_, ?_, trivial⟩
      · exact ⟨by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩)
  dsimp only [st0, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPro1
  dsimp only
  obtain ⟨hfLen7, hgLen7, hfOutTake, hgOutTake, hfOut7, hgOut7⟩ :=
    pfSubAdd_split7 cmd ds cs hdLen hcLen
  have hTr : c2MaddFgTrace (if cmd.msb then pfAdd8Words ds cs else pfSub8Words ds cs)
        (if cmd.msb then pfSub8Words ds cs else pfAdd8Words ds cs) =
      [(0x04f8#32, .pure), (0x04fc#32, .pure), (0x04fe#32, .pure), (0x0500#32, .pure)] ++
      ([(0x0502#32, .pure)] ++
       (c2AddPrefold7Trace ++
        (pureOffsTrace 0 [0x0504, 0x0506, 0x0508, 0x050c, 0x050e, 0x0510, 0x0514, 0x0516, 0x0518,
            0x051c, 0x0520, 0x0524, 0x0526] ++
         (fgLoopTrace
            ((if cmd.msb then pfAdd8Words ds cs else pfSub8Words ds cs).take 7)
            ((if cmd.msb then pfSub8Words ds cs else pfAdd8Words ds cs).take 7) ++
          ([(0x056c#32, .pure)] ++
           ([(0x0570#32, .pure), (0x0574#32, .pure), (0x0578#32, .pure), (0x057a#32, .pure)] ++
            ([(0x057c#32, .pure)] ++
             (fgPushTrace
                ((if cmd.msb then pfAdd8Words ds cs else pfSub8Words ds cs).getD 7 0#32)
                ((if cmd.msb then pfSub8Words ds cs else pfAdd8Words ds cs).getD 7 0#32) ++
              ([(0x056c#32, .pure)] ++
               ([(0x057e#32, .pure), (0x0580#32, .evSet 1#24), (0x0582#32, .pure),
                 (0x0584#32, .evSet 4#24), (0x0586#32, .pure), (0x0588#32, .pure),
                 (0x058a#32, .pure)] ++
                ([(0x058c#32, .pure)] ++
                 (feMulMemTrace 2 ++
                  ([(0x058e#32, .pure)] ++ [(0x0590#32, .pure)]))))))))))))) := by
    simp only [c2MaddFgTrace, pureOffsTrace, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  refine hPro1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  have hs1V : s1.pc = 0x0502#32 ∧ s1.regs.X2 = 0x0f90#32 ∧
      s1.regs.X13 = ds.getD 7 0#32 ∧ s1.regs.X14 = cs.getD 7 0#32 ∧
      s1.gpioMask = (if cmd.msb then 0xffffffff#32 else 0#32) ∧
      m1 = im.writeWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) retPc := by
    have h100 : (0x0f90#32 : BitVec 32) + (100 : Int64).toBitVec.setWidth 32 = 0x0ff4#32 := by
      decide
    have h28 : (0x0f90#32 : BitVec 32) + (28 : Int64).toBitVec.setWidth 32 = 0x0fac#32 := by decide
    have h92 : (0x0f90#32 : BitVec 32) + (92 : Int64).toBitVec.setWidth 32 = 0x0fec#32 := by decide
    have hs31 : (31 : Int64).toBitVec.toNat = 31 := rfl
    have hpc02 : (0x04f8#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 = 0x0502#32 := by decide
    rw [hs1, hm1]
    dsimp only
    rw [h100, h28, h92, hs31, sshiftRight31_msb_c2,
      WordMem.readWord_writeWord_ne im (by decide), WordMem.readWord_writeWord_ne im (by decide),
      hd7, hc7, hpc02]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hCallPre := coreIoExec_jal 2 0x0502 .x1 (-46) 2 0x0504#32 0x04d4#32 s1 m1
    chk_fgCallPre (by decide) (by decide) hld1 hnt1 hnp1 hs1V.1
  refine hCallPre.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hPre := c2_add_prefold7_exec s2 m1 0x0504#32 0x0f90#32 (ds.getD 7 0#32) (cs.getD 7 0#32)
    (by decide) hld2 hnt2 hnp2 (by rw [hs2]) (by rw [hs2]; rfl)
    (by rw [hs2]; exact hs1V.2.1) (by rw [hs2]; exact hs1V.2.2.1) (by rw [hs2]; exact hs1V.2.2.2.1)
  refine hPre.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, hx5_3, hx6_3, _, hx9_3, _,
    hx14_3, _, hx26_3, _⟩ => ?_
  subst m3
  rw [hs2] at hx26_3
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx26_3
  rw [hs1V.2.2.2.2.1] at hx26_3
  rcases s3 with ⟨pc3,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr3, pwb3⟩
  dsimp only at hnt3 hnp3 hpc3 hx2_3 hx5_3 hx6_3 hx9_3 hx14_3 hx26_3
  subst tr3
  subst pwb3
  subst hpc3
  subst r2'
  subst r5'
  subst r6'
  subst r9'
  subst r14'
  subst r26'
  let st3 : BioCoreState :=
    ⟨0x0504#32, ⟨r1', 0x0f90#32, r3', r4', (pfAddPre (ds.getD 7 0#32) (cs.getD 7 0#32)).1,
      (pfAddPre (ds.getD 7 0#32) (cs.getD 7 0#32)).2, r7', r8', 19#32, r10', r11', r12', r13',
      cs.getD 7 0#32, r15'⟩, if cmd.msb then 0xffffffff#32 else 0#32, r27', false, none⟩
  have hPro2 := coreIoExec_of_slBlock 2 0x0504 13 _ st3 m1 [] dec_fgPro2
    hld3 rfl rfl rfl (by
      dsimp only [st3, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨⟨by decide, by decide⟩, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st3, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPro2
  refine hPro2.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hs4V : s4.pc = 0x0528#32 ∧ s4.regs.X2 = 0x0f90#32 ∧
      s4.regs.X5 = (pfAddPre (ds.getD 7 0#32) (cs.getD 7 0#32)).1 ∧
      s4.regs.X6 = (pfAddPre (ds.getD 7 0#32) (cs.getD 7 0#32)).2 ∧
      s4.regs.X7 = (pfSubPre (ds.getD 7 0#32) (cs.getD 7 0#32)).2 ∧
      s4.regs.X8 = (pfSubPre (ds.getD 7 0#32) (cs.getD 7 0#32)).1 ∧
      s4.regs.X10 = 0x0f90#32 ∧ s4.gpioMask = (if cmd.msb then 0xffffffff#32 else 0#32) ∧
      s4.eventMask = 7#32 := by
    have h28 : (0x0f90#32 : BitVec 32) + (28 : Int64).toBitVec.setWidth 32 = 0x0fac#32 := by decide
    have h1i : (1 : Int64).toBitVec.setWidth 32 = 1#32 := rfl
    have h7i : (0#32 : BitVec 32) + (7 : Int64).toBitVec.setWidth 32 = 7#32 := by decide
    have hs1' : (1 : Int64).toBitVec.toNat = 1 := rfl
    have hs31 : (31 : Int64).toBitVec.toNat = 31 := rfl
    have hlui : ((524288 : Int64).toBitVec.setWidth 32) <<< 12 = 0x80000000#32 := by decide
    have hpc28 : (0x0504#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 +
        2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 = 0x0528#32 := by decide
    rw [hs4]
    dsimp only [pfSubPre]
    rw [h28, hs1V.2.2.2.2.2, WordMem.readWord_writeWord_ne im (by decide), hd7, h1i, h7i,
      hs1', hs31, hlui, BitVec.zero_add, hpc28]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrdD7 : readWords m1 0x0f90#32 7 = ds.take 7 := by
    rw [hs1V.2.2.2.2.2, readWords_writeWord_outside_c2 _ _ _ _ _ (fun j hj heq => by
      have h1 := congrArg BitVec.toNat heq
      have h2 := bv32_add_const_toNat_c2 (a := 0x0f90#32) (k := 4 * j) (by decide +revert)
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
        h2] at h1; omega)]
    apply List.ext_getElem
    · simp [readWords_length, hdLen]
    · intro k hk1 _
      have hk : k < 7 := by
        rw [readWords_length] at hk1
        exact hk1
      have h1 := readWords_getElem im 0x0f90#32 8 k (by omega) (by decide)
      have h2 : (readWords im 0x0f90#32 8)[k]'(by rw [readWords_length]; omega) =
        ds[k]'(by omega) := by
        simp only [hrdD]
      rw [readWords_getElem im 0x0f90#32 7 k hk (by decide), ← h1, h2, List.getElem_take]
  have hrdC7 : readWords m1 (0x0f90#32 + 64#32) 7 = cs.take 7 := by
    have h64 : (0x0f90#32 : BitVec 32) + 64#32 = 0x0fd0#32 := by decide
    rw [h64, hs1V.2.2.2.2.2, readWords_writeWord_outside_c2 _ _ _ _ _ (fun j hj heq => by
      have h1 := congrArg BitVec.toNat heq
      have h2 := bv32_add_const_toNat_c2 (a := 0x0fd0#32) (k := 4 * j) (by decide +revert)
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
        h2] at h1; omega)]
    apply List.ext_getElem
    · simp [readWords_length, hcLen]
    · intro k hk1 _
      have hk : k < 7 := by
        rw [readWords_length] at hk1
        exact hk1
      have h1 := readWords_getElem im 0x0fd0#32 8 k (by omega) (by decide)
      have h2 : (readWords im 0x0fd0#32 8)[k]'(by rw [readWords_length]; omega) =
        cs[k]'(by omega) := by
        simp only [hrdC]
      rw [readWords_getElem im 0x0fd0#32 7 k hk (by decide), ← h1, h2, List.getElem_take]
  have hLp := fgLoop_exec 7 (ds.take 7) (cs.take 7) s4 m1 0x0f90#32
    (pfAddPre (ds.getD 7 0#32) (cs.getD 7 0#32)).1 (pfSubPre (ds.getD 7 0#32) (cs.getD 7 0#32)).1
    cmd.msb (by omega) (by omega) (by simp [hdLen]) (by simp [hcLen])
    ⟨by decide, by decide, by decide⟩ (by decide) hrdD7 hrdC7 hld4 hnt4 hnp4
    hs4V.1 hs4V.2.2.1 hs4V.2.2.2.2.2.1 hs4V.2.2.2.2.2.2.1 hs4V.2.2.2.2.2.2.2.1 hs4V.2.2.2.2.2.2.2.2
  rw [hfOutTake, hgOutTake]
  refine hLp.bind fun s5 m5 hPost5 => ?_
  rcases hpa : pfAddLoop (ds.take 7) (cs.take 7) (pfAddPre (ds.getD 7 0#32) (cs.getD 7 0#32)).1
    with ⟨gLo7, gC7⟩
  rcases hps : pfSubLoop (ds.take 7) (cs.take 7) (pfSubPre (ds.getD 7 0#32) (cs.getD 7 0#32)).1
    with ⟨fLo7, fB7⟩
  rw [hpa] at hPost5 hgLen7 hfOut7 hgOut7
  rw [hps] at hPost5 hfLen7 hfOut7 hgOut7
  dsimp only at hPost5 hfLen7 hgLen7 hfOut7 hgOut7
  rcases hPost5 with ⟨hrdF7, hrdG7, hFr5, hld5, hnt5, hnp5, hpc5, hx2_5, hx5_5, hx6_5, hx7_5,
    hx8_5, hx10_5, hx26_5, hx27_5⟩
  rw [hs4V.2.1] at hx2_5
  rw [hs4V.2.2.2.1] at hx6_5
  rw [hs4V.2.2.2.2.1] at hx7_5
  rw [hs4V.2.2.2.2.2.2.2.1] at hx26_5
  have hBr1 := coreIoExec_branch 2 0x056c 2 .x27 .x0 18 4 0x057e#32 0x0570#32 s5 m5
    chk_fgBltz (by decide) (by decide) hld5 hnt5 hnp5 hpc5
  refine hBr1.bind fun s6 m6 ⟨hs6, hm6, hld6, hnt6, hnp6⟩ => ?_
  subst m6
  have hpc6 : s6.pc = 0x0570#32 := by
    simp only [hs6, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hx27_5]
    decide
  rcases s6 with ⟨pc6,
    ⟨r1'', r2'', r3'', r4'', r5'', r6'', r7'', r8'', r9'', r10'', r11'', r12'', r13'', r14'',
      r15''⟩,
    r26'', r27'', tr6, pwb6⟩
  have hs6Eq : pc6 = 0x0570#32 ∧ r2'' = 0x0f90#32 ∧ r5'' = gC7 ∧
      r6'' = (pfAddPre (ds.getD 7 0#32) (cs.getD 7 0#32)).2 ∧
      r7'' = (pfSubPre (ds.getD 7 0#32) (cs.getD 7 0#32)).2 ∧
      r8'' = fB7 ∧ r10'' = 0x0fac#32 ∧
      r26'' = (if cmd.msb then 0xffffffff#32 else 0#32) ∧ r27'' = 0#32 := by
    dsimp only at hpc6
    have hx10' : s5.regs.X10 = 0x0fac#32 := by
      rw [hx10_5]
      decide
    refine ⟨hpc6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := congrArg (fun s => s.regs.X2) hs6
      dsimp only at this
      rwa [hx2_5] at this
    · have := congrArg (fun s => s.regs.X5) hs6
      dsimp only at this
      rwa [hx5_5] at this
    · have := congrArg (fun s => s.regs.X6) hs6
      dsimp only at this
      rwa [hx6_5] at this
    · have := congrArg (fun s => s.regs.X7) hs6
      dsimp only at this
      rwa [hx7_5] at this
    · have := congrArg (fun s => s.regs.X8) hs6
      dsimp only at this
      rwa [hx8_5] at this
    · have := congrArg (fun s => s.regs.X10) hs6
      dsimp only at this
      rwa [hx10'] at this
    · have := congrArg (fun s => s.gpioMask) hs6
      dsimp only at this
      rwa [hx26_5] at this
    · have := congrArg (fun s => s.eventMask) hs6
      dsimp only at this
      rwa [hx27_5] at this
  rcases hs6Eq with ⟨hpc6', hr2'', hr5'', hr6'', hr7'', hr8'', hr10'', hr26'', hr27''⟩
  dsimp only at hnt6 hnp6
  subst tr6
  subst pwb6
  subst hpc6'
  subst r2''
  subst r5''
  subst r6''
  subst r7''
  subst r8''
  subst r10''
  subst r26''
  subst r27''
  let st6 : BioCoreState :=
    ⟨0x0570#32, ⟨r1'', 0x0f90#32, r3'', r4'', gC7,
      (pfAddPre (ds.getD 7 0#32) (cs.getD 7 0#32)).2,
      (pfSubPre (ds.getD 7 0#32) (cs.getD 7 0#32)).2, fB7, r9'', 0x0fac#32, r11'', r12'', r13'',
      r14'', r15''⟩, if cmd.msb then 0xffffffff#32 else 0#32, 0#32, false, none⟩
  have hTop := coreIoExec_of_slBlock 2 0x0570 4 _ st6 m5 [] dec_fgTop
    hld6 rfl rfl rfl (by
      dsimp only [st6, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨trivial, trivial, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
        trivial⟩)
  dsimp only [st6, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hTop
  refine hTop.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  have hs7V : s7.pc = 0x057c#32 ∧ s7.regs.X2 = 0x0f90#32 ∧
      s7.regs.X9 = (pfAddPre (ds.getD 7 0#32) (cs.getD 7 0#32)).2 + gC7 ∧
      s7.regs.X10 = 0x0fac#32 ∧
      s7.regs.X13 = (pfSubPre (ds.getD 7 0#32) (cs.getD 7 0#32)).2 - fB7 ∧
      s7.gpioMask = (if cmd.msb then 0xffffffff#32 else 0#32) ∧ s7.eventMask = 0#32 ∧
      m7 = (m5.writeWord ((0x0fcc#32 : BitVec 32).extractLsb' 2 10)
              ((pfSubPre (ds.getD 7 0#32) (cs.getD 7 0#32)).2 - fB7)).writeWord
              ((0x0fec#32 : BitVec 32).extractLsb' 2 10)
              ((pfAddPre (ds.getD 7 0#32) (cs.getD 7 0#32)).2 + gC7) := by
    have h32 : (0x0fac#32 : BitVec 32) + (32 : Int64).toBitVec.setWidth 32 = 0x0fcc#32 := by decide
    have h64 : (0x0fac#32 : BitVec 32) + (64 : Int64).toBitVec.setWidth 32 = 0x0fec#32 := by decide
    rw [hs7, hm7]
    dsimp only
    rw [h32, h64]
    exact ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hJp := coreIoExec_jal 2 0x057c .x0 (-40) 2 0x057e#32 0x0554#32 s7 m7
    chk_fgJpush (by decide) (by decide) hld7 hnt7 hnp7 hs7V.1
  refine hJp.bind fun s8 m8 ⟨hs8, hm8, hld8, hnt8, hnp8⟩ => ?_
  subst m8
  rw [hfOut7, hgOut7]
  have hPush7 := fgPush_exec s8 m7 0x0fac#32
    ((pfSubPre (ds.getD 7 0#32) (cs.getD 7 0#32)).2 - fB7)
    ((pfAddPre (ds.getD 7 0#32) (cs.getD 7 0#32)).2 + gC7)
    cmd.msb 0 (by omega) hld8 hnt8 hnp8 (by rw [hs8])
    (by rw [hs8]; exact hs7V.2.2.1) (by rw [hs8]; exact hs7V.2.2.2.1)
    (by rw [hs8]; exact hs7V.2.2.2.2.1) (by rw [hs8]; exact hs7V.2.2.2.2.2.1)
    (by rw [hs8]; exact hs7V.2.2.2.2.2.2.1)
  refine hPush7.bind fun s9 m9 ⟨hm9, hld9, hnt9, hnp9, hpc9, hx2_9, _, _, _, _, _, _, hx27_9⟩ => ?_
  subst m9
  rw [hs8] at hx2_9
  dsimp only [X25519_1Bio.setSReg] at hx2_9
  rw [hs7V.2.1] at hx2_9
  have hpc9' : s9.pc = 0x056c#32 := by simpa using hpc9
  have hx27_9' : s9.eventMask = (-1#32 : BitVec 32) := by simpa using hx27_9
  have hBr2 := coreIoExec_branch 2 0x056c 2 .x27 .x0 18 4 0x057e#32 0x0570#32 s9 m7
    chk_fgBltz (by decide) (by decide) hld9 hnt9 hnp9 hpc9'
  refine hBr2.bind fun s10 m10 ⟨hs10, hm10, hld10, hnt10, hnp10⟩ => ?_
  subst m10
  have hpc10 : s10.pc = 0x057e#32 := by
    simp only [hs10, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hx27_9']
    decide
  have hx2_10 : s10.regs.X2 = 0x0f90#32 := by
    rw [hs10]
    exact hx2_9
  rcases s10 with ⟨pc10,
    ⟨r1a, r2a, r3a, r4a, r5a, r6a, r7a, r8a, r9a, r10a, r11a, r12a, r13a, r14a, r15a⟩,
    r26a, r27a, tr10, pwb10⟩
  dsimp only at hnt10 hnp10 hpc10 hx2_10
  subst tr10
  subst pwb10
  subst hpc10
  subst r2a
  let st10 : BioCoreState :=
    ⟨0x057e#32,
      ⟨r1a, 0x0f90#32, r3a, r4a, r5a, r6a, r7a, r8a, r9a, r10a, r11a, r12a, r13a, r14a, r15a⟩,
     r26a, r27a, false, none⟩
  have hMulPre := coreIoExec_of_slBlock 2 0x057e 7 _ st10 m7 [] dec_fgMulPre
    hld10 rfl rfl rfl (by
      dsimp only [st10, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st10, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMulPre
  refine hMulPre.bind fun s11 m11 ⟨hs11, hm11, hld11, hnt11, hnp11⟩ => ?_
  subst m11
  have hs11V : s11.pc = 0x058c#32 ∧ s11.regs.X2 = 0x0f90#32 ∧
      s11.regs.X10 = 0x0f90#32 ∧ s11.regs.X11 = 0x0fb0#32 ∧ s11.regs.X12 = 0x0fd0#32 := by
    rw [hs11]
    dsimp only
    exact ⟨by decide, rfl, by decide, by decide, by decide⟩
  have hCallMul := coreIoExec_jal 2 0x058c .x1 (-1316) 2 0x058e#32 0x0068#32 s11 m7
    chk_fgCallMul (by decide) (by decide) hld11 hnt11 hnp11 hs11V.1
  refine hCallMul.bind fun s12 m12 ⟨hs12, hm12, hld12, hnt12, hnp12⟩ => ?_
  subst m12
  have hrdF8 : readWords m7 0x0fb0#32 8 = pfSub8Words ds cs := by
    dsimp only [pfSub8Words]
    rw [hps, hs7V.2.2.2.2.2.2.2]
    exact readWords_m7_combine m5 0x0fb0#32 fLo7 _ _ _ hfLen7 (by decide)
      (by rwa [show (0x0f90#32 : BitVec 32) + 32#32 = 0x0fb0#32 by decide] at hrdF7)
      (fun k hk => by
        have h2 := bv32_add_const_toNat_c2 (a := 0x0fb0#32) (k := 4 * k)
          (by show 0x0fb0 + 4 * k < 2 ^ 32; omega)
        constructor <;> (
          intro h
          have h1 := congrArg BitVec.toNat h
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2] at h1
          omega))
      (by
        rw [show (0x0fb0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 7) = 0x0fcc#32 by decide,
          WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_same])
  have hrdG8 : readWords m7 0x0fd0#32 8 = pfAdd8Words ds cs := by
    dsimp only [pfAdd8Words]
    rw [hpa, hs7V.2.2.2.2.2.2.2]
    exact readWords_m7_combine m5 0x0fd0#32 gLo7 _ _ _ hgLen7 (by decide)
      (by rwa [show (0x0f90#32 : BitVec 32) + 64#32 = 0x0fd0#32 by decide] at hrdG7)
      (fun k hk => by
        have h2 := bv32_add_const_toNat_c2 (a := 0x0fd0#32) (k := 4 * k)
          (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
        constructor <;> (
          intro h
          have h1 := congrArg BitVec.toNat h
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2] at h1
          omega))
      (by
        rw [show (0x0fd0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 7) = 0x0fec#32 by decide,
          WordMem.readWord_writeWord_same])
  have hMul := feMul_exec 2 s12 m7 0x0f90#32 0x0f90#32 0x0fb0#32 0x0fd0#32 0x058e#32
    (pfSub8Words ds cs) (pfAdd8Words ds cs)
    (pfSub8Words_spec ds cs hdLen hcLen).1 (pfAdd8Words_spec ds cs hdLen hcLen).1
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    (Or.inl (by decide)) ⟨by decide, by decide⟩ (by decide) (Or.inr (by decide))
    ⟨by decide, by decide⟩ (Or.inr (by decide)) hrdF8 hrdG8 (by decide)
    hld12 hnt12 hnp12 (by rw [hs12]; rfl) (by rw [hs12]; rfl)
    (by rw [hs12]; exact hs11V.2.1) (by rw [hs12]; exact hs11V.2.2.1)
    (by rw [hs12]; exact hs11V.2.2.2.1) (by rw [hs12]; exact hs11V.2.2.2.2)
  refine hMul.bind fun s13 m13 ⟨hrdZ, hFrM, hld13, hnt13, hnp13, hpc13, hx2_13, _⟩ => ?_
  have hRaM13 : m13.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = retPc := by
    rw [hFrM _ (by decide) (by decide), hs7V.2.2.2.2.2.2.2,
      WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_ne _ (by decide),
      hFr5 _ (by decide) (by decide), hs1V.2.2.2.2.2, WordMem.readWord_writeWord_same]
  have hLwRa := coreIoExec_of_slBlock 2 0x058e 1 _ s13 m13 [] dec_fgLwRa
    hld13 hnt13 hnp13 hpc13 (by
      dsimp only [SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      rw [hx2_13]; exact ⟨⟨by decide, by decide⟩, trivial⟩)
  dsimp only [evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLwRa
  refine hLwRa.bind fun s14 m14 ⟨hs14, hm14, hld14, hnt14, hnp14⟩ => ?_
  subst m14
  have hs14V : s14.pc = 0x0590#32 ∧ s14.regs.X1 = retPc ∧ s14.regs.X2 = 0x0f90#32 := by
    have h100 : (0x0f90#32 : BitVec 32) + (100 : Int64).toBitVec.setWidth 32 = 0x0ff4#32 := by
      decide
    refine ⟨by rw [hs14]; dsimp only; rw [hpc13]; decide, ?_, by rw [hs14]; exact hx2_13⟩
    rw [hs14]
    dsimp only
    rw [hx2_13, h100, hRaM13]
  have hRet := coreIoExec_ret 2 0x0590 s14 m13 chk_fgRet hld14 hnt14 hnp14 hs14V.1
  refine hRet.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  have hpcRet : s.pc = retPc := by
    rw [hs]
    dsimp only
    rw [hs14V.2.1]
    simpa [BitVec.ofNat_toNat] using bv32_even_and_not1 hretEven retPc.isLt
  have hF0 : m13.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
      im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) := by
    rw [hFrM _ (by decide) (by decide), hs7V.2.2.2.2.2.2.2,
      WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_ne _ (by decide),
      hFr5 _ (by decide) (by decide), hs1V.2.2.2.2.2, WordMem.readWord_writeWord_ne _ (by decide)]
  have hF8 : m13.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) =
      im.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) := by
    rw [hFrM _ (by decide) (by decide), hs7V.2.2.2.2.2.2.2,
      WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_ne _ (by decide),
      hFr5 _ (by decide) (by decide), hs1V.2.2.2.2.2, WordMem.readWord_writeWord_ne _ (by decide)]
  exact ⟨hrdZ, hF0, hF8, hld, hnt', hnp', hpcRet, by rw [hs]; exact hs14V.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
