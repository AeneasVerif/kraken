/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.ProtocolChain
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrSync
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrMem
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrField
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrFieldExt
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrMul2Master
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrMul2Helper
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrSqrCompact
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrSqrC2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrSafeGcdC1
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrDivstepsC2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrDePC2

/-!
# Shared Per-Core Driver Helpers & Trace Projection Lemmas (`Ecdh4Bio.DriverKit`)

Common proof infrastructure shared across `Core0Driver`, `Core1Driver`, `Core2Driver`, and
`Core3Driver`:
1. `Fe8` ↔ `w8OfNat` / `mul2HWords` / `ecdh4MontRedVal` exact word-level bridge lemmas.
2. Stack-slot framing helpers (`imemReadFe8_of_agreeOutside`, `imemReadWord_of_agreeOutside`,
   `imemReadWords_of_agreeOutside`) and `.rodata` constant readers (`const_r_mod_p`,
   `const_r2_mod_p`, `const_e0_mont`, `const_e0_fin`).
3. `stripPureOps` and `CoreStepSpec.pubObs` projection lemmas for every verified subroutine
   trace (pure routines strip to `[]`, IO routines strip to their exact `ProtocolChain` ops,
   and `pubObs` is 100% secret-independent!).
4. `coreObsIoExec_irrel_word`: lifts Core 0's middle execution (`0x0014..0x0200`) over arbitrary
   runtime `S_TSTART` (`x31`) cycle-counter values stored at `0x0de4`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. `Fe8` ↔ `w8OfNat` / `mul2HWords` / `montRed8LazyVal` Bridge -/

theorem montRed8LazyVal_eq_ecdh4MontRedVal (T : Nat) :
    montRed8LazyVal T = ecdh4MontRedVal T := rfl

theorem ecdh4WordsVal_inj : ∀ {xs ys : List (BitVec 32)},
    xs.length = ys.length → ecdh4WordsVal xs = ecdh4WordsVal ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hval => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [ecdh4WordsVal] at hval
    have hxLt := x.isLt
    have hyLt := y.isLt
    have hxy : x.toNat = y.toNat := by omega
    have hrest : ecdh4WordsVal xs = ecdh4WordsVal ys := by omega
    rw [BitVec.eq_of_toNat_eq hxy, ecdh4WordsVal_inj hlen hrest]

theorem ecdh4WordsVal_eq_evalWords32 (ws : List (BitVec 32)) :
    ecdh4WordsVal ws = evalWords32 ws := by
  induction ws with
  | nil => rfl
  | cons w tl ih => simp [ecdh4WordsVal, evalWords32, LimbGrind.evalRadix, ih]

theorem fe8_val_eq_ecdh4WordsVal (x : Fe8) : x.val = ecdh4WordsVal x.toList := by
  simp only [Fe8.val, Fe8.toList, ecdh4WordsVal]
  omega

theorem fe8_toList_eq_w8OfNat (x : Fe8) : x.toList = w8OfNat x.val := by
  apply ecdh4WordsVal_inj
  · simp [Fe8.toList, w8OfNat, ecdh4NatToWords32_length]
  · rw [← fe8_val_eq_ecdh4WordsVal, w8OfNat, ecdh4WordsVal_natToWords32 8 x.val x.val_lt]

theorem fe8_eq_of_val_eq {x y : Fe8} (h : x.val = y.val) : x = y := by
  have hl : x.toList = y.toList := by rw [fe8_toList_eq_w8OfNat, fe8_toList_eq_w8OfNat, h]
  cases x
  cases y
  simp only [Fe8.toList, List.cons.injEq, and_true] at hl
  rcases hl with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  subst h0 h1 h2 h3 h4 h5 h6 h7
  rfl

theorem imemReadWords_eq_w8OfNat (im : Imem) (p : BitVec 32) :
    imemReadWords im p 8 = w8OfNat (imemReadFe8 im p).val := by
  rw [← fe8_toList_eq_w8OfNat, imemReadFe8_toList]

theorem mul2HelperWords_eq_mul2HWords (a b : Fe8) :
    mul2HelperWords a.l4 a.l5 a.l6 a.l7 b.toList = mul2HWords a.val b.val := by
  have hlen : (mul2HelperWords a.l4 a.l5 a.l6 a.l7 b.toList).length = 12 :=
    mul2HelperLoop_length _ _ _ _ _ _ _ _ b.toList
  have hval := evalWords32_mul2HelperWords a.l4 a.l5 a.l6 a.l7 b.toList
  have hlo4 : a.l0.toNat + 2 ^ 32 * a.l1.toNat + 2 ^ 64 * a.l2.toNat + 2 ^ 96 * a.l3.toNat <
      2 ^ 128 := by
    have h0 := a.l0.isLt
    have h1 := a.l1.isLt
    have h2 := a.l2.isLt
    have h3 := a.l3.isLt
    have b1 : a.l0.toNat + 2 ^ 32 * a.l1.toNat < 2 ^ 64 := by
      have : 2 ^ 32 * a.l1.toNat ≤ 2 ^ 32 * (2 ^ 32 - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have b2 : a.l0.toNat + 2 ^ 32 * a.l1.toNat + 2 ^ 64 * a.l2.toNat < 2 ^ 96 := by
      have : 2 ^ 64 * a.l2.toNat ≤ 2 ^ 64 * (2 ^ 32 - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have b3 : 2 ^ 96 * a.l3.toNat ≤ 2 ^ 96 * (2 ^ 32 - 1) := Nat.mul_le_mul_left _ (by omega)
    have h128 : 2 ^ 96 + 2 ^ 96 * (2 ^ 32 - 1) = 2 ^ 128 := by decide
    omega
  have hdiv : a.val / 2 ^ 128 =
      a.l4.toNat + 2 ^ 32 * a.l5.toNat + 2 ^ 64 * a.l6.toNat + 2 ^ 96 * a.l7.toNat := by
    have hsplit : a.val =
        (a.l0.toNat + 2 ^ 32 * a.l1.toNat + 2 ^ 64 * a.l2.toNat + 2 ^ 96 * a.l3.toNat) +
        (a.l4.toNat + 2 ^ 32 * a.l5.toNat + 2 ^ 64 * a.l6.toNat + 2 ^ 96 * a.l7.toNat) *
          2 ^ 128 := by
      unfold Fe8.val
      have p1 : 2 ^ 160 = 2 ^ 32 * 2 ^ 128 := by decide
      have p2 : 2 ^ 192 = 2 ^ 64 * 2 ^ 128 := by decide
      have p3 : 2 ^ 224 = 2 ^ 96 * 2 ^ 128 := by decide
      rw [p1, p2, p3]
      simp only [Nat.add_mul, Nat.mul_assoc]
      ac_rfl
    rw [hsplit, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 128), Nat.div_eq_of_lt hlo4,
      Nat.zero_add]
  have hprodLt : (a.val / 2 ^ 128) * b.val < 2 ^ (32 * 12) := by
    have ha128 : a.val / 2 ^ 128 < 2 ^ 128 := by
      have := a.val_lt
      have h256 : 2 ^ 256 = 2 ^ 128 * 2 ^ 128 := by decide
      rw [h256] at this
      exact Nat.div_lt_of_lt_mul this
    have hb := b.val_lt
    have h384 : 2 ^ (32 * 12) = 2 ^ 128 * 2 ^ 256 := by decide
    rw [h384]
    exact Nat.mul_lt_mul'' ha128 hb
  have hhorner : a.l4.toNat + 2 ^ 32 * (a.l5.toNat + 2 ^ 32 * (a.l6.toNat + 2 ^ 32 * a.l7.toNat)) =
      a.val / 2 ^ 128 := by
    rw [hdiv]
    omega
  apply ecdh4WordsVal_inj
  · rw [hlen, mul2HWords, ecdh4NatToWords32_length]
  · rw [ecdh4WordsVal_eq_evalWords32, hval, ← ecdh4WordsVal_eq_evalWords32,
      ← fe8_val_eq_ecdh4WordsVal, hhorner, mul2HWords,
      ecdh4WordsVal_natToWords32 12 ((a.val / 2 ^ 128) * b.val) hprodLt]

theorem m2hWords_eq_fe8 (a b : Fe8) :
    [a.l4, a.l5, a.l6, a.l7, b.l0, b.l1, b.l2, b.l3, b.l4, b.l5, b.l6, b.l7] =
      m2hWords a.val b.val := by
  unfold m2hWords
  rw [← fe8_toList_eq_w8OfNat a, ← fe8_toList_eq_w8OfNat b]
  rfl

/-! ## 2. Stack Framing & `.rodata` Constant Readers -/

theorem imemReadWord_of_agreeOutside {im₀ im₁ : Imem} {lo hi w : Nat}
    (h : imemAgreeOutside im₀ im₁ lo hi) (hw : w < 1024) (hout : w < lo ∨ hi ≤ w) :
    im₁.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w) :=
  h w hw hout

theorem imemReadFe8_of_agreeOutside {im₀ im₁ : Imem} {lo hi : Nat} {p : BitVec 32}
    (h : imemAgreeOutside im₀ im₁ lo hi)
    (hpAl : p.toNat % 4 = 0) (hpFit : p.toNat + 32 ≤ 0x1000)
    (hdisj : p.toNat / 4 + 8 ≤ lo ∨ hi ≤ p.toNat / 4) :
    imemReadFe8 im₁ p = imemReadFe8 im₀ p := by
  have hrw : ∀ k < 8,
      im₁.readWord (BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4)) =
      im₀.readWord (BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4)) := by
    intro k hk
    have hidx : (p + BitVec.ofNat 32 (4 * k)).toNat / 4 = p.toNat / 4 + k := by
      rw [bv32_add_const_toNat (by omega)]
      omega
    rw [hidx]
    exact h (p.toNat / 4 + k) (by omega) (by omega)
  unfold imemReadFe8
  have h0 := hrw 0 (by decide)
  have h1 := hrw 1 (by decide)
  have h2 := hrw 2 (by decide)
  have h3 := hrw 3 (by decide)
  have h4 := hrw 4 (by decide)
  have h5 := hrw 5 (by decide)
  have h6 := hrw 6 (by decide)
  have h7 := hrw 7 (by decide)
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem fin3_cases (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by
  rcases b with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr rfl)

private theorem imemReadFe8_of_loaded_rodata (cid : CoreId) {im : Imem}
    (him : ImemMatchesImage im (imgOfCore cid)) (baseWord : Nat) (expected : Nat)
    (hfit : baseWord + 8 ≤ (imemWordsOfImage (imgOfCore cid)).length)
    (hchk : (List.range 8).all (fun k =>
      (imemWordsOfImage (imgOfCore cid)).getD (baseWord + k) 0#32 ==
        limb32 expected k) = true)
    (hexp : expected < 2 ^ 256) :
    (imemReadFe8 im (BitVec.ofNat 32 (4 * baseWord))).val = expected := by
  have hword : ∀ k (hk : k < 8),
      im.readWord (BitVec.ofNat 10 ((BitVec.ofNat 32 (4 * baseWord) +
        BitVec.ofNat 32 (4 * k)).toNat / 4)) =
        limb32 expected k := by
    intro k hk
    have hlen1024 : (imemWordsOfImage (imgOfCore cid)).length ≤ 1024 := by
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide +kernel
    have hidx : (BitVec.ofNat 32 (4 * baseWord) + BitVec.ofNat 32 (4 * k)).toNat / 4 = baseWord +
      k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hidx, him (baseWord + k) (by omega)]
    have hmem := List.all_eq_true.mp hchk k (List.mem_range.mpr hk)
    simp only [beq_iff_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by
        omega : baseWord +
          k < (imemWordsOfImage (imgOfCore cid)).length),
      Option.getD_some] at hmem
    exact hmem
  have h0 := hword 0 (by decide)
  have h1 := hword 1 (by decide)
  have h2 := hword 2 (by decide)
  have h3 := hword 3 (by decide)
  have h4 := hword 4 (by decide)
  have h5 := hword 5 (by decide)
  have h6 := hword 6 (by decide)
  have h7 := hword 7 (by decide)
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  rw [fe8_val_eq_ecdh4WordsVal]
  unfold imemReadFe8 Fe8.toList
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hlim : [limb32 expected 0, limb32 expected 1, limb32 expected 2, limb32 expected 3,
      limb32 expected 4, limb32 expected 5, limb32 expected 6, limb32 expected 7] =
      ecdh4NatToWords32 8 expected := by
    simp only [limb32, ecdh4NatToWords32, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.div_div_eq_div_mul]
  rw [hlim, ecdh4WordsVal_natToWords32 8 expected hexp]

theorem c0_rodata_r {im : Imem} (him : ImemMatchesImage im (imgOfCore 0)) :
    (imemReadFe8 im 0x0d30#32).val = ecdh4R :=
  imemReadFe8_of_loaded_rodata 0 him 844 ecdh4R (by decide +kernel) (by decide +kernel) ecdh4R_lt

theorem c0_rodata_r2 {im : Imem} (him : ImemMatchesImage im (imgOfCore 0)) :
    (imemReadFe8 im 0x0d50#32).val = ecdh4R2 :=
  imemReadFe8_of_loaded_rodata 0 him 852 ecdh4R2 (by decide +kernel) (by decide +kernel) ecdh4R2_lt

theorem c2_rodata_e0_mont {im : Imem} (him : ImemMatchesImage im (imgOfCore 2)) :
    (imemReadFe8 im 0x0dc0#32).val = constE0Mont :=
  imemReadFe8_of_loaded_rodata 2 him 880 constE0Mont (by decide +kernel) (by decide +kernel)
    (by decide)

theorem c2_rodata_e0_fin {im : Imem} (him : ImemMatchesImage im (imgOfCore 2)) :
    (imemReadFe8 im 0x0de0#32).val = constE0Fin :=
  imemReadFe8_of_loaded_rodata 2 him 888 constE0Fin (by decide +kernel) (by decide +kernel)
    (by decide)

theorem c3_rodata_r {im : Imem} (him : ImemMatchesImage im (imgOfCore 3)) :
    (imemReadFe8 im 0x0d64#32).val = ecdh4R :=
  imemReadFe8_of_loaded_rodata 3 him 857 ecdh4R (by decide +kernel) (by decide +kernel) ecdh4R_lt

theorem c3_rodata_r2 {im : Imem} (him : ImemMatchesImage im (imgOfCore 3)) :
    (imemReadFe8 im 0x0d84#32).val = ecdh4R2 :=
  imemReadFe8_of_loaded_rodata 3 him 865 ecdh4R2 (by decide +kernel) (by decide +kernel) ecdh4R2_lt

/-! ## 3. `stripPureOps` & `CoreStepSpec.pubObs` Projection Lemmas -/

theorem stripPureOps_append (a b : List CoreStepSpec) :
    stripPureOps (a ++ b) = stripPureOps a ++ stripPureOps b := by
  induction a with
  | nil => rfl
  | cons s tl ih =>
    simp only [List.cons_append, stripPureOps]
    cases isIoStep s.2.2 <;> simp [ih]

theorem stripPureOps_pureStepsOfLeak (L : LeakTrace 32) :
    stripPureOps (pureStepsOfLeak L) = [] := by
  unfold pureStepsOfLeak
  induction obsTraceOfLeak L with
  | nil => rfl
  | cons o tl ih => simp [stripPureOps, isIoStep, ih]

theorem stripPureOps_feAddC3 (outPtr xPtr yPtr ra : BitVec 32) :
    stripPureOps (feAddC3Trace outPtr xPtr yPtr ra) = [] :=
  stripPureOps_pureStepsOfLeak _

theorem stripPureOps_feSub (subBase foldBase outPtr xPtr yPtr ra : BitVec 32) :
    stripPureOps (feSubTrace subBase foldBase outPtr xPtr yPtr ra) = [] :=
  stripPureOps_pureStepsOfLeak _

theorem stripPureOps_feFreeze (freezeBase foldBase outPtr xPtr ra : BitVec 32) :
    stripPureOps (feFreezeTrace freezeBase foldBase outPtr xPtr ra) = [] :=
  stripPureOps_pureStepsOfLeak _

theorem stripPureOps_montRed8 (redBase foldBase sp0 outPtr savedRa : BitVec 32) :
    stripPureOps (montRed8LazyTrace redBase foldBase sp0 outPtr savedRa) = [] := by
  unfold montRed8LazyTrace
  exact stripPureOps_pureStepsOfLeak _

theorem stripPureOps_zeroW (subrBase dstPtr ra : BitVec 32) (n : Nat) :
    stripPureOps (zeroWTrace subrBase dstPtr ra n) = [] :=
  stripPureOps_pureStepsOfLeak _

theorem stripPureOps_isZeroMask (subrBase ptr ra : BitVec 32) :
    stripPureOps (isZeroMaskTrace subrBase ptr ra) = [] :=
  stripPureOps_pureStepsOfLeak _

private theorem stripPureOps_nil_of_pure (pc : BitVec 32) (m : Option (Bool × BitVec 32 × Nat))
    (tl : List CoreStepSpec) : stripPureOps ((pc, m, .pure) :: tl) = stripPureOps tl := rfl

private theorem stripPureOps_nil_local : stripPureOps [] = [] := rfl

theorem stripPureOps_feCnegP (basePc : Nat) (outPtr xPtr : BitVec 32) :
    stripPureOps (feCnegPTrace basePc outPtr xPtr) = [] := by
  simp only [feCnegPTrace, feCnegPTrace1, feCnegPTrace2, feCnegPTrace3, stripPureOps_append,
    stripPureOps_nil_of_pure, stripPureOps_nil_local, List.append_nil]

theorem stripPureOps_feDbl (basePc : Nat) (outPtr xPtr : BitVec 32) :
    stripPureOps (feDblTrace basePc outPtr xPtr) = [] := by
  simp only [feDblTrace, feDblTrace1, feDblTrace2, feDblTrace3, feDblTrace4, stripPureOps_append,
    stripPureOps_nil_of_pure, stripPureOps_nil_local, List.append_nil]

theorem stripPureOps_copyW (basePc : Nat) (src dst : BitVec 32) (n : Nat) :
    stripPureOps (copyWTrace basePc src dst n) = [] := by
  have hlp : ∀ n s d, stripPureOps (copyWLoopTrace basePc s d n) = [] := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro s d
      simp only [copyWLoopTrace, stripPureOps_append, stripPureOps_nil_of_pure,
        stripPureOps_nil_local, ih, List.append_nil]
  simp only [copyWTrace, stripPureOps_append, stripPureOps_nil_of_pure, stripPureOps_nil_local,
    hlp, List.append_nil]

theorem stripPureOps_copy8 (c8Pc cwPc : Nat) (src dst : BitVec 32) :
    stripPureOps (copy8Trace c8Pc cwPc src dst) = [] := by
  simp only [copy8Trace, stripPureOps_append, stripPureOps_nil_of_pure, stripPureOps_nil_local,
    stripPureOps_copyW, List.append_nil]

theorem stripPureOps_cmovW (basePc : Nat) (dst src : BitVec 32) (n : Nat) :
    stripPureOps (cmovWTrace basePc dst src n) = [] := by
  have hlp : ∀ n d s, stripPureOps (cmovWLoopTrace basePc d s n) = [] := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro d s
      simp only [cmovWLoopTrace, stripPureOps_append, stripPureOps_nil_of_pure,
        stripPureOps_nil_local, ih, List.append_nil]
  simp only [cmovWTrace, stripPureOps_append, stripPureOps_nil_of_pure, stripPureOps_nil_local,
    hlp, List.append_nil]

theorem stripPureOps_cmov8 (c8Pc cmPc : Nat) (dst src : BitVec 32) :
    stripPureOps (cmov8Trace c8Pc cmPc dst src) = [] := by
  simp only [cmov8Trace, stripPureOps_append, stripPureOps_nil_of_pure, stripPureOps_nil_local,
    stripPureOps_cmovW, List.append_nil]

theorem stripPureOps_feSqrCompact (basePc : Nat) (redBase foldBase sp0 outPtr xPtr ra : BitVec 32) :
    stripPureOps (feSqrCompactTrace basePc redBase foldBase sp0 outPtr xPtr ra) = [] := by
  have hsteps : ∀ ss pc sp1, stripPureOps (sqcStepsTrace basePc sp1 pc ss) = [] := by
    intro ss
    induction ss with
    | nil => intro _ _; rfl
    | cons s tl ih =>
      intro pc sp1
      cases s <;>
        simp only [sqcStepsTrace, sqcStepTrace, sqcAccTrace, sqcFinOddTrace, sqcAccOddTrace,
          sqcFinEvenTrace, stripPureOps_append, stripPureOps_nil_of_pure, stripPureOps_nil_local,
          ih, List.append_nil]
  simp only [feSqrCompactTrace, feSqrCompactPreRedTrace, stripPureOps_append,
    stripPureOps_nil_of_pure, stripPureOps_nil_local, hsteps, stripPureOps_montRed8,
    List.append_nil]

theorem stripPureOps_feSqrC2 (sp0 outPtr inPtr : BitVec 32) :
    stripPureOps (feSqrC2Trace sp0 outPtr inPtr) = [] := by
  have hsteps : ∀ ss pc sp1, stripPureOps (c2StepsTrace pc sp1 ss) = [] := by
    intro ss
    induction ss with
    | nil => intro _ _; rfl
    | cons s tl ih =>
      intro pc sp1
      cases s <;>
        simp only [c2StepsTrace, c2StepTrace, stripPureOps_append, stripPureOps_nil_of_pure,
          stripPureOps_nil_local, ih, List.append_nil]
  simp only [feSqrC2Trace, c2SqrCombaTrace, c2SqrRedTrace, c2RedM345Trace, c2RedM67Trace,
    c2RedU0Trace, c2RedU1Trace, c2RedU2Trace, c2RedU3Trace, c2RedU4Trace, c2RedU5Trace,
    c2RedU67Trace, c2RedFold1Trace, c2RedFold2Trace, stripPureOps_append,
    stripPureOps_nil_of_pure, stripPureOps_nil_local, hsteps, List.append_nil]

theorem stripPureOps_divstepsNC2 (sp0 : BitVec 32) :
    stripPureOps (divstepsNC2Trace sp0) = [] := by
  have hstep : ∀ pc, stripPureOps (dsStepTrace pc) = [] := fun _ => by
    simp only [dsStepTrace, stripPureOps_nil_of_pure, stripPureOps_nil_local]
  have hlp : ∀ n, stripPureOps (dsLoopTrace n) = [] := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [dsLoopTrace, dsLoopIterTrace, stripPureOps_append, hstep,
        stripPureOps_nil_of_pure, stripPureOps_nil_local, ih, List.append_nil]
  simp only [divstepsNC2Trace, divstepsSwarHalfC2Trace, dsUnpackTrace, stripPureOps_append,
    stripPureOps_nil_of_pure, stripPureOps_nil_local, hlp, List.append_nil]

theorem stripPureOps_sgUpdateDePC2 (outPtr dPtr ePtr : BitVec 32) :
    stripPureOps (sgUpdateDePC2Trace outPtr dPtr ePtr) = [] := by
  have hlp : ∀ n k, stripPureOps (deMacLpTrace outPtr dPtr ePtr k n) = [] := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro k
      simp only [deMacLpTrace, deMacLpIterTrace, stripPureOps_append, stripPureOps_nil_of_pure,
        stripPureOps_nil_local, ih, List.append_nil]
  simp only [sgUpdateDePC2Trace, deMac8C2Trace, dePFoldC2Trace, deFoldPropTrace, deFoldSubQTrace,
    stripPureOps_append, stripPureOps_nil_of_pure, stripPureOps_nil_local, hlp, List.append_nil]

theorem stripPureOps_sgLimb0C1 (fPtr gPtr : BitVec 32) :
    stripPureOps (sgLimb0C1Trace fPtr gPtr) = [] := by
  simp only [sgLimb0C1Trace, stripPureOps_nil_of_pure, stripPureOps_nil_local]

theorem stripPureOps_sgUpdateFgC1 (outPtr fPtr gPtr : BitVec 32) (nu : Nat) :
    stripPureOps (sgUpdateFgC1Trace outPtr fPtr gPtr nu) = [] := by
  have hlp : ∀ n k, stripPureOps (sgUpdateFgLoopTrace outPtr fPtr gPtr k n) = [] := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro k
      simp only [sgUpdateFgLoopTrace, sgUpdateFgJoinTrace, stripPureOps_append,
        stripPureOps_nil_of_pure, stripPureOps_nil_local, ih, List.append_nil]
  simp only [sgUpdateFgC1Trace, stripPureOps_append, stripPureOps_nil_of_pure,
    stripPureOps_nil_local, hlp, List.append_nil]

theorem stripPureOps_push8 (basePc : Nat) (fid : FifoId) (ptr : BitVec 32)
    (ws : List (BitVec 32)) (h8 : ws.length = 8) :
    stripPureOps (push8Trace basePc fid ptr ws) = ws.map (.fifoPush fid) := by
  have hlp : ∀ k p (xs : List (BitVec 32)), xs.length = 2 * k →
      stripPureOps (push8LoopTrace basePc fid p k xs) = xs.map (.fifoPush fid) := by
    intro k
    induction k with
    | zero =>
      intro p xs hx
      cases xs with
      | nil => rfl
      | cons _ _ => simp at hx
    | succ k ih =>
      intro p xs hx
      rcases xs with _ | ⟨w0, _ | ⟨w1, rest⟩⟩
      · simp at hx
      · simp at hx
        omega
      · simp only [push8LoopTrace, stripPureOps, isIoStep,
          Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons,
          ih (p + 8#32) rest (by simp at hx; omega)]
  simp only [push8Trace, stripPureOps_append, stripPureOps, isIoStep, Bool.false_eq_true,
    ↓reduceIte, hlp 4 ptr ws h8, List.append_nil]

theorem stripPureOps_pop8 (basePc : Nat) (fid : FifoId) (ptr : BitVec 32)
    (ws : List (BitVec 32)) (h8 : ws.length = 8) :
    stripPureOps (pop8Trace basePc fid ptr ws) = ws.map (.fifoPop fid) := by
  have hlp : ∀ k p (xs : List (BitVec 32)), xs.length = 2 * k →
      stripPureOps (pop8LoopTrace basePc fid p k xs) = xs.map (.fifoPop fid) := by
    intro k
    induction k with
    | zero =>
      intro p xs hx
      cases xs with
      | nil => rfl
      | cons _ _ => simp at hx
    | succ k ih =>
      intro p xs hx
      rcases xs with _ | ⟨w0, _ | ⟨w1, rest⟩⟩
      · simp at hx
      · simp at hx
        omega
      · simp only [pop8LoopTrace, stripPureOps, isIoStep,
          Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons,
          ih (p + 8#32) rest (by simp at hx; omega)]
  simp only [pop8Trace, stripPureOps_append, stripPureOps, isIoStep, Bool.false_eq_true,
    ↓reduceIte, hlp 4 ptr ws h8, List.append_nil]

theorem stripPureOps_evWait (basePc : Nat) (shAddr mask : BitVec 32) :
    stripPureOps (evWaitTrace basePc shAddr mask) = [.evWait mask] := by
  simp [evWaitTrace, stripPureOps, isIoStep]

theorem stripPureOps_evSet (basePc : Nat) (shAddr : BitVec 32) (mask24 : BitVec 24) :
    stripPureOps (evSetTrace basePc shAddr mask24) = [.evSet mask24] := by
  simp [evSetTrace, stripPureOps, isIoStep]

theorem stripPureOps_evAdvWaitA (basePc : Nat) (shAddr : BitVec 32) (b : Fin 3) :
    stripPureOps (evAdvWaitATrace basePc shAddr (bankSh b)) =
      [.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  rcases fin3_cases b with rfl | rfl | rfl <;>
    simp [evAdvWaitATrace, nextBank, bankSh, evA, evBit, nextBank3, stripPureOps, isIoStep] <;>
    decide

theorem stripPureOps_c3AdvSetA (basePc : Nat) (sp0 : BitVec 32) (b : Fin 3) :
    stripPureOps (c3AdvSetATrace basePc sp0 (bankSh b)) =
      [.evClr (bankMask (next2Bank3 b)), .evSet (1#24 <<< (evA (nextBank3 b)).val)] := by
  rcases fin3_cases b with rfl | rfl | rfl <;>
    simp [c3AdvSetATrace, nextBank, bankSh, bankMask, evA, evBit, nextBank3, next2Bank3,
      stripPureOps, isIoStep] <;> decide

theorem stripPureOps_syncAllC1 (sp0 : BitVec 32) (b : Fin 3) :
    stripPureOps (syncAllC1Trace sp0 (bankSh b)) =
      [.evWait (1#32 <<< (evM2 b).val), .evSet (1#24 <<< (evD b).val),
       .evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  unfold syncAllC1Trace
  simp only [stripPureOps_append, stripPureOps, isIoStep, stripPureOps_evWait,
    stripPureOps_evSet, stripPureOps_evAdvWaitA, List.nil_append, List.cons_append]
  rcases fin3_cases b with rfl | rfl | rfl <;>
    simp [bankSh, evM2, evD, evA, evBit, nextBank3] <;> decide

theorem stripPureOps_syncAllC3 (sp0 : BitVec 32) (b : Fin 3) :
    stripPureOps (syncAllC3Trace sp0 (bankSh b)) =
      [.evSet (1#24 <<< (evM2 b).val), .evWait (1#32 <<< (evD b).val),
       .evClr (bankMask (next2Bank3 b)), .evSet (1#24 <<< (evA (nextBank3 b)).val)] := by
  unfold syncAllC3Trace
  simp only [stripPureOps_append, stripPureOps, isIoStep, stripPureOps_evWait,
    stripPureOps_evSet, stripPureOps_c3AdvSetA, List.nil_append, List.cons_append]
  rcases fin3_cases b with rfl | rfl | rfl <;>
    simp [bankSh, evM2, evD, evA, evBit, nextBank3, next2Bank3, bankMask] <;> decide

theorem pubObs_push8_indep (basePc : Nat) (fid : FifoId) (ptr : BitVec 32)
    (ws₁ ws₂ : List (BitVec 32)) (h1 : ws₁.length = 8) (h2 : ws₂.length = 8) :
    (push8Trace basePc fid ptr ws₁).map CoreStepSpec.pubObs =
      (push8Trace basePc fid ptr ws₂).map CoreStepSpec.pubObs := by
  have hlp : ∀ k p (xs ys : List (BitVec 32)), xs.length = 2 * k → ys.length = 2 * k →
      (push8LoopTrace basePc fid p k xs).map CoreStepSpec.pubObs =
      (push8LoopTrace basePc fid p k ys).map CoreStepSpec.pubObs := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; rfl
    | succ k ih =>
      intro p xs ys hx hy
      rcases xs with _ | ⟨_, _ | ⟨_, rx⟩⟩
      · simp at hx
      · simp at hx
        omega
      · rcases ys with _ | ⟨_, _ | ⟨_, ry⟩⟩
        · simp at hy
        · simp at hy
          omega
        · simp only [push8LoopTrace, List.map_append, List.map_cons, CoreStepSpec.pubObs,
            BioIoOp.commKind, ih (p + 8#32) rx ry (by simp at hx; omega) (by simp at hy; omega)]
  simp only [push8Trace, List.map_append, List.map_cons, hlp 4 ptr ws₁ ws₂ h1 h2]

theorem pubObs_pop8_indep (basePc : Nat) (fid : FifoId) (ptr : BitVec 32)
    (ws₁ ws₂ : List (BitVec 32)) (h1 : ws₁.length = 8) (h2 : ws₂.length = 8) :
    (pop8Trace basePc fid ptr ws₁).map CoreStepSpec.pubObs =
      (pop8Trace basePc fid ptr ws₂).map CoreStepSpec.pubObs := by
  have hlp : ∀ k p (xs ys : List (BitVec 32)), xs.length = 2 * k → ys.length = 2 * k →
      (pop8LoopTrace basePc fid p k xs).map CoreStepSpec.pubObs =
      (pop8LoopTrace basePc fid p k ys).map CoreStepSpec.pubObs := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; rfl
    | succ k ih =>
      intro p xs ys hx hy
      rcases xs with _ | ⟨_, _ | ⟨_, rx⟩⟩
      · simp at hx
      · simp at hx
        omega
      · rcases ys with _ | ⟨_, _ | ⟨_, ry⟩⟩
        · simp at hy
        · simp at hy
          omega
        · simp only [pop8LoopTrace, List.map_append, List.map_cons, CoreStepSpec.pubObs,
            BioIoOp.commKind, ih (p + 8#32) rx ry (by simp at hx; omega) (by simp at hy; omega)]
  simp only [pop8Trace, List.map_append, List.map_cons, hlp 4 ptr ws₁ ws₂ h1 h2]

/-- Exact stripped IO op list emitted by `fe_mul2_helper` on `(a, b)`. -/
noncomputable def mul2HelperIoOps (m2h h2m : FifoId) (a b : Fe8) : List BioIoOp :=
  let H := mul2HWords a.val b.val
  [.fifoPop m2h a.l4, .fifoPop m2h a.l5, .fifoPop m2h a.l6, .fifoPop m2h a.l7,
   .fifoPop m2h b.l0, .fifoPush h2m (H.getD 0 0#32),
   .fifoPop m2h b.l1, .fifoPush h2m (H.getD 1 0#32),
   .fifoPop m2h b.l2, .fifoPush h2m (H.getD 2 0#32),
   .fifoPop m2h b.l3, .fifoPush h2m (H.getD 3 0#32),
   .fifoPop m2h b.l4, .fifoPush h2m (H.getD 4 0#32),
   .fifoPop m2h b.l5, .fifoPush h2m (H.getD 5 0#32),
   .fifoPop m2h b.l6, .fifoPush h2m (H.getD 6 0#32),
   .fifoPop m2h b.l7, .fifoPush h2m (H.getD 7 0#32),
   .fifoPush h2m (H.getD 8 0#32), .fifoPush h2m (H.getD 9 0#32),
   .fifoPush h2m (H.getD 10 0#32), .fifoPush h2m (H.getD 11 0#32)]

/-- Exact stripped IO op list emitted by `fe_mul2` master on `(a, b)`. -/
noncomputable def feMul2IoOps (m2h h2m : FifoId) (a b : Fe8) : List BioIoOp :=
  let H := mul2HWords a.val b.val
  [.fifoPush m2h a.l4, .fifoPush m2h a.l5, .fifoPush m2h a.l6, .fifoPush m2h a.l7,
   .fifoPush m2h b.l0, .fifoPush m2h b.l1, .fifoPush m2h b.l2, .fifoPush m2h b.l3,
   .fifoPush m2h b.l4, .fifoPop h2m (H.getD 0 0#32),
   .fifoPush m2h b.l5, .fifoPop h2m (H.getD 1 0#32),
   .fifoPush m2h b.l6, .fifoPop h2m (H.getD 2 0#32),
   .fifoPush m2h b.l7, .fifoPop h2m (H.getD 3 0#32),
   .fifoPop h2m (H.getD 4 0#32), .fifoPop h2m (H.getD 5 0#32),
   .fifoPop h2m (H.getD 6 0#32), .fifoPop h2m (H.getD 7 0#32),
   .fifoPop h2m (H.getD 8 0#32), .fifoPop h2m (H.getD 9 0#32),
   .fifoPop h2m (H.getD 10 0#32), .fifoPop h2m (H.getD 11 0#32)]

private theorem stripPureOps_wmac (pc : Nat) : stripPureOps (wmacTrace pc) = [] := by
  simp [wmacTrace, stripPureOps, isIoStep]

private theorem stripPureOps_hStep (pc : Nat) (m2h h2m : FifoId) (b out : BitVec 32) :
    stripPureOps (hStepTrace pc m2h h2m b out) = [.fifoPop m2h b, .fifoPush h2m out] := by
  simp [hStepTrace, stripPureOps_append, stripPureOps_wmac, stripPureOps, isIoStep]

private theorem stripPureOps_mul2HelperRot (basePc : Nat) :
    stripPureOps (mul2HelperRotTrace basePc) = [] := by
  simp [mul2HelperRotTrace, stripPureOps, isIoStep]

private theorem stripPureOps_mul2HelperLoop (basePc : Nat) (m2h h2m : FifoId)
    (a4 a5 a6 a7 w0 w1 w2 w3 : BitVec 32) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 32) :
    let hs := mul2HelperLoop a4 a5 a6 a7 w0 w1 w2 w3 [b0, b1, b2, b3, b4, b5, b6, b7]
    stripPureOps (mul2HelperLoopTrace basePc m2h h2m a4 a5 a6 a7 4 w0 w1 w2 w3
        [b0, b1, b2, b3, b4, b5, b6, b7]) =
      [.fifoPop m2h b0, .fifoPush h2m (hs.getD 0 0#32),
       .fifoPop m2h b1, .fifoPush h2m (hs.getD 1 0#32),
       .fifoPop m2h b2, .fifoPush h2m (hs.getD 2 0#32),
       .fifoPop m2h b3, .fifoPush h2m (hs.getD 3 0#32),
       .fifoPop m2h b4, .fifoPush h2m (hs.getD 4 0#32),
       .fifoPop m2h b5, .fifoPush h2m (hs.getD 5 0#32),
       .fifoPop m2h b6, .fifoPush h2m (hs.getD 6 0#32),
       .fifoPop m2h b7, .fifoPush h2m (hs.getD 7 0#32)] := by
  simp only [mul2HelperLoopTrace, mul2HelperLoop, stripPureOps_append, stripPureOps_hStep,
    stripPureOps_mul2HelperRot, List.nil_append, List.cons_append, List.append_nil,
    List.getD_cons_zero, List.getD_cons_succ]

theorem stripPureOps_mul2Helper (basePc : Nat) (m2h h2m : FifoId) (sp0 : BitVec 32) (a b : Fe8) :
    stripPureOps (mul2HelperTrace basePc m2h h2m sp0 a.l4 a.l5 a.l6 a.l7 b.toList) =
      mul2HelperIoOps m2h h2m a b := by
  have hW : mul2HelperWords a.l4 a.l5 a.l6 a.l7 b.toList = mul2HWords a.val b.val :=
    mul2HelperWords_eq_mul2HWords a b
  unfold mul2HelperTrace mul2HelperIoOps
  dsimp only [Fe8.toList] at hW ⊢
  rw [stripPureOps_append, stripPureOps_append]
  have hpro : stripPureOps
      [(BitVec.ofNat 32 basePc, none, .pure),
       (BitVec.ofNat 32 (basePc + 2), some (true, sp0 - 16#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 4), none, .fifoPop m2h a.l4),
       (BitVec.ofNat 32 (basePc + 6), none, .fifoPop m2h a.l5),
       (BitVec.ofNat 32 (basePc + 8), none, .fifoPop m2h a.l6),
       (BitVec.ofNat 32 (basePc + 10), none, .fifoPop m2h a.l7),
       (BitVec.ofNat 32 (basePc + 12), none, .pure),
       (BitVec.ofNat 32 (basePc + 14), none, .pure),
       (BitVec.ofNat 32 (basePc + 16), none, .pure),
       (BitVec.ofNat 32 (basePc + 18), none, .pure),
       (BitVec.ofNat 32 (basePc + 20), none, .pure),
       (BitVec.ofNat 32 (basePc + 22), none, .pure)] =
      [.fifoPop m2h a.l4, .fifoPop m2h a.l5, .fifoPop m2h a.l6, .fifoPop m2h a.l7] := by
    simp [stripPureOps, isIoStep]
  have hlp := stripPureOps_mul2HelperLoop basePc m2h h2m a.l4 a.l5 a.l6 a.l7
    0#32 0#32 0#32 0#32 b.l0 b.l1 b.l2 b.l3 b.l4 b.l5 b.l6 b.l7
  dsimp only at hlp
  rw [hpro, hlp]
  have hepi : ∀ w8 w9 w10 w11 : BitVec 32,
      stripPureOps
        [(BitVec.ofNat 32 (basePc + 234), none, .fifoPush h2m w8),
         (BitVec.ofNat 32 (basePc + 236), none, .fifoPush h2m w9),
         (BitVec.ofNat 32 (basePc + 238), none, .fifoPush h2m w10),
         (BitVec.ofNat 32 (basePc + 240), none, .fifoPush h2m w11),
         (BitVec.ofNat 32 (basePc + 242), some (false, sp0 - 16#32, 4), .pure),
         (BitVec.ofNat 32 (basePc + 244), none, .pure),
         (BitVec.ofNat 32 (basePc + 246), none, .pure)] =
      [.fifoPush h2m w8, .fifoPush h2m w9, .fifoPush h2m w10, .fifoPush h2m w11] := by
    intro w8 w9 w10 w11
    simp [stripPureOps, isIoStep]
  rw [hepi]
  unfold mul2HelperWords at hW ⊢
  rw [← hW]
  generalize mul2HelperLoop a.l4 a.l5 a.l6 a.l7 0#32 0#32 0#32 0#32
    [b.l0, b.l1, b.l2, b.l3, b.l4, b.l5, b.l6, b.l7] = hs
  simp only [List.cons_append, List.nil_append]

theorem pubObs_mul2Helper_indep (basePc : Nat) (m2h h2m : FifoId) (sp0 : BitVec 32)
    (a₁ b₁ a₂ b₂ : Fe8) :
    (mul2HelperTrace basePc m2h h2m sp0 a₁.l4 a₁.l5 a₁.l6 a₁.l7 b₁.toList).map CoreStepSpec.pubObs =
    (mul2HelperTrace basePc m2h h2m sp0 a₂.l4 a₂.l5 a₂.l6 a₂.l7 b₂.toList).map
      CoreStepSpec.pubObs := by
  have hhStep : ∀ pc x y,
      (hStepTrace pc m2h h2m x y).map CoreStepSpec.pubObs =
      (hStepTrace pc m2h h2m 0#32 0#32).map CoreStepSpec.pubObs := fun _ _ _ => by
    simp [hStepTrace, CoreStepSpec.pubObs, BioIoOp.commKind]
  unfold mul2HelperTrace
  simp only [Fe8.toList, mul2HelperLoopTrace, List.map_append, List.map_cons, List.map_nil,
    CoreStepSpec.pubObs, BioIoOp.commKind, hhStep]

private theorem stripPureOps_m2Step_none (pc : Nat) (m2h h2m : FifoId)
    (bAddr tAddr bVal : BitVec 32) :
    stripPureOps (m2StepTrace pc m2h h2m bAddr tAddr bVal none) = [.fifoPush m2h bVal] := by
  simp [m2StepTrace, stripPureOps_append, stripPureOps_wmac, stripPureOps, isIoStep]

private theorem stripPureOps_m2Step_some (pc : Nat) (m2h h2m : FifoId)
    (bAddr tAddr bVal hVal : BitVec 32) :
    stripPureOps (m2StepTrace pc m2h h2m bAddr tAddr bVal (some hVal)) =
      [.fifoPush m2h bVal, .fifoPop h2m hVal] := by
  simp [m2StepTrace, stripPureOps_append, stripPureOps_wmac, stripPureOps, isIoStep]

private theorem stripPureOps_m2Rot (basePc : Nat) (sz : Bool) :
    stripPureOps (m2RotTrace basePc sz) = [] := by
  cases sz <;> simp [m2RotTrace, stripPureOps, isIoStep]

private theorem stripPureOps_m2Tail4 (basePc : Nat) (h2m : FifoId) (tAddr hVal : BitVec 32) :
    stripPureOps (m2Tail4StepTrace basePc h2m tAddr hVal) = [.fifoPop h2m hVal] := by
  simp [m2Tail4StepTrace, stripPureOps, isIoStep]

private theorem stripPureOps_m2Tail3 (basePc : Nat) (h2m : FifoId) (tAddr hVal : BitVec 32) :
    stripPureOps (m2Tail3StepTrace basePc h2m tAddr hVal) = [.fifoPop h2m hVal] := by
  simp [m2Tail3StepTrace, stripPureOps, isIoStep]

theorem stripPureOps_feMul2 (basePc : Nat) (redBase foldBase : BitVec 32) (m2h h2m : FifoId)
    (sp0 outPtr aPtr bPtr savedRa : BitVec 32) (a b : Fe8) :
    let H := mul2HelperWords a.l4 a.l5 a.l6 a.l7 b.toList
    stripPureOps (feMul2Trace basePc redBase foldBase m2h h2m sp0 outPtr aPtr bPtr savedRa a b H) =
      feMul2IoOps m2h h2m a b := by
  dsimp only
  rw [mul2HelperWords_eq_mul2HWords]
  unfold feMul2Trace feMul2PreRedTrace feMul2IoOps
  simp only [stripPureOps_append, stripPureOps_montRed8, stripPureOps_m2Step_none,
    stripPureOps_m2Step_some, stripPureOps_m2Rot, stripPureOps_m2Tail4, stripPureOps_m2Tail3,
    stripPureOps, isIoStep, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.cons_append, List.append_nil]

theorem pubObs_feMul2_indep (basePc : Nat) (redBase foldBase : BitVec 32) (m2h h2m : FifoId)
    (sp0 outPtr aPtr bPtr savedRa : BitVec 32) (a₁ b₁ a₂ b₂ : Fe8) (H₁ H₂ : List (BitVec 32)) :
    (feMul2Trace basePc redBase foldBase m2h h2m sp0 outPtr aPtr bPtr savedRa a₁ b₁ H₁).map
        CoreStepSpec.pubObs =
    (feMul2Trace basePc redBase foldBase m2h h2m sp0 outPtr aPtr bPtr savedRa a₂ b₂ H₂).map
        CoreStepSpec.pubObs := by
  have hmNone : ∀ pc bA tA v,
      (m2StepTrace pc m2h h2m bA tA v none).map CoreStepSpec.pubObs =
      (m2StepTrace pc m2h h2m bA tA 0#32 none).map CoreStepSpec.pubObs := fun _ _ _ _ => by
    simp [m2StepTrace, CoreStepSpec.pubObs, BioIoOp.commKind]
  have hmSome : ∀ pc bA tA v h,
      (m2StepTrace pc m2h h2m bA tA v (some h)).map CoreStepSpec.pubObs =
      (m2StepTrace pc m2h h2m bA tA 0#32 (some 0#32)).map CoreStepSpec.pubObs := fun _ _ _ _ _ => by
    simp [m2StepTrace, CoreStepSpec.pubObs, BioIoOp.commKind]
  have ht4 : ∀ tA h,
      (m2Tail4StepTrace basePc h2m tA h).map CoreStepSpec.pubObs =
      (m2Tail4StepTrace basePc h2m tA 0#32).map CoreStepSpec.pubObs := fun _ _ => by
    simp [m2Tail4StepTrace, CoreStepSpec.pubObs, BioIoOp.commKind]
  have ht3 : ∀ tA h,
      (m2Tail3StepTrace basePc h2m tA h).map CoreStepSpec.pubObs =
      (m2Tail3StepTrace basePc h2m tA 0#32).map CoreStepSpec.pubObs := fun _ _ => by
    simp [m2Tail3StepTrace, CoreStepSpec.pubObs, BioIoOp.commKind]
  unfold feMul2Trace feMul2PreRedTrace
  simp only [List.map_append, List.map_cons, List.map_nil, CoreStepSpec.pubObs, BioIoOp.commKind,
    hmNone, hmSome, ht4, ht3]

/-! ## 4. Shared Token-Slice Helpers for `stripPureOps = chainIoOps` Across All 4 Cores -/

def fe8OfNat (x : Nat) : Fe8 :=
  ⟨limb32 x 0, limb32 x 1, limb32 x 2, limb32 x 3,
   limb32 x 4, limb32 x 5, limb32 x 6, limb32 x 7⟩

theorem fe8OfNat_toList (x : Nat) : (fe8OfNat x).toList = w8OfNat x := by
  simp only [fe8OfNat, Fe8.toList, w8OfNat, ecdh4NatToWords32, limb32, Nat.mul_zero,
    Nat.pow_zero, Nat.div_one, Nat.div_div_eq_div_mul]

theorem fe8OfNat_val (x : Nat) (hx : x < 2 ^ 256) : (fe8OfNat x).val = x := by
  rw [fe8_val_eq_ecdh4WordsVal, fe8OfNat_toList, w8OfNat, ecdh4WordsVal_natToWords32 8 x hx]

theorem fe8_eq_fe8OfNat (x : Fe8) : x = fe8OfNat x.val :=
  fe8_eq_of_val_eq (fe8OfNat_val x.val x.val_lt).symm

/-- Static `BlockOp` slice for `push8` of tokens `t .. t+7` on FIFO `f`. -/
def tokPush8 (f : FifoId) (t : Nat) : List BlockOp :=
  [.push f t false, .push f (t + 1) false, .push f (t + 2) false, .push f (t + 3) false,
   .push f (t + 4) false, .push f (t + 5) false, .push f (t + 6) false, .push f (t + 7) false]

/-- Static `BlockOp` slice for `pop8` of tokens `t .. t+7` on FIFO `f`. -/
def tokPop8 (f : FifoId) (t : Nat) : List BlockOp :=
  [.pop f t, .pop f (t + 1), .pop f (t + 2), .pop f (t + 3),
   .pop f (t + 4), .pop f (t + 5), .pop f (t + 6), .pop f (t + 7)]

/-- Static `BlockOp` slice for `fe_mul2_helper` (`m2h` tokens `tm..tm+11`, `h2m` `th..th+11`). -/
def tokMul2Helper (m2h h2m : FifoId) (tm th : Nat) : List BlockOp :=
  [.pop m2h tm, .pop m2h (tm + 1), .pop m2h (tm + 2), .pop m2h (tm + 3),
   .pop m2h (tm + 4), .push h2m th false, .pop m2h (tm + 5), .push h2m (th + 1) false,
   .pop m2h (tm + 6), .push h2m (th + 2) false, .pop m2h (tm + 7), .push h2m (th + 3) false,
   .pop m2h (tm + 8), .push h2m (th + 4) false, .pop m2h (tm + 9), .push h2m (th + 5) false,
   .pop m2h (tm + 10), .push h2m (th + 6) false, .pop m2h (tm + 11), .push h2m (th + 7) false,
   .push h2m (th + 8) false, .push h2m (th + 9) false,
   .push h2m (th + 10) false, .push h2m (th + 11) false]

/-- Static `BlockOp` slice for `fe_mul2` master (`m2h` tokens `tm..tm+11`, `h2m` `th..th+11`). -/
def tokMul2Master (m2h h2m : FifoId) (tm th : Nat) : List BlockOp :=
  [.push m2h tm false, .push m2h (tm + 1) false, .push m2h (tm + 2) false, .push m2h (tm + 3) false,
   .push m2h (tm + 4) false, .push m2h (tm + 5) false, .push m2h (tm + 6) false,
     .push m2h (tm + 7) false,
   .push m2h (tm + 8) false, .pop h2m th, .push m2h (tm + 9) false, .pop h2m (th + 1),
   .push m2h (tm + 10) false, .pop h2m (th + 2), .push m2h (tm + 11) false, .pop h2m (th + 3),
   .pop h2m (th + 4), .pop h2m (th + 5), .pop h2m (th + 6), .pop h2m (th + 7),
   .pop h2m (th + 8), .pop h2m (th + 9), .pop h2m (th + 10), .pop h2m (th + 11)]

theorem getD_append_mid {pre ws post : List (BitVec 32)} {t i : Nat}
    (ht : pre.length = t) (hi : i < ws.length) :
    (pre ++ ws ++ post).getD (t + i) 0#32 = ws.getD i 0#32 := by
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by
      simp only [List.length_append]; omega :
        t + i < (pre ++ ws).length),
    List.getElem?_append_right (by omega : pre.length ≤ t + i), ht, Nat.add_sub_cancel_left]

theorem map_tokPush8_eq {f : FifoId} {t : Nat} {tv : FifoId → Nat → BitVec 32}
    {ws : List (BitVec 32)} (h8 : ws.length = 8)
    (h : ∀ i < 8, tv f (t + i) = ws.getD i 0#32) :
    (tokPush8 f t).map (·.toBioIoOp tv) = ws.map (.fifoPush f) := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, tl⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at h8)
  cases tl with
  | cons _ _ => simp at h8
  | nil =>
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    have h5 := h 5 (by decide)
    have h6 := h 6 (by decide)
    have h7 := h 7 (by decide)
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [tokPush8, List.map_cons, List.map_nil, BlockOp.toBioIoOp,
      h0, h1, h2, h3, h4, h5, h6, h7]

theorem map_tokPop8_eq {f : FifoId} {t : Nat} {tv : FifoId → Nat → BitVec 32}
    {ws : List (BitVec 32)} (h8 : ws.length = 8)
    (h : ∀ i < 8, tv f (t + i) = ws.getD i 0#32) :
    (tokPop8 f t).map (·.toBioIoOp tv) = ws.map (.fifoPop f) := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, tl⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at h8)
  cases tl with
  | cons _ _ => simp at h8
  | nil =>
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    have h5 := h 5 (by decide)
    have h6 := h 6 (by decide)
    have h7 := h 7 (by decide)
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [tokPop8, List.map_cons, List.map_nil, BlockOp.toBioIoOp,
      h0, h1, h2, h3, h4, h5, h6, h7]

theorem map_tokMul2Helper_eq {m2h h2m : FifoId} {tm th : Nat} {tv : FifoId → Nat → BitVec 32}
    {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (hm : ∀ i < 12, tv m2h (tm + i) = (m2hWords a b).getD i 0#32)
    (hh : ∀ i < 12, tv h2m (th + i) = (mul2HWords a b).getD i 0#32) :
    (tokMul2Helper m2h h2m tm th).map (·.toBioIoOp tv) =
      mul2HelperIoOps m2h h2m (fe8OfNat a) (fe8OfNat b) := by
  have hm_eq : m2hWords a b =
      [limb32 a 4, limb32 a 5, limb32 a 6, limb32 a 7,
       limb32 b 0, limb32 b 1, limb32 b 2, limb32 b 3,
       limb32 b 4, limb32 b 5, limb32 b 6, limb32 b 7] := by
    have h := m2hWords_eq_fe8 (fe8OfNat a) (fe8OfNat b)
    rw [fe8OfNat_val a ha, fe8OfNat_val b hb] at h; exact h.symm
  simp only [hm_eq] at hm
  unfold tokMul2Helper mul2HelperIoOps
  rw [fe8OfNat_val a ha, fe8OfNat_val b hb]
  simp only [fe8OfNat, List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.cons.injEq,
    BioIoOp.fifoPop.injEq, BioIoOp.fifoPush.injEq, true_and, and_true]
  exact ⟨by simpa using hm 0 (by decide), by simpa using hm 1 (by decide),
    by simpa using hm 2 (by decide), by simpa using hm 3 (by decide),
    by simpa using hm 4 (by decide), by simpa using hh 0 (by decide),
    by simpa using hm 5 (by decide), hh 1 (by decide),
    by simpa using hm 6 (by decide), hh 2 (by decide),
    by simpa using hm 7 (by decide), hh 3 (by decide),
    by simpa using hm 8 (by decide), hh 4 (by decide),
    by simpa using hm 9 (by decide), hh 5 (by decide),
    by simpa using hm 10 (by decide), hh 6 (by decide),
    by simpa using hm 11 (by decide), hh 7 (by decide),
    hh 8 (by decide), hh 9 (by decide), hh 10 (by decide), hh 11 (by decide)⟩

theorem map_tokMul2Master_eq {m2h h2m : FifoId} {tm th : Nat} {tv : FifoId → Nat → BitVec 32}
    {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (hm : ∀ i < 12, tv m2h (tm + i) = (m2hWords a b).getD i 0#32)
    (hh : ∀ i < 12, tv h2m (th + i) = (mul2HWords a b).getD i 0#32) :
    (tokMul2Master m2h h2m tm th).map (·.toBioIoOp tv) =
      feMul2IoOps m2h h2m (fe8OfNat a) (fe8OfNat b) := by
  have hm_eq : m2hWords a b =
      [limb32 a 4, limb32 a 5, limb32 a 6, limb32 a 7,
       limb32 b 0, limb32 b 1, limb32 b 2, limb32 b 3,
       limb32 b 4, limb32 b 5, limb32 b 6, limb32 b 7] := by
    have h := m2hWords_eq_fe8 (fe8OfNat a) (fe8OfNat b)
    rw [fe8OfNat_val a ha, fe8OfNat_val b hb] at h; exact h.symm
  simp only [hm_eq] at hm
  unfold tokMul2Master feMul2IoOps
  rw [fe8OfNat_val a ha, fe8OfNat_val b hb]
  simp only [fe8OfNat, List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.cons.injEq,
    BioIoOp.fifoPop.injEq, BioIoOp.fifoPush.injEq, true_and, and_true]
  exact ⟨by simpa using hm 0 (by decide), by simpa using hm 1 (by decide),
    by simpa using hm 2 (by decide), by simpa using hm 3 (by decide),
    by simpa using hm 4 (by decide), by simpa using hm 5 (by decide),
    by simpa using hm 6 (by decide), by simpa using hm 7 (by decide),
    by simpa using hm 8 (by decide), by simpa using hh 0 (by decide),
    by simpa using hm 9 (by decide), hh 1 (by decide),
    by simpa using hm 10 (by decide), hh 2 (by decide),
    by simpa using hm 11 (by decide), hh 3 (by decide),
    hh 4 (by decide), hh 5 (by decide), hh 6 (by decide), hh 7 (by decide),
    hh 8 (by decide), hh 9 (by decide), hh 10 (by decide), hh 11 (by decide)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
