/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarModule
public import LeanQbe.T.Examples.Flint.Proofs.AcbModule
public import LeanQbe.T.Examples.Flint.Proofs.RealTrans
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Exec.Abi
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Arch-Free `QbeUnit` & `QbeCallSpec` Wrappers for FLINT `qqbar` (`Flint/Proofs/QqbarUnit.lean`)

Packages the closed `293`-function `flintQqbarMod_ok` whole-module FrameCalc certificate
(`44` `BigNumOom`/`BigRat` + `30` `Mag` + `32` `ArfOom` + `44` `Arb` + `32` `Acb` +
`36` `FmpzPoly` + `75` `Qqbar`; `0` externs, `0` exits, strictly acyclic) into:
* `flintQqbarUnitOf (hRef : RealRefSpec) : QbeUnit` and `flintQqbarInterpRealOf hRef`
  (plus the 2-line ready-to-uncomment unconditional `flintQqbarUnit` + `@[interp_realization]`
  `flintQqbarInterpReal` block aligned verbatim with `scripts/manifests/flint_native.json`).
* `flintQqbarExports`: canonical `8`-symbol native export table matching `flint_native.json`'s
  `FlintQqbar.exports` verbatim for dual-arch `NativeFlintQqbar`.
* Pure decidable byte-slice codecs `decodeInlineArb?` (`40` B `arb_t`), `decodeInlineAcb?`
  (`80` B `acb_t`), and `decodeQqbarHdr?` (`104` B `qqbar_t`).
* Closed, non-vacuous `QbeCallSpec` & `NativeProc` wrappers (`<= std3`, `#assert_std3` on all
  `*_callSpecIn` and `*_callSpec_ofOk` proofs) for:
  `qqbar_clamp_prec`, `qqbar_u64_gcd`, `qqbar_u64_isqrt`, `qqbar_degree`, `qqbar_is_rational`,
  `qqbar_is_zero`, `qqbar_is_one`, `acb_is_finite`, `acb_is_zero`, and `acb_is_real`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Native
open LeanQbe.T.Exec
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Acb
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Spec

/-! ## 1. `QbeUnit`, Parametric `InterpRealization`, & Canonical Native Export Table -/

@[expose] public section

/-- Verified arch-free `QbeUnit` for FLINT `qqbar` (`293` functions), parameterized by
`RealRefSpec` (discharged in 1 line from `realRefSpec` once `Ref/Real.lean` Section 8 lands). -/
def flintQqbarUnitOf (hRef : RealRefSpec) : QbeUnit :=
  ⟨flintQqbarMod, flintQqbarModEnv,
    flintQqbarMod_ok (realTransLaws_of_ref hRef) (qqbarTrigLaws_of_ref hRef)⟩

/-- Verified interpreter realization for `flintQqbarUnitOf hRef`. -/
def flintQqbarInterpRealOf (hRef : RealRefSpec) :
    InterpRealization (flintQqbarUnitOf hRef) :=
  InterpRealization.ofUnit (flintQqbarUnitOf hRef) rfl

/-- Unconditional verified arch-free `QbeUnit` for FLINT `qqbar` (`293` functions). -/
def flintQqbarUnit : QbeUnit :=
  flintQqbarUnitOf realRefSpec

/-- Registered verified interpreter realization for `flintQqbarUnit`. -/
@[interp_realization]
public noncomputable def flintQqbarInterpReal : InterpRealization flintQqbarUnit :=
  InterpRealization.ofUnit flintQqbarUnit rfl

/-- Canonical exported `qqbar_*` entrypoints matching `scripts/manifests/flint_native.json`'s
`FlintQqbar.exports` verbatim for dual-arch `NativeFlintQqbar` realization. -/
def flintQqbarExports : List Sym :=
  [ "qqbar_add"
  , "qqbar_sub"
  , "qqbar_mul"
  , "qqbar_div"
  , "qqbar_pow_ui"
  , "qqbar_abs"
  , "qqbar_cmp_re"
  , "qqbar_cmp_im"
  ]

/-! ## 2. Pure Byte-Slice Codecs for `arb_t` (`40` B), `acb_t` (`80` B), & `qqbar_t` (`104` B) -/

/-- Decode an 8-byte little-endian slice into a 64-bit word. -/
def qqbarDecodeWord64LE (bs : List UInt8) : BitVec 64 :=
  BitVec.ofInt 64 (Int.ofBytes bs)

/-- Decode a 63-bit inline `BigInt` handle (`lsb = 1`) into its exact signed integer. -/
def qqbarDecodeInlineBigInt? (h : BitVec 64) : Option Int :=
  if h &&& 1#64 == 1#64 then some ((h.toInt - 1) / 2) else none

/-- Decode a 24-byte `arf_t` buffer (`mant@0, exp@8, special@16`) with inline mantissa. -/
def qqbarDecodeInlineArf? (bs : List UInt8) : Option ArfVal :=
  if bs.length == 24 then
    let mant := qqbarDecodeWord64LE (bs.take 8)
    let exp := qqbarDecodeWord64LE ((bs.drop 8).take 8)
    let spec := qqbarDecodeWord64LE (bs.drop 16)
    if spec == 0#64 then
      match qqbarDecodeInlineBigInt? mant with
      | some z =>
        if (z != 0 || exp == 0#64) &&
            decide (-arfExpBound ≤ exp.toInt) && decide (exp.toInt ≤ arfExpBound) then
          some (.finite (dyadicVal z exp.toInt))
        else none
      | none => none
    else if spec == 1#64 && mant == 1#64 && exp == 0#64 then some .posInf
    else if spec == 2#64 && mant == 1#64 && exp == 0#64 then some .negInf
    else if spec == 3#64 && mant == 1#64 && exp == 0#64 then some .nan
    else none
  else none

/-- Decidable check for `MagWord.Wf`. -/
def qqbarMagWordWfBool (man exp : BitVec 64) : Bool :=
  (man == 0#64 && exp == 0#64) ||
  (man == magInfMan && exp == 0#64) ||
  (decide (magLimbMin ≤ man.toNat) && decide (man.toNat < magLimbTop) &&
    decide (-magExpBound ≤ exp.toInt) && decide (exp.toInt ≤ magExpBound))

/-- Decode a 16-byte `mag_t` buffer (`man@0, exp@8`) into its well-formed `Option Rat` value. -/
def qqbarDecodeMag? (bs : List UInt8) : Option (Option Rat) :=
  if bs.length == 16 then
    let man := qqbarDecodeWord64LE (bs.take 8)
    let exp := qqbarDecodeWord64LE (bs.drop 8)
    if qqbarMagWordWfBool man exp then some (MagWord.val man exp) else none
  else none

/-- Decode a 40-byte `arb_t` buffer (`mid@0..24`, `rad@24..40`) with inline midpoint mantissa. -/
def decodeInlineArb? (bs : List UInt8) : Option ArbVal :=
  if bs.length == 40 then
    match qqbarDecodeInlineArf? (bs.take 24), qqbarDecodeMag? (bs.drop 24) with
    | some (.finite m), some (some r) =>
      if h : 0 ≤ r then some (.ball ⟨m, r, h⟩) else none
    | some _, some _ => some .indet
    | _, _ => none
  else none

/-- Decode an 80-byte `acb_t` buffer (`real@0..40`, `imag@40..80`) with inline midpoints. -/
def decodeInlineAcb? (bs : List UInt8) : Option AcbVal :=
  if bs.length == 80 then
    match decodeInlineArb? (bs.take 40), decodeInlineArb? (bs.drop 40) with
    | some vr, some vi => some (vr, vi)
    | _, _ => none
  else none

/-- Decoded flat 104-byte `qqbar_t` header (`fmpz_poly_t` descriptor + inline `acb_t` enclosure). -/
structure QqbarHdr where
  coeffsPtr : BitVec 64
  length : Nat
  alloc : Nat
  enclosure : AcbVal

/-- Decode a 104-byte `qqbar_t` buffer (`poly@0..24`, `enclosure@24..104`) with valid header
bounds (`length ≤ alloc < 2^58`) and well-formed inline `acb_t` enclosure. -/
def decodeQqbarHdr? (bs : List UInt8) : Option QqbarHdr :=
  if bs.length == 104 then
    let cPtr := qqbarDecodeWord64LE (bs.take 8)
    let lenW := qqbarDecodeWord64LE ((bs.drop 8).take 8)
    let allocW := qqbarDecodeWord64LE ((bs.drop 16).take 8)
    if decide (lenW.toNat ≤ allocW.toNat) && decide (allocW.toNat < 2 ^ 58) then
      match decodeInlineAcb? (bs.drop 24) with
      | some enc => some ⟨cPtr, lenW.toNat, allocW.toNat, enc⟩
      | none => none
    else none
  else none

/-! ## 3. Native ABIs, Decidable Domains, & Postconditions -/

/-- Immediate-only ABI for `qqbar_clamp_prec(wp)`. -/
def qqbarClampPrecAbi (wp : UInt64) : NativeAbi :=
  NativeAbi.imms #[wp]

/-- Decidable domain for `qqbar_clamp_prec(wp)`. -/
def qqbarClampPrecDom (wp : UInt64) : NativeDom :=
  nativeArenaDom (qqbarClampPrecAbi wp) maxNativeArenaBytes

/-- Postcondition for `qqbar_clamp_prec(wp)`: returns exact `min(wp, ARB_PREC_MAX)`. -/
def qqbarClampPrecPost (wp : UInt64) : NativePost := fun _ obs =>
  obs.rc = if arbPrecMax < wp.toNat then BitVec.ofNat 64 arbPrecMax else wp.toBitVec

/-- Immediate-only ABI for `qqbar_u64_gcd(a, b)`. -/
def qqbarU64GcdAbi (a b : UInt64) : NativeAbi :=
  NativeAbi.imms #[a, b]

/-- Decidable domain for `qqbar_u64_gcd(a, b)`. -/
def qqbarU64GcdDom (a b : UInt64) : NativeDom :=
  nativeArenaDom (qqbarU64GcdAbi a b) maxNativeArenaBytes

/-- Postcondition for `qqbar_u64_gcd(a, b)`: returns exact `BitVec.ofNat 64 (Nat.gcd a b)`. -/
def qqbarU64GcdPost (a b : UInt64) : NativePost := fun _ obs =>
  obs.rc = BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat)

/-- Immediate-only ABI for `qqbar_u64_isqrt(n)`. -/
def qqbarU64IsqrtAbi (n : UInt64) : NativeAbi :=
  NativeAbi.imms #[n]

/-- Decidable domain for `qqbar_u64_isqrt(n)`. -/
def qqbarU64IsqrtDom (n : UInt64) : NativeDom :=
  nativeArenaDom (qqbarU64IsqrtAbi n) maxNativeArenaBytes

/-- Postcondition for `qqbar_u64_isqrt(n)`: returns exact `⌊√n⌋ < 2^32`. -/
def qqbarU64IsqrtPost (n : UInt64) : NativePost := fun _ obs =>
  obs.rc.toNat * obs.rc.toNat ≤ n.toNat ∧
  n.toNat < (obs.rc.toNat + 1) * (obs.rc.toNat + 1) ∧
  obs.rc.toNat < 2 ^ 32

/-- 1-pointer read-only ABI for `qqbar_degree` / `qqbar_is_rational` / `qqbar_is_{zero,one}`. -/
def qqbar1PtrAbi : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtr]

/-- Decidable domain: 1 input buffer encoding a well-formed 104-byte `qqbar_t` header. -/
def qqbarHdr1Dom : NativeDom :=
  qqbar1PtrAbi.guardDom fun ins =>
    nativeArenaDom qqbar1PtrAbi maxNativeArenaBytes ins &&
    match ins[0]? with
    | some bs => (decodeQqbarHdr? bs).isSome
    | none => false

/-- Decidable domain: 1 input buffer encoding a 104-byte non-rational `qqbar_t` header
(`poly.length ≠ 2`), so `qqbar_is_zero` / `qqbar_is_one` short-circuit without dereferencing
the address-dependent `poly.coeffs` pointer across relocatable flat `NativeAbi` buffers. -/
def qqbarNonRat1Dom : NativeDom :=
  qqbar1PtrAbi.guardDom fun ins =>
    nativeArenaDom qqbar1PtrAbi maxNativeArenaBytes ins &&
    match ins[0]? with
    | some bs =>
      match decodeQqbarHdr? bs with
      | some hdr => hdr.length != 2
      | none => false
    | none => false

/-- Postcondition for `qqbar_degree(x)`: returns exact `hdr.length - 1` (`0` when empty). -/
def qqbarDegreePost : NativePost := fun ins obs =>
  ∃ hdr : QqbarHdr, ins[0]?.bind decodeQqbarHdr? = some hdr ∧
    obs.rc = BitVec.ofNat 64 (hdr.length - 1)

/-- Postcondition for `qqbar_is_rational(x)`: returns `1` iff `hdr.length = 2`. -/
def qqbarIsRationalPost : NativePost := fun ins obs =>
  ∃ hdr : QqbarHdr, ins[0]?.bind decodeQqbarHdr? = some hdr ∧
    obs.rc = if hdr.length = 2 then 1#64 else 0#64

/-- Postcondition for `qqbar_is_zero(x)` on non-rational (`poly.length ≠ 2`) `qqbar_t` headers. -/
def qqbarIsZeroPost : NativePost := fun ins obs =>
  ∃ hdr : QqbarHdr, ins[0]?.bind decodeQqbarHdr? = some hdr ∧
    hdr.length ≠ 2 ∧ obs.rc = 0#64

/-- Postcondition for `qqbar_is_one(x)` on non-rational (`poly.length ≠ 2`) `qqbar_t` headers. -/
def qqbarIsOnePost : NativePost := fun ins obs =>
  ∃ hdr : QqbarHdr, ins[0]?.bind decodeQqbarHdr? = some hdr ∧
    hdr.length ≠ 2 ∧ obs.rc = 0#64

/-- 1-pointer read-only ABI for `acb_is_finite` / `acb_is_zero` / `acb_is_real`. -/
def acb1PtrAbi : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtr]

/-- Decidable domain: 1 input buffer encoding a well-formed 80-byte inline `acb_t`. -/
def acbInline1Dom : NativeDom :=
  acb1PtrAbi.guardDom fun ins =>
    nativeArenaDom acb1PtrAbi maxNativeArenaBytes ins &&
    match ins[0]? with
    | some bs => (decodeInlineAcb? bs).isSome
    | none => false

/-- Postcondition for `acb_is_finite(z)`: returns `1` iff `vz.isFinite`. -/
def acbIsFinitePost : NativePost := fun ins obs =>
  ∃ vz : AcbVal, ins[0]?.bind decodeInlineAcb? = some vz ∧
    obs.rc = if vz.isFinite then 1#64 else 0#64

/-- Postcondition for `acb_is_zero(z)`: returns `1` iff `vz = ([0 ± 0], [0 ± 0])`. -/
def acbIsZeroPost : NativePost := fun ins obs =>
  ∃ vz : AcbVal, ins[0]?.bind decodeInlineAcb? = some vz ∧
    obs.rc = if vz.isExactZero then 1#64 else 0#64

/-- Postcondition for `acb_is_real(z)`: returns `1` iff `vz.2 = [0 ± 0]`. -/
def acbIsRealPost : NativePost := fun ins obs =>
  ∃ vz : AcbVal, ins[0]?.bind decodeInlineAcb? = some vz ∧
    obs.rc = if vz.isReal then 1#64 else 0#64

end

/-! ## 4. Private Byte-Layout, Codec-Soundness, & Leaf-WP Lemmas -/

private def emptyPool : PoolState :=
  { limbsPtr := 0#64, len := 0, limbs := [], scratchPtr := 0#64, scratch := [] }

private theorem emptyPool_wf : emptyPool.Wf := by
  refine ⟨by decide, by decide, by decide⟩

private theorem toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := x)]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := by decide
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb <;> simp

private theorem toBytes_qqbarDecodeWord64LE {bs : List UInt8} (hl : bs.length = 8) :
    Int.toBytes 8 (qqbarDecodeWord64LE bs).toInt = bs := by
  unfold qqbarDecodeWord64LE
  rw [toBytes_ofInt64_eq, ← hl, Int.toBytes_ofBytes_all]

private theorem eq_At_8_eq_cell64 (p : BitVec 64) {bs : List UInt8} (hl : bs.length = 8) :
    Eq (bs.At p) = cell64 p (qqbarDecodeWord64LE bs) := by
  change Eq (bs.At p) = Eq ((Int.toBytes 8 (qqbarDecodeWord64LE bs).toInt).At p)
  rw [toBytes_qqbarDecodeWord64LE hl]

private theorem eq_At_16_eq_cells (p : BitVec 64) {bs : List UInt8} (hl : bs.length = 16) :
    Eq (bs.At p) =
      (cell64 p (qqbarDecodeWord64LE (bs.take 8)) ⋆
       cell64 (p + 8#64) (qqbarDecodeWord64LE (bs.drop 8))) := by
  have hl0 : (bs.take 8).length = 8 := by simp [hl]
  have hl1 : (bs.drop 8).length = 8 := by simp [hl]
  have hcat : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
  have hsep := Mem.At_append_sep (bs.take 8) (bs.drop 8) p (by omega)
  rw [← hcat, hl0, eq_At_8_eq_cell64 p hl0, eq_At_8_eq_cell64 (p + 8#64) hl1] at hsep
  exact hsep

private theorem eq_At_24_eq_cells (p : BitVec 64) {bs : List UInt8} (hl : bs.length = 24) :
    Eq (bs.At p) =
      (cell64 p (qqbarDecodeWord64LE (bs.take 8)) ⋆
       cell64 (p + 8#64) (qqbarDecodeWord64LE ((bs.drop 8).take 8)) ⋆
       cell64 (p + 16#64) (qqbarDecodeWord64LE (bs.drop 16))) := by
  have hl0 : (bs.take 8).length = 8 := by simp [hl]
  have hl1 : ((bs.drop 8).take 8).length = 8 := by simp [hl]
  have hl2 : (bs.drop 16).length = 8 := by simp [hl]
  have hdrop : bs.drop 8 = (bs.drop 8).take 8 ++ bs.drop 16 := by
    have h := (List.take_append_drop 8 (bs.drop 8)).symm
    simpa [List.drop_drop] using h
  have hcat : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
  have hsep1 := Mem.At_append_sep (bs.take 8) (bs.drop 8) p (by simp [hl])
  have hsep2 := Mem.At_append_sep ((bs.drop 8).take 8) (bs.drop 16) (p + 8#64) (by omega)
  rw [← hdrop, hl1, BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl] at hsep2
  rw [← hcat, hl0, hsep2,
    eq_At_8_eq_cell64 p hl0,
    eq_At_8_eq_cell64 (p + 8#64) hl1,
    eq_At_8_eq_cell64 (p + 16#64) hl2, ← sep_assoc] at hsep1
  exact hsep1

private theorem qqbarDecodeInlineBigInt_sound {h : BitVec 64} {z : Int}
    (hdec : qqbarDecodeInlineBigInt? h = some z) :
    isInlineInt z ∧ h = encodeInline z := by
  unfold qqbarDecodeInlineBigInt? at hdec
  split at hdec
  · rename_i hlsb
    injection hdec with hz
    subst hz
    have hoddNat : h.toNat % 2 = 1 := by
      have h1 := congrArg BitVec.toNat (beq_iff_eq.mp hlsb)
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl] at h1
      simpa [Nat.and_one_is_mod] using h1
    have htoInt : h.toInt = if h.toNat < 2 ^ 63 then (h.toNat : Int)
        else (h.toNat : Int) - (2 ^ 64 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hbd := h.isLt
    have h2z : 2 * ((h.toInt - 1) / 2) + 1 = h.toInt := by omega
    refine ⟨?_, ?_⟩
    · unfold isInlineInt; omega
    · unfold encodeInline
      rw [h2z, BitVec.ofInt_toInt]
  · cases hdec

private theorem qqbarDecodeInlineArf_sound {bs : List UInt8} {vx : ArfVal}
    (hdec : qqbarDecodeInlineArf? bs = some vx) (p : BitVec 64) {m : Mem 64}
    (hm : Eq (bs.At p) m) : ArfAt emptyPool p vx m := by
  unfold qqbarDecodeInlineArf? at hdec
  split at hdec
  · rename_i hlen
    have hl : bs.length = 24 := beq_iff_eq.mp hlen
    rw [eq_At_24_eq_cells p hl] at hm
    refine ⟨qqbarDecodeWord64LE (bs.take 8), qqbarDecodeWord64LE ((bs.drop 8).take 8),
      qqbarDecodeWord64LE (bs.drop 16), ?_, hm⟩
    dsimp only at hdec
    split at hdec
    · rename_i hsp0
      cases hbi : qqbarDecodeInlineBigInt? (qqbarDecodeWord64LE (bs.take 8)) with
      | none => simp [hbi] at hdec
      | some z =>
        simp only [hbi] at hdec
        split at hdec
        · rename_i hcond
          injection hdec with hvx; subst hvx
          have ⟨hInl, hEnc⟩ := qqbarDecodeInlineBigInt_sound hbi
          simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
            decide_eq_true_eq] at hcond
          refine ⟨beq_iff_eq.mp hsp0, z, Or.inl ⟨hInl, hEnc⟩, ?_, hcond.1.2, hcond.2, rfl⟩
          intro hz0
          rcases hcond.1.1 with hne | he0
          · exact absurd hz0 hne
          · exact he0
        · cases hdec
    · split at hdec
      · rename_i h1; injection hdec with hvx; subst hvx
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        exact ⟨h1.1.1, h1.1.2, h1.2⟩
      · split at hdec
        · rename_i h2; injection hdec with hvx; subst hvx
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          exact ⟨h2.1.1, h2.1.2, h2.2⟩
        · split at hdec
          · rename_i h3; injection hdec with hvx; subst hvx
            simp only [Bool.and_eq_true, beq_iff_eq] at h3
            exact ⟨h3.1.1, h3.1.2, h3.2⟩
          · cases hdec
  · cases hdec

private theorem qqbarMagWordWfBool_sound {man exp : BitVec 64}
    (h : qqbarMagWordWfBool man exp = true) : MagWord.Wf man exp := by
  unfold qqbarMagWordWfBool at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (h0 | hinf) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl hinf)
  · exact Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)

private theorem qqbarDecodeMag_sound {bs : List UInt8} {v : Option Rat}
    (hdec : qqbarDecodeMag? bs = some v) (p : BitVec 64) {m : Mem 64}
    (hm : Eq (bs.At p) m) : MagAt p v m := by
  unfold qqbarDecodeMag? at hdec
  split at hdec
  · rename_i hlen
    have hl : bs.length = 16 := beq_iff_eq.mp hlen
    dsimp only at hdec
    split at hdec
    · rename_i hwf
      injection hdec with hv
      rw [eq_At_16_eq_cells p hl] at hm
      exact ⟨qqbarDecodeWord64LE (bs.take 8), qqbarDecodeWord64LE (bs.drop 8),
        qqbarMagWordWfBool_sound hwf, hv, hm⟩
    · cases hdec
  · cases hdec

private theorem decodeInlineArb_sound {bs : List UInt8} {vx : ArbVal}
    (hdec : decodeInlineArb? bs = some vx) (p : BitVec 64) {m : Mem 64}
    (hm : Eq (bs.At p) m) : ArbAt emptyPool p vx m := by
  unfold decodeInlineArb? at hdec
  split at hdec
  · rename_i hlen
    have hl : bs.length = 40 := beq_iff_eq.mp hlen
    have hl0 : (bs.take 24).length = 24 := by simp [hl]
    have hcat : bs = bs.take 24 ++ bs.drop 24 := (List.take_append_drop 24 bs).symm
    have hsep := Mem.At_append_sep (bs.take 24) (bs.drop 24) p (by simp [hl])
    rw [← hcat, hl0] at hsep
    rw [hsep] at hm
    cases harf : qqbarDecodeInlineArf? (bs.take 24) with
    | none => simp [harf] at hdec
    | some mv =>
      cases hmag : qqbarDecodeMag? (bs.drop 24) with
      | none => simp [harf, hmag] at hdec
      | some rv =>
        have hmem : (ArfAt emptyPool p mv ⋆ MagAt (p + 24#64) rv) m :=
          sep_mono (fun _ h => qqbarDecodeInlineArf_sound harf p h)
            (sep_mono_r (fun _ h => qqbarDecodeMag_sound hmag (p + 24#64) h) hm)
        simp only [harf, hmag] at hdec
        cases mv with
        | finite q =>
          cases rv with
          | none =>
            injection hdec with hvx; subst hvx
            exact ⟨.finite q, none, Or.inr rfl, hmem⟩
          | some r =>
            dsimp only at hdec
            split at hdec
            · rename_i hr
              injection hdec with hvx; subst hvx
              exact ⟨.finite q, some r, ⟨rfl, rfl⟩, hmem⟩
            · cases hdec
        | posInf =>
          injection hdec with hvx; subst hvx
          exact ⟨.posInf, rv, Or.inl (fun _ h => by cases h), hmem⟩
        | negInf =>
          injection hdec with hvx; subst hvx
          exact ⟨.negInf, rv, Or.inl (fun _ h => by cases h), hmem⟩
        | nan =>
          injection hdec with hvx; subst hvx
          exact ⟨.nan, rv, Or.inl (fun _ h => by cases h), hmem⟩
  · cases hdec

private theorem decodeInlineAcb_sound {bs : List UInt8} {vz : AcbVal}
    (hdec : decodeInlineAcb? bs = some vz) (p : BitVec 64) {m : Mem 64}
    (hm : Eq (bs.At p) m) : AcbAt emptyPool p vz m := by
  unfold decodeInlineAcb? at hdec
  split at hdec
  · rename_i hlen
    have hl : bs.length = 80 := beq_iff_eq.mp hlen
    have hl0 : (bs.take 40).length = 40 := by simp [hl]
    have hcat : bs = bs.take 40 ++ bs.drop 40 := (List.take_append_drop 40 bs).symm
    have hsep := Mem.At_append_sep (bs.take 40) (bs.drop 40) p (by simp [hl])
    rw [← hcat, hl0] at hsep
    rw [hsep] at hm
    cases hre : decodeInlineArb? (bs.take 40) with
    | none => simp [hre] at hdec
    | some vr =>
      cases him : decodeInlineArb? (bs.drop 40) with
      | none => simp [hre, him] at hdec
      | some vi =>
        simp only [hre, him] at hdec
        injection hdec with hvz; subst hvz
        exact sep_mono (fun _ h => decodeInlineArb_sound hre p h)
          (sep_mono_r (fun _ h => decodeInlineArb_sound him (p + 40#64) h) hm)
  · cases hdec

private theorem decodeQqbarHdr_loadLen {bs : List UInt8} {hdr : QqbarHdr}
    (hdec : decodeQqbarHdr? bs = some hdr) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (bs.At p) ⋆ R) m) :
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 hdr.length) ∧ hdr.length < 2 ^ 58 := by
  unfold decodeQqbarHdr? at hdec
  split at hdec
  · rename_i hlen
    have hl : bs.length = 104 := beq_iff_eq.mp hlen
    dsimp only at hdec
    split at hdec
    · rename_i hbd
      cases henc : decodeInlineAcb? (bs.drop 24) with
      | none => simp [henc] at hdec
      | some enc =>
        simp only [henc] at hdec
        injection hdec with hhdr; subst hhdr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
        have hlt : (qqbarDecodeWord64LE ((bs.drop 8).take 8)).toNat < 2 ^ 58 := by omega
        have hl24 : (bs.take 24).length = 24 := by simp [hl]
        have hcat : bs = bs.take 24 ++ bs.drop 24 := (List.take_append_drop 24 bs).symm
        have hsep := Mem.At_append_sep (bs.take 24) (bs.drop 24) p (by simp [hl])
        rw [← hcat, hl24, eq_At_24_eq_cells p hl24] at hsep
        rw [hsep] at hm
        have hdrop : ((bs.take 24).drop 8).take 8 = (bs.drop 8).take 8 := by
          rw [List.drop_take, List.take_take]
          simp
        rw [hdrop] at hm
        have hld : loadVal m i64 (p + 8#64) =
            some (qqbarDecodeWord64LE ((bs.drop 8).take 8)) :=
          loadVal_cell64 (fperm% hm)
        rw [BitVec.ofNat_toNat]
        exact ⟨by simpa using hld, hlt⟩
    · cases hdec
  · cases hdec

private theorem flintQqbarModSpecs_nodup :
    (flintQqbarModSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie flintQqbarMod_checkAcyclicTrie
    (names_eq_of_sigs_eq flintQqbarMod_sigs)

private theorem flintQqbarModEnv_has {e : SpecEntry}
    (hmem : e ∈ flintQqbarModSpecs) (hnoex : e.noExit = false) :
    flintQqbarModEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self flintQqbarModSpecs_nodup).has_of_noExit_false hmem hnoex

private theorem qqbar_degree_hdr_wp (Γ : Env) (xPtr : BitVec 64) (len : Nat) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hld : loadVal m i64 (xPtr + 8#64) = some (BitVec.ofNat 64 len)) (hlt : len < 2 ^ 58)
    (hQ : Q (BitVec.ofNat 64 (len - 1), ()) m) :
    Func.wp Γ qqbar_degree.body (xPtr, ()) m Q X := by
  dsimp only [Func.wp, qqbar_degree, qqbar_degree_body]
  fjoin_vars (inv := fun rc mJ => m = mJ ∧ rc = BitVec.ofNat 64 (len - 1))
  · rintro ⟨rfl, rfl⟩; fsteps_straight; exact hQ
  · fsteps_straight; refine ⟨BitVec.ofNat 64 len, hld, ?_⟩; fsteps_straight
    fbranch hgt hle
    · have hpos : 0 < len := by
        have h1 := hgt
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
        exact h1
      have hsub : BitVec.ofNat 64 len - 1#64 = BitVec.ofNat 64 (len - 1) := by
        apply BitVec.eq_of_toNat_eq
        have h1Le : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 len := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        rw [BitVec.toNat_sub_of_le h1Le]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : len - 1 < 2 ^ 64)]
      fsteps_straight; refine ⟨BitVec.ofNat 64 len, hld, ?_⟩; fsteps_straight
      exact hJ (BitVec.ofNat 64 len - 1#64) m ⟨rfl, hsub⟩
    · have h0 : len = 0 := by
        have h1 := hle
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
        exact Nat.eq_zero_of_le_zero h1
      subst h0
      exact hJ 0#64 m ⟨rfl, rfl⟩

private theorem qqbar_is_rational_hdr_wp (Γ : Env) (xPtr : BitVec 64) (len : Nat) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hld : loadVal m i64 (xPtr + 8#64) = some (BitVec.ofNat 64 len)) (hlt : len < 2 ^ 58)
    (hQ : Q (if len = 2 then 1#64 else 0#64, ()) m) :
    Func.wp Γ qqbar_is_rational.body (xPtr, ()) m Q X := by
  dsimp only [Func.wp, qqbar_is_rational, qqbar_is_rational_body]
  fjoin_vars (inv := fun rc mJ => m = mJ ∧ rc = if len = 2 then 1#64 else 0#64)
  · rintro ⟨rfl, rfl⟩; fsteps_straight; exact hQ
  · fsteps_straight; refine ⟨BitVec.ofNat 64 len, hld, ?_⟩; fsteps_straight
    fbranch heq hne
    · have h2 : len = 2 := by
        have h1 := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
      exact hJ 1#64 m ⟨rfl, by simp [h2]⟩
    · have hne2 : len ≠ 2 := fun h => hne (by simp [h])
      exact hJ 0#64 m ⟨rfl, by simp [hne2]⟩

private theorem qqbar_is_zero_nonRat_wp (Γ : Env) (xPtr : BitVec 64) (len : Nat) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hld : loadVal m i64 (xPtr + 8#64) = some (BitVec.ofNat 64 len))
    (hlt : len < 2 ^ 58) (hne2 : len ≠ 2) (hQ : Q (0#64, ()) m) :
    Func.wp Γ qqbar_is_zero.body (xPtr, ()) m Q X := by
  dsimp only [Func.wp, qqbar_is_zero, qqbar_is_zero_body]
  fjoin_vars (inv := fun rc mJ => m = mJ ∧ rc = 0#64)
  · rintro ⟨rfl, rfl⟩; fsteps_straight; exact hQ
  · fsteps_straight; refine ⟨BitVec.ofNat 64 len, hld, ?_⟩; fsteps_straight
    fbranch h2 hne
    · exfalso
      have h1 := congrArg BitVec.toNat h2
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      exact hne2 h1
    · exact hJ 0#64 m ⟨rfl, rfl⟩

private theorem qqbar_is_one_nonRat_wp (Γ : Env) (xPtr : BitVec 64) (len : Nat) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hld : loadVal m i64 (xPtr + 8#64) = some (BitVec.ofNat 64 len))
    (hlt : len < 2 ^ 58) (hne2 : len ≠ 2) (hQ : Q (0#64, ()) m) :
    Func.wp Γ qqbar_is_one.body (xPtr, ()) m Q X := by
  dsimp only [Func.wp, qqbar_is_one, qqbar_is_one_body]
  fjoin_vars (inv := fun rc mJ => m = mJ ∧ rc = 0#64)
  · rintro ⟨rfl, rfl⟩; fsteps_straight; exact hQ
  · fsteps_straight; refine ⟨BitVec.ofNat 64 len, hld, ?_⟩; fsteps_straight
    fbranch h2 hne
    · exfalso
      have h1 := congrArg BitVec.toNat h2
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      exact hne2 h1
    · exact hJ 0#64 m ⟨rfl, rfl⟩

private theorem acb1Ptr_callSpecIn {fn : Sym} {f : Fn} {pred : AcbVal → Bool}
    {post : NativePost} (hmem : f ∈ flintAcb_fns) (hsig : f.sig = (fn, [i64], [i64]))
    (hspec : flintQqbarModEnv.Has (as := [i64]) (bs := [i64]) fn (fun (zPtr, ()) m Q _ =>
      ∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
        st.Wf ∧ (AcbAt st zPtr vz ⋆ R) m ∧ Q (if pred vz then 1#64 else 0#64, ()) m))
    (hpost : ∀ ins vz, ins[0]?.bind decodeInlineAcb? = some vz →
      post ins ⟨if pred vz then 1#64 else 0#64, #[]⟩) :
    QbeCallSpecIn flintQqbarModEnv flintQqbarMod fn acb1PtrAbi acbInline1Dom post := by
  refine ⟨⟨f, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmem)),
    hsig⟩, by decide, fun ins hdom => ?_, ?_⟩
  · unfold acbInline1Dom at hdom
    have hex := NativeAbi.extra_of_guardDom hdom
    simp only [Bool.and_eq_true] at hex
    exact hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    obtain ⟨hinLen, hinGet⟩ := hin
    obtain ⟨hscrLen, _⟩ := hscr
    have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have h0lt : 0 < ins.size := by
      simp [acb1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
        NativeAbi.wellFormed] at hwf
      exact hwf.1
    cases inBufs with
    | nil => simp at hinLen; omega
    | cons b0 restIn =>
      cases scrBufs with
      | cons _ _ =>
        simp [acb1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs] at hscrLen
      | nil =>
        have hb0 : b0.2 = ins[0] := hinGet 0 h0lt
        have hex := NativeAbi.extra_of_guardDom hdom
        simp only [Bool.and_eq_true] at hex
        have hget0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem h0lt
        rw [hget0] at hex
        cases hdec : decodeInlineAcb? ins[0] with
        | none => simp [hdec] at hex
        | some vz =>
          have hm1 : (Eq (ins[0].At b0.1) ⋆ (arenaMem restIn ⋆ emp)) m := by
            rw [← hb0]; simpa [arenaMem, sep_assoc] using hm
          have hacb : (AcbAt emptyPool b0.1 vz ⋆ (arenaMem restIn ⋆ emp)) m :=
            sep_mono (fun _ h => decodeInlineAcb_sound hdec b0.1 h) hm1
          exact hspec (b0.1, ()) m _ _ ⟨emptyPool, vz, arenaMem restIn ⋆ emp, emptyPool_wf, hacb,
            ⟨#[], by simp [ArenaReadsOuts, acb1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
              NativeAbi.ofArgs], hpost ins vz (by simp [hget0, hdec])⟩⟩

private theorem qqbarHdr1_callSpec_ofOk (hOk : ModuleOk flintQqbarModEnv flintQqbarMod)
    {fn : Sym} {body : Func [i64] [i64]} {post : NativePost}
    (hmem : (⟨fn, [i64], [i64], body⟩ : Fn) ∈ flintQqbar_fns)
    (hwp : ∀ (xPtr : BitVec 64) (len : Nat) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      loadVal m i64 (xPtr + 8#64) = some (BitVec.ofNat 64 len) → len < 2 ^ 58 →
      ∀ ins hdr, ins[0]?.bind decodeQqbarHdr? = some hdr → hdr.length = len →
      (∀ rc, post ins ⟨rc, #[]⟩ → Q (rc, ()) m) → Func.wp flintQqbarModEnv body (xPtr, ()) m Q X) :
    QbeCallSpec ⟨flintQqbarMod, flintQqbarModEnv, hOk⟩ fn qqbar1PtrAbi qqbarHdr1Dom post := by
  refine ⟨body, List.mem_append_right _ hmem, by decide, fun ins hdom => ?_, ?_⟩
  · unfold qqbarHdr1Dom at hdom
    have hex := NativeAbi.extra_of_guardDom hdom
    simp only [Bool.and_eq_true] at hex
    exact hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    obtain ⟨hinLen, hinGet⟩ := hin
    obtain ⟨hscrLen, _⟩ := hscr
    have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have h0lt : 0 < ins.size := by
      simp [qqbar1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
        NativeAbi.wellFormed] at hwf
      exact hwf.1
    cases inBufs with
    | nil => simp at hinLen; omega
    | cons b0 restIn =>
      cases scrBufs with
      | cons _ _ =>
        simp [qqbar1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs] at hscrLen
      | nil =>
        have hb0 : b0.2 = ins[0] := hinGet 0 h0lt
        have hex := NativeAbi.extra_of_guardDom hdom
        simp only [Bool.and_eq_true] at hex
        have hget0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem h0lt
        rw [hget0] at hex
        cases hdec : decodeQqbarHdr? ins[0] with
        | none => simp [hdec] at hex
        | some hdr =>
          have hm1 : (Eq (ins[0].At b0.1) ⋆ (arenaMem restIn ⋆ emp)) m := by
            rw [← hb0]; simpa [arenaMem, sep_assoc] using hm
          obtain ⟨hld, hlt⟩ := decodeQqbarHdr_loadLen hdec b0.1 hm1
          exact hwp b0.1 hdr.length m _ _ hld hlt ins hdr (by simp [hget0, hdec]) rfl
            (fun rc hrc => ⟨#[], by simp [ArenaReadsOuts, qqbar1PtrAbi, NativeAbi.ofBufArgs,
              ofBufArgsList, NativeAbi.ofArgs], hrc⟩)

private theorem qqbarNonRat1_callSpec_ofOk (hOk : ModuleOk flintQqbarModEnv flintQqbarMod)
    {fn : Sym} {body : Func [i64] [i64]} {post : NativePost}
    (hmem : (⟨fn, [i64], [i64], body⟩ : Fn) ∈ flintQqbar_fns)
    (hwp : ∀ (xPtr : BitVec 64) (len : Nat) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      loadVal m i64 (xPtr + 8#64) = some (BitVec.ofNat 64 len) → len < 2 ^ 58 → len ≠ 2 →
      Q (0#64, ()) m → Func.wp flintQqbarModEnv body (xPtr, ()) m Q X)
    (hpost : ∀ ins hdr, ins[0]?.bind decodeQqbarHdr? = some hdr → hdr.length ≠ 2 →
      post ins ⟨0#64, #[]⟩) :
    QbeCallSpec ⟨flintQqbarMod, flintQqbarModEnv, hOk⟩ fn qqbar1PtrAbi qqbarNonRat1Dom post := by
  refine ⟨body, List.mem_append_right _ hmem, by decide, fun ins hdom => ?_, ?_⟩
  · unfold qqbarNonRat1Dom at hdom
    have hex := NativeAbi.extra_of_guardDom hdom
    simp only [Bool.and_eq_true] at hex
    exact hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    obtain ⟨hinLen, hinGet⟩ := hin
    obtain ⟨hscrLen, _⟩ := hscr
    have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have h0lt : 0 < ins.size := by
      simp [qqbar1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
        NativeAbi.wellFormed] at hwf
      exact hwf.1
    cases inBufs with
    | nil => simp at hinLen; omega
    | cons b0 restIn =>
      cases scrBufs with
      | cons _ _ =>
        simp [qqbar1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs] at hscrLen
      | nil =>
        have hb0 : b0.2 = ins[0] := hinGet 0 h0lt
        have hex := NativeAbi.extra_of_guardDom hdom
        simp only [Bool.and_eq_true] at hex
        have hget0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem h0lt
        rw [hget0] at hex
        cases hdec : decodeQqbarHdr? ins[0] with
        | none => simp [hdec] at hex
        | some hdr =>
          simp only [hdec, bne_iff_ne] at hex
          have hm1 : (Eq (ins[0].At b0.1) ⋆ (arenaMem restIn ⋆ emp)) m := by
            rw [← hb0]; simpa [arenaMem, sep_assoc] using hm
          obtain ⟨hld, hlt⟩ := decodeQqbarHdr_loadLen hdec b0.1 hm1
          exact hwp b0.1 hdr.length m _ _ hld hlt hex.2
            ⟨#[], by simp [ArenaReadsOuts, qqbar1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
              NativeAbi.ofArgs], hpost ins hdr (by simp [hget0, hdec]) hex.2⟩

/-! ## 5. Closed `QbeCallSpecIn`, `QbeCallSpec`, & `NativeProc` Wrappers (`<= std3`) -/

public section

/-- Pure environment-level `QbeCallSpecIn` for `qqbar_clamp_prec(wp)`. -/
theorem qqbarClampPrec_callSpecIn (wp : UInt64) :
    QbeCallSpecIn flintQqbarModEnv flintQqbarMod "qqbar_clamp_prec"
      (qqbarClampPrecAbi wp) (qqbarClampPrecDom wp) (qqbarClampPrecPost wp) := by
  refine ⟨⟨qqbar_clamp_prec, List.mem_append_right _ (by simp [flintQqbar_fns]), rfl⟩,
    rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ _ _ _ m _
  have hHas : flintQqbarModEnv.Has "qqbar_clamp_prec" qqbarClampPrecSpec :=
    flintQqbarModEnv_has
      (e := ⟨"qqbar_clamp_prec", [i64], [i64], qqbarClampPrecSpec, false⟩)
      (List.mem_append_right _ (by simp [flintQqbarModuleSpecs])) rfl
  exact hHas (wp.toBitVec, ()) m _ _
    ⟨#[], by simp [ArenaReadsOuts, qqbarClampPrecAbi, NativeAbi.imms, NativeAbi.ofBufArgs,
      ofBufArgsList, NativeAbi.ofArgs], by simp [qqbarClampPrecPost]⟩

/-- Pure environment-level `QbeCallSpecIn` for `qqbar_u64_gcd(a, b)`. -/
theorem qqbarU64Gcd_callSpecIn (a b : UInt64) :
    QbeCallSpecIn flintQqbarModEnv flintQqbarMod "qqbar_u64_gcd"
      (qqbarU64GcdAbi a b) (qqbarU64GcdDom a b) (qqbarU64GcdPost a b) := by
  refine ⟨⟨qqbar_u64_gcd, List.mem_append_right _ (by simp [flintQqbar_fns]), rfl⟩,
    rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ _ _ _ m _
  have hHas : flintQqbarModEnv.Has "qqbar_u64_gcd" qqbarU64GcdSpec :=
    flintQqbarModEnv_has
      (e := ⟨"qqbar_u64_gcd", [i64, i64], [i64], qqbarU64GcdSpec, false⟩)
      (List.mem_append_right _ (by simp [flintQqbarModuleSpecs])) rfl
  exact hHas (a.toBitVec, b.toBitVec, ()) m _ _
    ⟨#[], by simp [ArenaReadsOuts, qqbarU64GcdAbi, NativeAbi.imms, NativeAbi.ofBufArgs,
      ofBufArgsList, NativeAbi.ofArgs], by simp [qqbarU64GcdPost]⟩

/-- Pure environment-level `QbeCallSpecIn` for `qqbar_u64_isqrt(n)`. -/
theorem qqbarU64Isqrt_callSpecIn (n : UInt64) :
    QbeCallSpecIn flintQqbarModEnv flintQqbarMod "qqbar_u64_isqrt"
      (qqbarU64IsqrtAbi n) (qqbarU64IsqrtDom n) (qqbarU64IsqrtPost n) := by
  refine ⟨⟨qqbar_u64_isqrt, List.mem_append_right _ (by simp [flintQqbar_fns]), rfl⟩,
    rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ _ _ _ m _
  have hHas : flintQqbarModEnv.Has "qqbar_u64_isqrt" qqbarU64IsqrtSpec :=
    flintQqbarModEnv_has
      (e := ⟨"qqbar_u64_isqrt", [i64], [i64], qqbarU64IsqrtSpec, false⟩)
      (List.mem_append_right _ (by simp [flintQqbarModuleSpecs])) rfl
  exact hHas (n.toBitVec, ()) m _ _ fun s hle hlt hbd =>
    ⟨#[], by simp [ArenaReadsOuts, qqbarU64IsqrtAbi, NativeAbi.imms, NativeAbi.ofBufArgs,
      ofBufArgsList, NativeAbi.ofArgs], by simpa [qqbarU64IsqrtPost] using ⟨hle, hlt, hbd⟩⟩

/-- Pure environment-level `QbeCallSpecIn` for `acb_is_finite(z)` on inline 80-byte `acb_t`. -/
theorem acbIsFinite_callSpecIn :
    QbeCallSpecIn flintQqbarModEnv flintQqbarMod "acb_is_finite"
      acb1PtrAbi acbInline1Dom acbIsFinitePost :=
  acb1Ptr_callSpecIn (f := acb_is_finite) (pred := AcbVal.isFinite) (by simp [flintAcb_fns]) rfl
    (flintQqbarModEnv_has (e := ⟨"acb_is_finite", [i64], [i64], acbIsFiniteFullSpec, false⟩)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (by simp [flintAcbFullSpecs])))) rfl)
    (fun _ vz h => ⟨vz, h, rfl⟩)

/-- Pure environment-level `QbeCallSpecIn` for `acb_is_zero(z)` on inline 80-byte `acb_t`. -/
theorem acbIsZero_callSpecIn :
    QbeCallSpecIn flintQqbarModEnv flintQqbarMod "acb_is_zero"
      acb1PtrAbi acbInline1Dom acbIsZeroPost :=
  acb1Ptr_callSpecIn (f := acb_is_zero) (pred := AcbVal.isExactZero) (by simp [flintAcb_fns]) rfl
    (flintQqbarModEnv_has (e := ⟨"acb_is_zero", [i64], [i64], acbIsZeroFullSpec, false⟩)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (by simp [flintAcbFullSpecs])))) rfl)
    (fun _ vz h => ⟨vz, h, rfl⟩)

/-- Pure environment-level `QbeCallSpecIn` for `acb_is_real(z)` on inline 80-byte `acb_t`. -/
theorem acbIsReal_callSpecIn :
    QbeCallSpecIn flintQqbarModEnv flintQqbarMod "acb_is_real"
      acb1PtrAbi acbInline1Dom acbIsRealPost :=
  acb1Ptr_callSpecIn (f := acb_is_real) (pred := AcbVal.isReal) (by simp [flintAcb_fns]) rfl
    (flintQqbarModEnv_has (e := ⟨"acb_is_real", [i64], [i64], acbIsRealFullSpec, false⟩)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (by simp [flintAcbFullSpecs])))) rfl)
    (fun _ vz h => ⟨vz, h, rfl⟩)

/-- Parametric `<= std3` `QbeCallSpec` for `qqbar_clamp_prec(wp)`. -/
theorem qqbarClampPrec_callSpec_ofOk (hOk : ModuleOk flintQqbarModEnv flintQqbarMod) (wp : UInt64) :
    QbeCallSpec ⟨flintQqbarMod, flintQqbarModEnv, hOk⟩ "qqbar_clamp_prec"
      (qqbarClampPrecAbi wp) (qqbarClampPrecDom wp) (qqbarClampPrecPost wp) :=
  QbeCallSpec.ofIn (qqbarClampPrec_callSpecIn wp)

/-- Parametric `<= std3` `QbeCallSpec` for `qqbar_u64_gcd(a, b)`. -/
theorem qqbarU64Gcd_callSpec_ofOk (hOk : ModuleOk flintQqbarModEnv flintQqbarMod) (a b : UInt64) :
    QbeCallSpec ⟨flintQqbarMod, flintQqbarModEnv, hOk⟩ "qqbar_u64_gcd"
      (qqbarU64GcdAbi a b) (qqbarU64GcdDom a b) (qqbarU64GcdPost a b) :=
  QbeCallSpec.ofIn (qqbarU64Gcd_callSpecIn a b)

/-- Parametric `<= std3` `QbeCallSpec` for `qqbar_u64_isqrt(n)`. -/
theorem qqbarU64Isqrt_callSpec_ofOk (hOk : ModuleOk flintQqbarModEnv flintQqbarMod) (n : UInt64) :
    QbeCallSpec ⟨flintQqbarMod, flintQqbarModEnv, hOk⟩ "qqbar_u64_isqrt"
      (qqbarU64IsqrtAbi n) (qqbarU64IsqrtDom n) (qqbarU64IsqrtPost n) :=
  QbeCallSpec.ofIn (qqbarU64Isqrt_callSpecIn n)

/-- Parametric `<= std3` `QbeCallSpec` for `qqbar_degree(x)` on 104-byte `qqbar_t` headers. -/
theorem qqbarDegree_callSpec_ofOk (hOk : ModuleOk flintQqbarModEnv flintQqbarMod) :
    QbeCallSpec ⟨flintQqbarMod, flintQqbarModEnv, hOk⟩ "qqbar_degree"
      qqbar1PtrAbi qqbarHdr1Dom qqbarDegreePost :=
  qqbarHdr1_callSpec_ofOk hOk (body := qqbar_degree.body)
    (show qqbar_degree ∈ flintQqbar_fns by simp [flintQqbar_fns])
    (fun xPtr len m Q X hld hlt ins hdr hbind hlen hQ =>
      qqbar_degree_hdr_wp flintQqbarModEnv xPtr len m Q X hld hlt
        (hQ _ ⟨hdr, hbind, by rw [hlen]⟩))

/-- Parametric `<= std3` `QbeCallSpec` for `qqbar_is_rational(x)` on 104-byte `qqbar_t` headers. -/
theorem qqbarIsRational_callSpec_ofOk (hOk : ModuleOk flintQqbarModEnv flintQqbarMod) :
    QbeCallSpec ⟨flintQqbarMod, flintQqbarModEnv, hOk⟩ "qqbar_is_rational"
      qqbar1PtrAbi qqbarHdr1Dom qqbarIsRationalPost :=
  qqbarHdr1_callSpec_ofOk hOk (body := qqbar_is_rational.body)
    (show qqbar_is_rational ∈ flintQqbar_fns by simp [flintQqbar_fns])
    (fun xPtr len m Q X hld hlt ins hdr hbind hlen hQ =>
      qqbar_is_rational_hdr_wp flintQqbarModEnv xPtr len m Q X hld hlt
        (hQ _ ⟨hdr, hbind, by rw [hlen]⟩))

/-- Parametric `<= std3` `QbeCallSpec` for `qqbar_is_zero(x)` on non-rational `qqbar_t` headers. -/
theorem qqbarIsZero_callSpec_ofOk (hOk : ModuleOk flintQqbarModEnv flintQqbarMod) :
    QbeCallSpec ⟨flintQqbarMod, flintQqbarModEnv, hOk⟩ "qqbar_is_zero"
      qqbar1PtrAbi qqbarNonRat1Dom qqbarIsZeroPost :=
  qqbarNonRat1_callSpec_ofOk hOk (body := qqbar_is_zero.body)
    (show qqbar_is_zero ∈ flintQqbar_fns by simp [flintQqbar_fns])
    (qqbar_is_zero_nonRat_wp flintQqbarModEnv)
    (fun _ hdr hbind hne => ⟨hdr, hbind, hne, rfl⟩)

/-- Parametric `<= std3` `QbeCallSpec` for `qqbar_is_one(x)` on non-rational `qqbar_t` headers. -/
theorem qqbarIsOne_callSpec_ofOk (hOk : ModuleOk flintQqbarModEnv flintQqbarMod) :
    QbeCallSpec ⟨flintQqbarMod, flintQqbarModEnv, hOk⟩ "qqbar_is_one"
      qqbar1PtrAbi qqbarNonRat1Dom qqbarIsOnePost :=
  qqbarNonRat1_callSpec_ofOk hOk (body := qqbar_is_one.body)
    (show qqbar_is_one ∈ flintQqbar_fns by simp [flintQqbar_fns])
    (qqbar_is_one_nonRat_wp flintQqbarModEnv)
    (fun _ hdr hbind hne => ⟨hdr, hbind, hne, rfl⟩)

/-- Parametric `<= std3` `QbeCallSpec` for `acb_is_finite(z)`. -/
theorem acbIsFinite_callSpec_ofOk (hOk : ModuleOk flintQqbarModEnv flintQqbarMod) :
    QbeCallSpec ⟨flintQqbarMod, flintQqbarModEnv, hOk⟩ "acb_is_finite"
      acb1PtrAbi acbInline1Dom acbIsFinitePost :=
  QbeCallSpec.ofIn acbIsFinite_callSpecIn

/-- Parametric `<= std3` `QbeCallSpec` for `acb_is_zero(z)`. -/
theorem acbIsZero_callSpec_ofOk (hOk : ModuleOk flintQqbarModEnv flintQqbarMod) :
    QbeCallSpec ⟨flintQqbarMod, flintQqbarModEnv, hOk⟩ "acb_is_zero"
      acb1PtrAbi acbInline1Dom acbIsZeroPost :=
  QbeCallSpec.ofIn acbIsZero_callSpecIn

/-- Parametric `<= std3` `QbeCallSpec` for `acb_is_real(z)`. -/
theorem acbIsReal_callSpec_ofOk (hOk : ModuleOk flintQqbarModEnv flintQqbarMod) :
    QbeCallSpec ⟨flintQqbarMod, flintQqbarModEnv, hOk⟩ "acb_is_real"
      acb1PtrAbi acbInline1Dom acbIsRealPost :=
  QbeCallSpec.ofIn acbIsReal_callSpecIn

/-- Closed `QbeCallSpec` for `qqbar_clamp_prec(wp)` on `flintQqbarUnitOf hRef`. -/
theorem qqbarClampPrec_callSpec (hRef : RealRefSpec) (wp : UInt64) :
    QbeCallSpec (flintQqbarUnitOf hRef) "qqbar_clamp_prec"
      (qqbarClampPrecAbi wp) (qqbarClampPrecDom wp) (qqbarClampPrecPost wp) :=
  qqbarClampPrec_callSpec_ofOk (flintQqbarUnitOf hRef).modOk wp

/-- Closed `QbeCallSpec` for `qqbar_u64_gcd(a, b)` on `flintQqbarUnitOf hRef`. -/
theorem qqbarU64Gcd_callSpec (hRef : RealRefSpec) (a b : UInt64) :
    QbeCallSpec (flintQqbarUnitOf hRef) "qqbar_u64_gcd"
      (qqbarU64GcdAbi a b) (qqbarU64GcdDom a b) (qqbarU64GcdPost a b) :=
  qqbarU64Gcd_callSpec_ofOk (flintQqbarUnitOf hRef).modOk a b

/-- Closed `QbeCallSpec` for `qqbar_u64_isqrt(n)` on `flintQqbarUnitOf hRef`. -/
theorem qqbarU64Isqrt_callSpec (hRef : RealRefSpec) (n : UInt64) :
    QbeCallSpec (flintQqbarUnitOf hRef) "qqbar_u64_isqrt"
      (qqbarU64IsqrtAbi n) (qqbarU64IsqrtDom n) (qqbarU64IsqrtPost n) :=
  qqbarU64Isqrt_callSpec_ofOk (flintQqbarUnitOf hRef).modOk n

/-- Closed `QbeCallSpec` for `qqbar_degree(x)` on `flintQqbarUnitOf hRef`. -/
theorem qqbarDegree_callSpec (hRef : RealRefSpec) :
    QbeCallSpec (flintQqbarUnitOf hRef) "qqbar_degree"
      qqbar1PtrAbi qqbarHdr1Dom qqbarDegreePost :=
  qqbarDegree_callSpec_ofOk (flintQqbarUnitOf hRef).modOk

/-- Closed `QbeCallSpec` for `qqbar_is_rational(x)` on `flintQqbarUnitOf hRef`. -/
theorem qqbarIsRational_callSpec (hRef : RealRefSpec) :
    QbeCallSpec (flintQqbarUnitOf hRef) "qqbar_is_rational"
      qqbar1PtrAbi qqbarHdr1Dom qqbarIsRationalPost :=
  qqbarIsRational_callSpec_ofOk (flintQqbarUnitOf hRef).modOk

/-- Closed `QbeCallSpec` for `qqbar_is_zero(x)` on `flintQqbarUnitOf hRef`. -/
theorem qqbarIsZero_callSpec (hRef : RealRefSpec) :
    QbeCallSpec (flintQqbarUnitOf hRef) "qqbar_is_zero"
      qqbar1PtrAbi qqbarNonRat1Dom qqbarIsZeroPost :=
  qqbarIsZero_callSpec_ofOk (flintQqbarUnitOf hRef).modOk

/-- Closed `QbeCallSpec` for `qqbar_is_one(x)` on `flintQqbarUnitOf hRef`. -/
theorem qqbarIsOne_callSpec (hRef : RealRefSpec) :
    QbeCallSpec (flintQqbarUnitOf hRef) "qqbar_is_one"
      qqbar1PtrAbi qqbarNonRat1Dom qqbarIsOnePost :=
  qqbarIsOne_callSpec_ofOk (flintQqbarUnitOf hRef).modOk

/-- Closed `QbeCallSpec` for `acb_is_finite(z)` on `flintQqbarUnitOf hRef`. -/
theorem acbIsFinite_callSpec (hRef : RealRefSpec) :
    QbeCallSpec (flintQqbarUnitOf hRef) "acb_is_finite"
      acb1PtrAbi acbInline1Dom acbIsFinitePost :=
  acbIsFinite_callSpec_ofOk (flintQqbarUnitOf hRef).modOk

/-- Closed `QbeCallSpec` for `acb_is_zero(z)` on `flintQqbarUnitOf hRef`. -/
theorem acbIsZero_callSpec (hRef : RealRefSpec) :
    QbeCallSpec (flintQqbarUnitOf hRef) "acb_is_zero"
      acb1PtrAbi acbInline1Dom acbIsZeroPost :=
  acbIsZero_callSpec_ofOk (flintQqbarUnitOf hRef).modOk

/-- Closed `QbeCallSpec` for `acb_is_real(z)` on `flintQqbarUnitOf hRef`. -/
theorem acbIsReal_callSpec (hRef : RealRefSpec) :
    QbeCallSpec (flintQqbarUnitOf hRef) "acb_is_real"
      acb1PtrAbi acbInline1Dom acbIsRealPost :=
  acbIsReal_callSpec_ofOk (flintQqbarUnitOf hRef).modOk

/-- Arch-free `NativeProc` for `qqbar_clamp_prec(wp)`. -/
@[expose] def qqbarClampPrecProc (hRef : RealRefSpec) (wp : UInt64) : NativeProc :=
  ⟨flintQqbarUnitOf hRef, "qqbar_clamp_prec", qqbarClampPrecAbi wp, qqbarClampPrecDom wp,
    qqbarClampPrecPost wp, qqbarClampPrec_callSpec hRef wp⟩

/-- Arch-free `NativeProc` for `qqbar_u64_gcd(a, b)`. -/
@[expose] def qqbarU64GcdProc (hRef : RealRefSpec) (a b : UInt64) : NativeProc :=
  ⟨flintQqbarUnitOf hRef, "qqbar_u64_gcd", qqbarU64GcdAbi a b, qqbarU64GcdDom a b,
    qqbarU64GcdPost a b, qqbarU64Gcd_callSpec hRef a b⟩

/-- Arch-free `NativeProc` for `qqbar_u64_isqrt(n)`. -/
@[expose] def qqbarU64IsqrtProc (hRef : RealRefSpec) (n : UInt64) : NativeProc :=
  ⟨flintQqbarUnitOf hRef, "qqbar_u64_isqrt", qqbarU64IsqrtAbi n, qqbarU64IsqrtDom n,
    qqbarU64IsqrtPost n, qqbarU64Isqrt_callSpec hRef n⟩

/-- Arch-free `NativeProc` for `qqbar_degree(x)`. -/
@[expose] def qqbarDegreeProc (hRef : RealRefSpec) : NativeProc :=
  ⟨flintQqbarUnitOf hRef, "qqbar_degree", qqbar1PtrAbi, qqbarHdr1Dom, qqbarDegreePost,
    qqbarDegree_callSpec hRef⟩

/-- Arch-free `NativeProc` for `qqbar_is_rational(x)`. -/
@[expose] def qqbarIsRationalProc (hRef : RealRefSpec) : NativeProc :=
  ⟨flintQqbarUnitOf hRef, "qqbar_is_rational", qqbar1PtrAbi, qqbarHdr1Dom, qqbarIsRationalPost,
    qqbarIsRational_callSpec hRef⟩

/-- Arch-free `NativeProc` for `qqbar_is_zero(x)`. -/
@[expose] def qqbarIsZeroProc (hRef : RealRefSpec) : NativeProc :=
  ⟨flintQqbarUnitOf hRef, "qqbar_is_zero", qqbar1PtrAbi, qqbarNonRat1Dom, qqbarIsZeroPost,
    qqbarIsZero_callSpec hRef⟩

/-- Arch-free `NativeProc` for `qqbar_is_one(x)`. -/
@[expose] def qqbarIsOneProc (hRef : RealRefSpec) : NativeProc :=
  ⟨flintQqbarUnitOf hRef, "qqbar_is_one", qqbar1PtrAbi, qqbarNonRat1Dom, qqbarIsOnePost,
    qqbarIsOne_callSpec hRef⟩

/-- Arch-free `NativeProc` for `acb_is_finite(z)`. -/
@[expose] def acbIsFiniteProc (hRef : RealRefSpec) : NativeProc :=
  ⟨flintQqbarUnitOf hRef, "acb_is_finite", acb1PtrAbi, acbInline1Dom, acbIsFinitePost,
    acbIsFinite_callSpec hRef⟩

/-- Arch-free `NativeProc` for `acb_is_zero(z)`. -/
@[expose] def acbIsZeroProc (hRef : RealRefSpec) : NativeProc :=
  ⟨flintQqbarUnitOf hRef, "acb_is_zero", acb1PtrAbi, acbInline1Dom, acbIsZeroPost,
    acbIsZero_callSpec hRef⟩

/-- Arch-free `NativeProc` for `acb_is_real(z)`. -/
@[expose] def acbIsRealProc (hRef : RealRefSpec) : NativeProc :=
  ⟨flintQqbarUnitOf hRef, "acb_is_real", acb1PtrAbi, acbInline1Dom, acbIsRealPost,
    acbIsReal_callSpec hRef⟩

/-! ## 6. Non-Vacuity Witnesses & `#assert_std3` Guards -/

private def sampleInlineZeroArbBytes : List UInt8 :=
  Int.toBytes 8 1 ++ Int.toBytes 8 0 ++ Int.toBytes 8 0 ++
  Int.toBytes 8 0 ++ Int.toBytes 8 0

private def sampleInlineZeroAcbBytes : List UInt8 :=
  sampleInlineZeroArbBytes ++ sampleInlineZeroArbBytes

private def sampleQqbarDeg2Bytes : List UInt8 :=
  Int.toBytes 8 0 ++ Int.toBytes 8 3 ++ Int.toBytes 8 3 ++ sampleInlineZeroAcbBytes

/-- Non-vacuity witness: `acbInline1Dom` admits the zero inline `acb_t` byte buffer. -/
theorem acbInline1Dom_nonvac : ∃ ins, acbInline1Dom ins = true :=
  ⟨#[sampleInlineZeroAcbBytes], by decide⟩

/-- Non-vacuity witness: `qqbarHdr1Dom` admits a degree-2 `qqbar_t` header byte buffer. -/
theorem qqbarHdr1Dom_nonvac : ∃ ins, qqbarHdr1Dom ins = true :=
  ⟨#[sampleQqbarDeg2Bytes], by decide⟩

/-- Non-vacuity witness: `qqbarNonRat1Dom` admits a degree-2 (`length = 3 ≠ 2`) `qqbar_t` header. -/
theorem qqbarNonRat1Dom_nonvac : ∃ ins, qqbarNonRat1Dom ins = true :=
  ⟨#[sampleQqbarDeg2Bytes], by decide⟩

/-- Every canonical export in `flintQqbarExports` is defined in `flintQqbarMod.fns`. -/
theorem flintQqbarExports_mem :
    ∀ s ∈ flintQqbarExports, s ∈ flintQqbarMod.fns.map Fn.name := by
  intro s hs
  simp only [flintQqbarExports, List.mem_cons, List.not_mem_nil, or_false] at hs
  have hsub : ∀ nm ∈ flintQqbar_fns.map Fn.name,
      nm ∈ flintQqbarMod.fns.map Fn.name := fun nm h => by
    simp only [flintQqbarMod, List.map_append, List.mem_append]
    exact Or.inr h
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hsub _ (by simp [flintQqbar_fns, qqbar_add])
  · exact hsub _ (by simp [flintQqbar_fns, qqbar_sub])
  · exact hsub _ (by simp [flintQqbar_fns, qqbar_mul])
  · exact hsub _ (by simp [flintQqbar_fns, qqbar_div])
  · exact hsub _ (by simp [flintQqbar_fns, qqbar_pow_ui])
  · exact hsub _ (by simp [flintQqbar_fns, qqbar_abs])
  · exact hsub _ (by simp [flintQqbar_fns, qqbar_cmp_re])
  · exact hsub _ (by simp [flintQqbar_fns, qqbar_cmp_im])

#assert_std3 flintQqbarMod_ok
#assert_std3 flintQqbarSegCert
#assert_std3 qqbarTrigLaws_of_ref
#assert_std3 qqbarClampPrec_callSpecIn
#assert_std3 qqbarU64Gcd_callSpecIn
#assert_std3 qqbarU64Isqrt_callSpecIn
#assert_std3 acbIsFinite_callSpecIn
#assert_std3 acbIsZero_callSpecIn
#assert_std3 acbIsReal_callSpecIn
#assert_std3 qqbarClampPrec_callSpec_ofOk
#assert_std3 qqbarU64Gcd_callSpec_ofOk
#assert_std3 qqbarU64Isqrt_callSpec_ofOk
#assert_std3 qqbarDegree_callSpec_ofOk
#assert_std3 qqbarIsRational_callSpec_ofOk
#assert_std3 qqbarIsZero_callSpec_ofOk
#assert_std3 qqbarIsOne_callSpec_ofOk
#assert_std3 acbIsFinite_callSpec_ofOk
#assert_std3 acbIsZero_callSpec_ofOk
#assert_std3 acbIsReal_callSpec_ofOk
#assert_std3 acbInline1Dom_nonvac
#assert_std3 qqbarHdr1Dom_nonvac
#assert_std3 qqbarNonRat1Dom_nonvac
#assert_std3 flintQqbarExports_mem

#assert_std3 flintQqbarUnitOf
#assert_std3 flintQqbarUnit
#assert_std3 flintQqbarInterpReal
#assert_std3 qqbarClampPrec_callSpec
#assert_std3 qqbarU64Gcd_callSpec
#assert_std3 qqbarU64Isqrt_callSpec
#assert_std3 qqbarDegree_callSpec
#assert_std3 qqbarIsRational_callSpec
#assert_std3 qqbarIsZero_callSpec
#assert_std3 qqbarIsOne_callSpec
#assert_std3 acbIsFinite_callSpec
#assert_std3 acbIsZero_callSpec
#assert_std3 acbIsReal_callSpec

end

end LeanQbe.T.Examples.Flint.Proofs
