/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arf
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Proofs.ArfOps
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Exec.Abi
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Arch-Free `QbeUnit` & `QbeCallSpec` Wrappers for FLINT / Arb `arf` (`Flint/Proofs/ArfUnit.lean`)

Packages the committed `106`-function `flintArfMod_ok` whole-module FrameCalc certificate
(`44` `Std.BigNum` + `30` `Mag` + `32` `Arf`, `<= std3`, `0` externs, `0` exits, acyclic) into:
* `flintArfUnit : QbeUnit` and `@[interp_realization] flintArfInterpReal`
* `flintArfExports`: canonical `14`-symbol native export table for dual-arch `NativeFlintArf`
* Decidable byte-slice codecs `decodeInlineArf?` (`24` B `arf_t`) and `decodeMag?` (`16` B `mag_t`)
* Closed, non-vacuous `QbeCallSpec` & `NativeProc` wrappers (`<= std3`, `#assert_std3`) for:
  `arf_is_zero`, `arf_is_finite`, `arf_is_nan`, `arf_set_fmpz`, `mag_cmp`, and `mag_isqrt_ceil`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Exec
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Spec

/-! ## 1. `QbeUnit`, `@[interp_realization]`, & Canonical Native Export Table -/

@[expose] public section

/-- Verified arch-free `QbeUnit` for FLINT / Arb `Std.BigNum + mag + arf` (`106` functions). -/
def flintArfUnit : QbeUnit :=
  ⟨flintArfMod, flintArfEnv, flintArfMod_ok⟩

/-- Registered verified interpreter realization for `flintArfUnit`. -/
@[interp_realization]
def flintArfInterpReal : InterpRealization flintArfUnit :=
  InterpRealization.ofUnit flintArfUnit rfl

/-- Canonical exported `arf_*` / `mag_*` entrypoints realized on both x86-64 and AArch64. -/
def flintArfExports : List Sym :=
  [ "arf_is_zero"
  , "arf_is_finite"
  , "arf_is_nan"
  , "arf_set_fmpz"
  , "arf_sgn"
  , "arf_cmp"
  , "arf_add_err"
  , "arf_sub_err"
  , "arf_mul_err"
  , "arf_div_err"
  , "arf_set_fmpq_err"
  , "arf_sqrt_err"
  , "mag_cmp"
  , "mag_isqrt_ceil"
  ]

/-! ## 2. Pure Byte-Slice Codecs for `arf_t` (`24` B) and `mag_t` (`16` B) -/

/-- Decode an 8-byte little-endian slice into a 64-bit word. -/
def decodeWord64LE (bs : List UInt8) : BitVec 64 :=
  BitVec.ofInt 64 (Int.ofBytes bs)

/-- Decode a 63-bit inline `BigInt` handle (`lsb = 1`) into its exact signed integer. -/
def decodeInlineBigInt? (h : BitVec 64) : Option Int :=
  if h &&& 1#64 == 1#64 then some ((h.toInt - 1) / 2) else none

/-- Decode a 24-byte `arf_t` buffer (`mant@0, exp@8, special@16`) with inline mantissa. -/
def decodeInlineArf? (bs : List UInt8) : Option ArfVal :=
  if bs.length == 24 then
    let mant := decodeWord64LE (bs.take 8)
    let exp := decodeWord64LE ((bs.drop 8).take 8)
    let spec := decodeWord64LE (bs.drop 16)
    if spec == 0#64 then
      match decodeInlineBigInt? mant with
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
def magWordWfBool (man exp : BitVec 64) : Bool :=
  (man == 0#64 && exp == 0#64) ||
  (man == magInfMan && exp == 0#64) ||
  (decide (magLimbMin ≤ man.toNat) && decide (man.toNat < magLimbTop) &&
    decide (-magExpBound ≤ exp.toInt) && decide (exp.toInt ≤ magExpBound))

/-- Decode a 16-byte `mag_t` buffer (`man@0, exp@8`) into its well-formed `Option Rat` value. -/
def decodeMag? (bs : List UInt8) : Option (Option Rat) :=
  if bs.length == 16 then
    let man := decodeWord64LE (bs.take 8)
    let exp := decodeWord64LE (bs.drop 8)
    if magWordWfBool man exp then some (MagWord.val man exp) else none
  else none

/-! ## 3. Native ABIs, Decidable Domains, & Postconditions -/

/-- 1-pointer read-only ABI for `arf_is_zero` / `arf_is_finite` / `arf_is_nan`. -/
def arf1PtrAbi : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtr]

/-- Decidable domain: 1 input buffer encoding a well-formed inline `arf_t` (`24` B). -/
def arfInline1Dom : NativeDom :=
  arf1PtrAbi.guardDom fun ins =>
    nativeArenaDom arf1PtrAbi maxNativeArenaBytes ins &&
    match ins[0]? with
    | some bs => (decodeInlineArf? bs).isSome
    | none => false

/-- Postcondition for `arf_is_zero`. -/
def arfIsZeroPost : NativePost := fun ins obs =>
  ∃ vx : ArfVal, ins[0]?.bind decodeInlineArf? = some vx ∧
    obs.rc = if vx = .finite 0 then 1#64 else 0#64

/-- Postcondition for `arf_is_finite`. -/
def arfIsFinitePost : NativePost := fun ins obs =>
  ∃ vx : ArfVal, ins[0]?.bind decodeInlineArf? = some vx ∧
    obs.rc = match vx with | .finite _ => 1#64 | _ => 0#64

/-- Postcondition for `arf_is_nan`. -/
def arfIsNanPost : NativePost := fun ins obs =>
  ∃ vx : ArfVal, ins[0]?.bind decodeInlineArf? = some vx ∧
    obs.rc = if vx = .nan then 1#64 else 0#64

/-- Scratch-output ABI for `arf_set_fmpz(res, zH)` reading back the written `24`-byte `arf_t`. -/
def arfSetFmpzAbi (z : Int) : NativeAbi :=
  NativeAbi.ofBufArgs #[.scratchPtr 24 (some 24), .val (encodeInline z).toNat.toUInt64]

/-- Decidable domain for `arf_set_fmpz`: zero inputs, valid arena. -/
def arfSetFmpzDom (z : Int) : NativeDom :=
  nativeArenaDom (arfSetFmpzAbi z) maxNativeArenaBytes

/-- Postcondition for `arf_set_fmpz(res, encodeInline z)`: returns `1` and writes `.finite z`. -/
def arfSetFmpzPost (z : Int) : NativePost := fun _ obs =>
  obs.rc = 1#64 ∧
  ∃ outBs : List UInt8, obs.outs = #[outBs] ∧
    decodeInlineArf? outBs = some (.finite (z : Rat))

/-- 2-pointer read-only ABI for `mag_cmp(x, y)`. -/
def mag2PtrAbi : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtr, .roPtr]

/-- Decidable domain: 2 input buffers each encoding a well-formed `mag_t` (`16` B). -/
def mag2Dom : NativeDom :=
  mag2PtrAbi.guardDom fun ins =>
    nativeArenaDom mag2PtrAbi maxNativeArenaBytes ins &&
    match ins[0]?, ins[1]? with
    | some bx, some by_ => (decodeMag? bx).isSome && (decodeMag? by_).isSome
    | _, _ => false

/-- Postcondition for `mag_cmp(x, y)`: returns exact `BitVec.ofInt 64 (magCmpVal vx vy)`. -/
def magCmpPost : NativePost := fun ins obs =>
  ∃ vx vy : Option Rat,
    ins[0]?.bind decodeMag? = some vx ∧
    ins[1]?.bind decodeMag? = some vy ∧
    obs.rc = BitVec.ofInt 64 (magCmpVal vx vy)

/-- Immediate-only ABI for `mag_isqrt_ceil(u)`. -/
def magIsqrtAbi (u : UInt64) : NativeAbi :=
  NativeAbi.imms #[u]

/-- Decidable domain for `mag_isqrt_ceil(u)`. -/
def magIsqrtDom (u : UInt64) : NativeDom :=
  nativeArenaDom (magIsqrtAbi u) maxNativeArenaBytes

/-- Postcondition for `mag_isqrt_ceil(u)`: returns exact `⌈√u⌉ < 2^31`. -/
def magIsqrtPost (u : UInt64) : NativePost := fun _ obs =>
  u.toNat ≤ obs.rc.toNat * obs.rc.toNat ∧
  (obs.rc.toNat - 1) * (obs.rc.toNat - 1) < u.toNat ∧
  obs.rc.toNat < 2 ^ 31

end

/-! ## 4. Private Byte-Layout & Inline-Handle Lemmas -/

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

private theorem toBytes_decodeWord64LE {bs : List UInt8} (hl : bs.length = 8) :
    Int.toBytes 8 (decodeWord64LE bs).toInt = bs := by
  unfold decodeWord64LE
  rw [toBytes_ofInt64_eq, ← hl, Int.toBytes_ofBytes_all]

private theorem eq_At_8_eq_cell64 (p : BitVec 64) {bs : List UInt8} (hl : bs.length = 8) :
    Eq (bs.At p) = cell64 p (decodeWord64LE bs) := by
  change Eq (bs.At p) = Eq ((Int.toBytes 8 (decodeWord64LE bs).toInt).At p)
  rw [toBytes_decodeWord64LE hl]

private theorem eq_At_16_eq_cells (p : BitVec 64) {bs : List UInt8} (hl : bs.length = 16) :
    Eq (bs.At p) =
      (cell64 p (decodeWord64LE (bs.take 8)) ⋆
       cell64 (p + 8#64) (decodeWord64LE (bs.drop 8))) := by
  have hl0 : (bs.take 8).length = 8 := by simp [hl]
  have hl1 : (bs.drop 8).length = 8 := by simp [hl]
  have hcat : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
  have hsep := Mem.At_append_sep (bs.take 8) (bs.drop 8) p (by omega)
  rw [← hcat, hl0, eq_At_8_eq_cell64 p hl0, eq_At_8_eq_cell64 (p + 8#64) hl1] at hsep
  exact hsep

private theorem eq_At_24_eq_cells (p : BitVec 64) {bs : List UInt8} (hl : bs.length = 24) :
    Eq (bs.At p) =
      (cell64 p (decodeWord64LE (bs.take 8)) ⋆
       cell64 (p + 8#64) (decodeWord64LE ((bs.drop 8).take 8)) ⋆
       cell64 (p + 16#64) (decodeWord64LE (bs.drop 16))) := by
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

private theorem decodeInlineBigInt_sound {h : BitVec 64} {z : Int}
    (hdec : decodeInlineBigInt? h = some z) :
    isInlineInt z ∧ h = encodeInline z := by
  unfold decodeInlineBigInt? at hdec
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
    have hoddInt : (h.toInt - 1) % 2 = 0 := by omega
    have h2z : 2 * ((h.toInt - 1) / 2) + 1 = h.toInt := by omega
    refine ⟨?_, ?_⟩
    · unfold isInlineInt; omega
    · unfold encodeInline
      rw [h2z, BitVec.ofInt_toInt]
  · cases hdec

private theorem decodeInlineArf_sound {bs : List UInt8} {vx : ArfVal}
    (hdec : decodeInlineArf? bs = some vx) (p : BitVec 64) {m : Mem 64}
    (hm : Eq (bs.At p) m) : ArfAt emptyPool p vx m := by
  unfold decodeInlineArf? at hdec
  split at hdec
  · rename_i hlen
    have hl : bs.length = 24 := beq_iff_eq.mp hlen
    rw [eq_At_24_eq_cells p hl] at hm
    refine ⟨decodeWord64LE (bs.take 8), decodeWord64LE ((bs.drop 8).take 8),
      decodeWord64LE (bs.drop 16), ?_, hm⟩
    dsimp only at hdec
    split at hdec
    · rename_i hsp0
      cases hbi : decodeInlineBigInt? (decodeWord64LE (bs.take 8)) with
      | none => simp [hbi] at hdec
      | some z =>
        simp only [hbi] at hdec
        split at hdec
        · rename_i hcond
          injection hdec with hvx; subst hvx
          have ⟨hInl, hEnc⟩ := decodeInlineBigInt_sound hbi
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

private theorem magWordWfBool_sound {man exp : BitVec 64}
    (h : magWordWfBool man exp = true) : MagWord.Wf man exp := by
  unfold magWordWfBool at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (h0 | hinf) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl hinf)
  · exact Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)

private theorem decodeMag_sound {bs : List UInt8} {v : Option Rat}
    (hdec : decodeMag? bs = some v) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (bs.At p) ⋆ R) m) :
    ∃ xm xe : BitVec 64,
      loadVal m i64 p = some xm ∧ loadVal m i64 (p + 8#64) = some xe ∧
      MagWord.Wf xm xe ∧ MagWord.val xm xe = v := by
  unfold decodeMag? at hdec
  split at hdec
  · rename_i hlen
    have hl : bs.length = 16 := beq_iff_eq.mp hlen
    dsimp only at hdec
    split at hdec
    · rename_i hwf
      injection hdec with hv
      rw [eq_At_16_eq_cells p hl] at hm
      refine ⟨decodeWord64LE (bs.take 8), decodeWord64LE (bs.drop 8),
        loadVal_cell (by decide) (by framecalc using hm),
        loadVal_cell (by decide) (by framecalc using hm),
        magWordWfBool_sound hwf, hv⟩
    · cases hdec
  · cases hdec

private theorem decodeWord64LE_toBytes (w : BitVec 64) :
    decodeWord64LE (Int.toBytes 8 w.toInt) = w :=
  BitVec.ofInt_ofBytes_toBytes 64 8 rfl w

private theorem decodeInlineBigInt_encodeInline {z : Int} (hz : isInlineInt z) :
    decodeInlineBigInt? (encodeInline z) = some z := by
  unfold decodeInlineBigInt? encodeInline isInlineInt at *
  have htoInt : (BitVec.ofInt 64 (2 * z + 1)).toInt = 2 * z + 1 := by
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  have hodd : (BitVec.ofInt 64 (2 * z + 1) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    have hnat : (BitVec.ofInt 64 (2 * z + 1)).toNat = ((2 * z + 1) % (2 ^ 64 : Int)).toNat := by
      simp [BitVec.toNat_ofInt]
    rw [hnat]; omega
  simp [hodd, htoInt]

private theorem arfAt_emptyPool_to_bytes24 {p : BitVec 64} {q : Rat} {m : Mem 64}
    (h : ArfAt emptyPool p (.finite q) m) :
    ∃ bs : List UInt8, bs.length = 24 ∧ Eq (bs.At p) m ∧
      decodeInlineArf? bs = some (.finite q) := by
  obtain ⟨mant, exp, spec, hwf, hcells⟩ := h
  obtain ⟨rfl, z', hden, hz0, helo, hehi, hq⟩ := hwf
  have ⟨hInl, hMant⟩ : isInlineInt z' ∧ mant = encodeInline z' := by
    rcases hden with h1 | ⟨_, _, _, hlen, _, _, _, _, _, _⟩
    · exact h1
    · exfalso; dsimp only [emptyPool] at hlen; omega
  let b0 := Int.toBytes 8 mant.toInt
  let b1 := Int.toBytes 8 exp.toInt
  let b2 := Int.toBytes 8 (0#64 : BitVec 64).toInt
  have hl0 : b0.length = 8 := Int.toBytes_length 8 mant.toInt
  have hl1 : b1.length = 8 := Int.toBytes_length 8 exp.toInt
  have hl2 : b2.length = 8 := Int.toBytes_length 8 (0#64 : BitVec 64).toInt
  let bs := b0 ++ b1 ++ b2
  have hbsLen : bs.length = 24 := by simp [bs, hl0, hl1, hl2]
  have hmEq : Eq (bs.At p) m := by
    have hsep1 := Mem.At_append_sep b1 b2 (p + 8#64) (by omega)
    rw [hl1, BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl] at hsep1
    have hsep0 := Mem.At_append_sep b0 (b1 ++ b2) p (by simp [hl0, hl1, hl2])
    rw [hl0, hsep1] at hsep0
    have hcells' : (Eq (b0.At p) ⋆ (Eq (b1.At (p + 8#64)) ⋆ Eq (b2.At (p + 16#64)))) m := by
      framecalc using hcells
    rw [← hsep0] at hcells'
    simpa [bs, List.append_assoc] using hcells'
  have ht0 : bs.take 8 = b0 := by
    simp [bs, List.append_assoc, hl0]
  have ht1 : (bs.drop 8).take 8 = b1 := by
    simp [bs, List.append_assoc, hl0, hl1]
  have ht2 : bs.drop 16 = b2 := by
    have h1 : bs = (b0 ++ b1) ++ b2 := rfl
    rw [h1, List.drop_append_of_le_length (by simp [hl0, hl1])]
    simp [hl0, hl1]
  refine ⟨bs, hbsLen, hmEq, ?_⟩
  unfold decodeInlineArf?
  rw [ht0, ht1, ht2]
  dsimp only [b0, b1, b2]
  rw [decodeWord64LE_toBytes, decodeWord64LE_toBytes, decodeWord64LE_toBytes,
    hMant, decodeInlineBigInt_encodeInline hInl]
  have hcond : (z' != 0 || exp == 0#64) = true := by
    by_cases h : z' = 0
    · simp [hz0 h]
    · simp [h]
  simp [hbsLen, helo, hehi, hcond, hq]

/-! ## 5. Closed `QbeCallSpec` & `NativeProc` Wrappers (`<= std3`) -/

private theorem flintArfSpecs_nodup :
    ((bigNumSpecs ++ flintMagSpecs ++ flintArfSpecs).map SpecEntry.name).Nodup := by
  decide

private theorem flintArfEnv_has {e : SpecEntry}
    (hmem : e ∈ bigNumSpecs ++ flintMagSpecs ++ flintArfSpecs)
    (hnoex : e.noExit = false) :
    flintArfEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self flintArfSpecs_nodup).has_of_noExit_false hmem hnoex

private theorem flintArfEnv_has_true {e : SpecEntry}
    (hmem : e ∈ bigNumSpecs ++ flintMagSpecs ++ flintArfSpecs) (hx : e.spec.XFree) :
    flintArfEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self flintArfSpecs_nodup).has hmem hx

public section

/-- Closed `QbeCallSpec` for `arf_is_zero(x)`. -/
theorem arfIsZero_callSpec :
    QbeCallSpec flintArfUnit "arf_is_zero" arf1PtrAbi arfInline1Dom arfIsZeroPost := by
  refine QbeCallSpec.ofIn ⟨⟨arf_is_zero, by simp [flintArfUnit, flintArfMod, flintArf_fns], rfl⟩,
    by decide, fun ins hdom => ?_, ?_⟩
  · unfold arfInline1Dom at hdom
    have hex := NativeAbi.extra_of_guardDom hdom
    simp only [Bool.and_eq_true] at hex
    exact hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    obtain ⟨hinLen, hinGet⟩ := hin
    obtain ⟨hscrLen, _⟩ := hscr
    have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have h0lt : 0 < ins.size := by
      simp [arf1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
        NativeAbi.wellFormed] at hwf
      exact hwf.1
    cases inBufs with
    | nil => simp at hinLen; omega
    | cons b0 restIn =>
      cases scrBufs with
      | cons _ _ =>
        simp [arf1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs] at hscrLen
      | nil =>
        have hb0 : b0.2 = ins[0] := hinGet 0 h0lt
        have hex := NativeAbi.extra_of_guardDom hdom
        simp only [Bool.and_eq_true] at hex
        have hget0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem h0lt
        rw [hget0] at hex
        cases hdec : decodeInlineArf? ins[0] with
        | none => simp [hdec] at hex
        | some vx =>
          have hHas : flintArfEnv.Has "arf_is_zero" arfIsZeroSpec :=
            flintArfEnv_has (e := ⟨"arf_is_zero", [i64], [i64], arfIsZeroSpec, false⟩)
              (by simp [flintArfSpecs]) rfl
          have hm1 : (Eq (ins[0].At b0.1) ⋆ (arenaMem restIn ⋆ emp)) m := by
            rw [← hb0]; simpa [arenaMem, sep_assoc] using hm
          have harf : (ArfAt emptyPool b0.1 vx ⋆ (arenaMem restIn ⋆ emp)) m :=
            sep_mono (fun _ h => decodeInlineArf_sound hdec b0.1 h) hm1
          exact hHas (b0.1, ()) m _ _ ⟨emptyPool, vx, arenaMem restIn ⋆ emp, emptyPool_wf, harf,
            ⟨#[], by simp [ArenaReadsOuts, arf1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
              NativeAbi.ofArgs], vx, by simp [hget0, hdec], rfl⟩⟩

/-- Closed `QbeCallSpec` for `arf_is_finite(x)`. -/
theorem arfIsFinite_callSpec :
    QbeCallSpec flintArfUnit "arf_is_finite" arf1PtrAbi arfInline1Dom arfIsFinitePost := by
  refine QbeCallSpec.ofIn ⟨⟨arf_is_finite, by simp [flintArfUnit, flintArfMod, flintArf_fns], rfl⟩,
    by decide, fun ins hdom => ?_, ?_⟩
  · unfold arfInline1Dom at hdom
    have hex := NativeAbi.extra_of_guardDom hdom
    simp only [Bool.and_eq_true] at hex
    exact hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    obtain ⟨hinLen, hinGet⟩ := hin
    obtain ⟨hscrLen, _⟩ := hscr
    have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have h0lt : 0 < ins.size := by
      simp [arf1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
        NativeAbi.wellFormed] at hwf
      exact hwf.1
    cases inBufs with
    | nil => simp at hinLen; omega
    | cons b0 restIn =>
      cases scrBufs with
      | cons _ _ =>
        simp [arf1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs] at hscrLen
      | nil =>
        have hb0 : b0.2 = ins[0] := hinGet 0 h0lt
        have hex := NativeAbi.extra_of_guardDom hdom
        simp only [Bool.and_eq_true] at hex
        have hget0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem h0lt
        rw [hget0] at hex
        cases hdec : decodeInlineArf? ins[0] with
        | none => simp [hdec] at hex
        | some vx =>
          have hHas : flintArfEnv.Has "arf_is_finite" arfIsFiniteSpec :=
            flintArfEnv_has (e := ⟨"arf_is_finite", [i64], [i64], arfIsFiniteSpec, false⟩)
              (by simp [flintArfSpecs]) rfl
          have hm1 : (Eq (ins[0].At b0.1) ⋆ (arenaMem restIn ⋆ emp)) m := by
            rw [← hb0]; simpa [arenaMem, sep_assoc] using hm
          have harf : (ArfAt emptyPool b0.1 vx ⋆ (arenaMem restIn ⋆ emp)) m :=
            sep_mono (fun _ h => decodeInlineArf_sound hdec b0.1 h) hm1
          exact hHas (b0.1, ()) m _ _ ⟨emptyPool, vx, arenaMem restIn ⋆ emp, emptyPool_wf, harf,
            ⟨#[], by simp [ArenaReadsOuts, arf1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
              NativeAbi.ofArgs], vx, by simp [hget0, hdec], rfl⟩⟩

/-- Closed `QbeCallSpec` for `arf_is_nan(x)`. -/
theorem arfIsNan_callSpec :
    QbeCallSpec flintArfUnit "arf_is_nan" arf1PtrAbi arfInline1Dom arfIsNanPost := by
  refine QbeCallSpec.ofIn ⟨⟨arf_is_nan, by simp [flintArfUnit, flintArfMod, flintArf_fns], rfl⟩,
    by decide, fun ins hdom => ?_, ?_⟩
  · unfold arfInline1Dom at hdom
    have hex := NativeAbi.extra_of_guardDom hdom
    simp only [Bool.and_eq_true] at hex
    exact hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    obtain ⟨hinLen, hinGet⟩ := hin
    obtain ⟨hscrLen, _⟩ := hscr
    have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have h0lt : 0 < ins.size := by
      simp [arf1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
        NativeAbi.wellFormed] at hwf
      exact hwf.1
    cases inBufs with
    | nil => simp at hinLen; omega
    | cons b0 restIn =>
      cases scrBufs with
      | cons _ _ =>
        simp [arf1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs] at hscrLen
      | nil =>
        have hb0 : b0.2 = ins[0] := hinGet 0 h0lt
        have hex := NativeAbi.extra_of_guardDom hdom
        simp only [Bool.and_eq_true] at hex
        have hget0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem h0lt
        rw [hget0] at hex
        cases hdec : decodeInlineArf? ins[0] with
        | none => simp [hdec] at hex
        | some vx =>
          have hHas : flintArfEnv.Has "arf_is_nan" arfIsNanSpec :=
            flintArfEnv_has (e := ⟨"arf_is_nan", [i64], [i64], arfIsNanSpec, false⟩)
              (by simp [flintArfSpecs]) rfl
          have hm1 : (Eq (ins[0].At b0.1) ⋆ (arenaMem restIn ⋆ emp)) m := by
            rw [← hb0]; simpa [arenaMem, sep_assoc] using hm
          have harf : (ArfAt emptyPool b0.1 vx ⋆ (arenaMem restIn ⋆ emp)) m :=
            sep_mono (fun _ h => decodeInlineArf_sound hdec b0.1 h) hm1
          exact hHas (b0.1, ()) m _ _ ⟨emptyPool, vx, arenaMem restIn ⋆ emp, emptyPool_wf, harf,
            ⟨#[], by simp [ArenaReadsOuts, arf1PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
              NativeAbi.ofArgs], vx, by simp [hget0, hdec], rfl⟩⟩

/-- Closed `QbeCallSpec` for `arf_set_fmpz(res, encodeInline z)` reading back the `24` B `arf_t`. -/
theorem arfSetFmpz_callSpec (z : Int) (hz : isInlineInt z) :
    QbeCallSpec flintArfUnit "arf_set_fmpz" (arfSetFmpzAbi z) (arfSetFmpzDom z)
      (arfSetFmpzPost z) := by
  refine QbeCallSpec.ofIn
    ⟨⟨arf_set_fmpz, by simp [flintArfUnit, flintArfMod, flintArf_fns], rfl⟩,
     rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ hscr _ _ m hm
  obtain ⟨hscrLen, hscrGet⟩ := hscr
  cases scrBufs with
  | nil =>
    simp [arfSetFmpzAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
      pushScratchSpec] at hscrLen
  | cons s0 restScr =>
    cases restScr with
    | cons _ _ =>
      simp [arfSetFmpzAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
        pushScratchSpec] at hscrLen
    | nil =>
      have hs0 : s0.2 = List.replicate 24 0 := hscrGet 0 (by
        simp [arfSetFmpzAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
          pushScratchSpec])
      have hs0Len : s0.2.length = 24 := by simp [hs0]
      have hHas : flintArfEnv.Has "arf_set_fmpz" arfSetFmpzSpec :=
        flintArfEnv_has (e := ⟨"arf_set_fmpz", [i64, i64], [i64], arfSetFmpzSpec, false⟩)
          (by simp [flintArfSpecs]) rfl
      have hslot : (ArfSlot s0.1 ⋆ arenaMem inBufs) m := by
        have hm1 : (Eq (s0.2.At s0.1) ⋆ arenaMem inBufs) m := by
          have hm0 : (arenaMem inBufs ⋆ (Eq (s0.2.At s0.1) ⋆ emp)) m := by
            simpa [arenaMem] using hm
          framecalc using hm0
        rw [eq_At_24_eq_cells s0.1 hs0Len] at hm1
        exact sep_mono (fun _ h => ⟨_, _, _, h⟩) hm1
      have hvalEq : (encodeInline z).toNat.toUInt64.toBitVec = encodeInline z := by
        apply BitVec.eq_of_toNat_eq
        simp
      refine hHas (s0.1, (encodeInline z).toNat.toUInt64.toBitVec, ()) m _ _ ?_
      rw [hvalEq]
      refine ⟨emptyPool, z, arenaMem inBufs, emptyPool_wf, Or.inl ⟨hz, rfl⟩, hslot, ?_⟩
      intro m' _ hm'
      obtain ⟨m1, m2, hu, hd, harf, hrest⟩ := sep_iff.mp hm'
      obtain ⟨outBs, houtLen, houtAt, houtDec⟩ := arfAt_emptyPool_to_bytes24 harf
      have hmemOut : (Eq (outBs.At s0.1) ⋆ arenaMem inBufs) m' :=
        sep_iff.mpr ⟨m1, m2, hu, hd, houtAt, hrest⟩
      refine ⟨#[outBs], ?_, rfl, outBs, rfl, houtDec⟩
      have hro := arenaReadsOuts_at (ps := s0.1) (bs := s0.2) (outBs := outBs)
        (R := arenaMem inBufs) (by omega) hmemOut
      rw [houtLen] at hro
      simpa [arfSetFmpzAbi, NativeAbi.ofBufArgs, ofBufArgsList,
        NativeAbi.ofArgs, pushScratchSpec] using hro

/-- Closed `QbeCallSpec` for `mag_cmp(x, y)`. -/
theorem magCmp_callSpec :
    QbeCallSpec flintArfUnit "mag_cmp" mag2PtrAbi mag2Dom magCmpPost := by
  refine QbeCallSpec.ofIn ⟨⟨mag_cmp, by simp [flintArfUnit, flintArfMod, flintMag_fns], rfl⟩,
    by decide, fun ins hdom => ?_, ?_⟩
  · unfold mag2Dom at hdom
    have hex := NativeAbi.extra_of_guardDom hdom
    simp only [Bool.and_eq_true] at hex
    exact hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    obtain ⟨hinLen, hinGet⟩ := hin
    obtain ⟨hscrLen, _⟩ := hscr
    have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have h1lt : 1 < ins.size := by
      simp [mag2PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
        NativeAbi.wellFormed] at hwf
      omega
    cases inBufs with
    | nil => simp at hinLen; omega
    | cons b0 rest1 =>
      cases rest1 with
      | nil => simp at hinLen; omega
      | cons b1 rest2 =>
        cases scrBufs with
        | cons _ _ =>
          simp [mag2PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs] at hscrLen
        | nil =>
          have hb0 : b0.2 = ins[0] := hinGet 0 (by omega)
          have hb1 : b1.2 = ins[1] := hinGet 1 h1lt
          have hex := NativeAbi.extra_of_guardDom hdom
          simp only [Bool.and_eq_true] at hex
          have hget0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem (by omega)
          have hget1 : ins[1]? = some ins[1] := Array.getElem?_eq_getElem h1lt
          rw [hget0, hget1] at hex
          cases hdx : decodeMag? ins[0] with
          | none => simp [hdx] at hex
          | some vx =>
            cases hdy : decodeMag? ins[1] with
            | none => simp [hdy] at hex
            | some vy =>
              have hHas : flintArfEnv.Has "mag_cmp" magCmpSpec :=
                flintArfEnv_has_true (e := ⟨"mag_cmp", [i64, i64], [i64], magCmpSpec, true⟩)
                  (by simp [flintMagSpecs]) (fun _ _ _ _ _ h => h)
              have hm0 :
                  (Eq (ins[0].At b0.1) ⋆ (Eq (ins[1].At b1.1) ⋆ arenaMem rest2 ⋆ emp)) m := by
                rw [← hb0, ← hb1]; simpa [arenaMem, sep_assoc] using hm
              have hm1 :
                  (Eq (ins[1].At b1.1) ⋆ (Eq (ins[0].At b0.1) ⋆ arenaMem rest2 ⋆ emp)) m := by
                framecalc using hm0
              obtain ⟨xm, xe, hxm, hxe, hwfX, hvalX⟩ := decodeMag_sound hdx b0.1 hm0
              obtain ⟨ym, ye, hym, hye, hwfY, hvalY⟩ := decodeMag_sound hdy b1.1 hm1
              exact hHas (b0.1, b1.1, ()) m _ _ ⟨xm, xe, ym, ye, hxm, hxe, hym, hye, hwfX, hwfY,
                ⟨#[], by simp [ArenaReadsOuts, mag2PtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
                  NativeAbi.ofArgs], vx, vy, by simp [hget0, hdx], by simp [hget1, hdy],
                  by rw [hvalX, hvalY]⟩⟩

/-- Closed `QbeCallSpec` for `mag_isqrt_ceil(u)` on normalized `u ∈ [2^59, 2^61)`. -/
theorem magIsqrtCeil_callSpec (u : UInt64) (hlo : 2 ^ 59 ≤ u.toNat) (hhi : u.toNat < 2 ^ 61) :
    QbeCallSpec flintArfUnit "mag_isqrt_ceil" (magIsqrtAbi u) (magIsqrtDom u) (magIsqrtPost u) := by
  refine QbeCallSpec.ofIn
    ⟨⟨mag_isqrt_ceil, by simp [flintArfUnit, flintArfMod, flintMag_fns], rfl⟩,
     rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ hscr _ _ m _
  have hHas : flintArfEnv.Has "mag_isqrt_ceil" magIsqrtCeilSpec :=
    flintArfEnv_has_true (e := ⟨"mag_isqrt_ceil", [i64], [i64], magIsqrtCeilSpec, true⟩)
      (by simp [flintMagSpecs]) (fun _ _ _ _ _ h => h)
  exact hHas (u.toBitVec, ()) m _ _ ⟨by simpa using hlo, by simpa using hhi, fun s hs =>
    ⟨#[], by simp [ArenaReadsOuts, magIsqrtAbi, NativeAbi.imms, NativeAbi.ofBufArgs,
      ofBufArgsList, NativeAbi.ofArgs], hs⟩⟩

/-- Arch-free `NativeProc` for `arf_is_zero`. -/
@[expose] def arfIsZeroProc : NativeProc :=
  ⟨flintArfUnit, "arf_is_zero", arf1PtrAbi, arfInline1Dom, arfIsZeroPost, arfIsZero_callSpec⟩

/-- Arch-free `NativeProc` for `arf_is_finite`. -/
@[expose] def arfIsFiniteProc : NativeProc :=
  ⟨flintArfUnit, "arf_is_finite", arf1PtrAbi, arfInline1Dom, arfIsFinitePost, arfIsFinite_callSpec⟩

/-- Arch-free `NativeProc` for `arf_is_nan`. -/
@[expose] def arfIsNanProc : NativeProc :=
  ⟨flintArfUnit, "arf_is_nan", arf1PtrAbi, arfInline1Dom, arfIsNanPost, arfIsNan_callSpec⟩

/-- Arch-free `NativeProc` for `arf_set_fmpz(res, encodeInline z)`. -/
@[expose] def arfSetFmpzProc (z : Int) (hz : isInlineInt z) : NativeProc :=
  ⟨flintArfUnit, "arf_set_fmpz", arfSetFmpzAbi z, arfSetFmpzDom z, arfSetFmpzPost z,
    arfSetFmpz_callSpec z hz⟩

/-- Arch-free `NativeProc` for `mag_cmp`. -/
@[expose] def magCmpProc : NativeProc :=
  ⟨flintArfUnit, "mag_cmp", mag2PtrAbi, mag2Dom, magCmpPost, magCmp_callSpec⟩

/-- Arch-free `NativeProc` for `mag_isqrt_ceil(u)` on `u ∈ [2^59, 2^61)`. -/
@[expose] def magIsqrtCeilProc (u : UInt64) (hlo : 2 ^ 59 ≤ u.toNat) (hhi : u.toNat < 2 ^ 61) :
    NativeProc :=
  ⟨flintArfUnit, "mag_isqrt_ceil", magIsqrtAbi u, magIsqrtDom u, magIsqrtPost u,
    magIsqrtCeil_callSpec u hlo hhi⟩

#assert_std3 flintArfUnit
#assert_std3 arfIsZero_callSpec
#assert_std3 arfIsFinite_callSpec
#assert_std3 arfIsNan_callSpec
#assert_std3 arfSetFmpz_callSpec
#assert_std3 magCmp_callSpec
#assert_std3 magIsqrtCeil_callSpec

end

end LeanQbe.T.Examples.Flint.Proofs
