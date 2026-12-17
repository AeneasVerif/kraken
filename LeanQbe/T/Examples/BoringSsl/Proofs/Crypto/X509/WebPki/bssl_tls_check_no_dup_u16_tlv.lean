/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `bssl_tls_check_no_dup_u16_tlv` (`M7B-CAP-2`)

Proves `bssl_tls_check_no_dup_u16_tlv_wp` against `bsslTlsCheckNoDupU16TlvSpec ro`:
zero-stack, overflow-free O(n²) in-place duplicate `u16`-ID TLV detector retiring all five fixed
`seen[16]`/`seen[32]` caps across TLS 1.3 EE, CR, NST, CH extensions, and CH `key_share`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem hsReadU16Bv_toNat (b0 b1 : UInt8) :
    (hsReadU16Bv b0 b1).toNat = b0.toNat * 256 + b1.toNat := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
  unfold hsReadU16Bv
  have hsh : (BitVec.setWidth 16 b0.toBitVec <<< 8).toNat = b0.toNat * 256 := by
    simp only [BitVec.toNat_shiftLeft, Base.bv_zext_toNat (m := 8) (n := 16) (by decide),
      UInt8.toNat_toBitVec, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : b0.toNat * 2 ^ 8 < 2 ^ 16)]
  have hlo : (BitVec.setWidth 16 b1.toBitVec).toNat = b1.toNat := by
    simp [Base.bv_zext_toNat (m := 8) (n := 16) (by decide)]
  have hlor : (b0.toNat * 256) ||| b1.toNat = b0.toNat * 256 + b1.toNat := by
    rw [show b0.toNat * 256 = b0.toNat <<< 8 by rw [Nat.shiftLeft_eq],
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b1.toNat < 2 ^ 8)]
  rw [BitVec.toNat_or, hsh, hlo, hlor]

private theorem decodeU16BE_pair (b0 b1 : UInt8) :
    (decodeU16BE [b0, b1]).getD 0 = b0.toNat * 256 + b1.toNat := rfl

private theorem bytesReadable_slice2 {ro : RoState} {m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    (hbr : BytesReadable ro m p bs) (off : Nat) (hfit : off + 2 ≤ bs.length)
    (hlen : bs.length < 2 ^ 64) :
    BytesReadable ro m (p + BitVec.ofNat 64 off) [bs[off]'(by omega), bs[off + 1]'(by omega)] := by
  have hsl : (bs.drop off).take 2 = [bs[off]'(by omega), bs[off + 1]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  have hsub := bytesReadable_slice hbr (off := off) (len := 2) hfit (Nat.le_of_lt hlen)
  rwa [hsl] at hsub

private theorem checkNoDupU16TlvAux_fuel :
    ∀ f1 f2 bs seen, bs.length ≤ f1 → bs.length ≤ f2 →
      checkNoDupU16TlvAux f1 bs seen = checkNoDupU16TlvAux f2 bs seen
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, [], _, _, _ => rfl
  | _ + 1, 0, [], _, _, _ => rfl
  | 0, _, _ :: _, _, h1, _ => by simp at h1
  | _, 0, _ :: _, _, _, h2 => by simp at h2
  | f1 + 1, f2 + 1, bs, seen, h1, h2 => by
    unfold checkNoDupU16TlvAux
    by_cases hemp : bs.isEmpty = true
    · simp [hemp]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt4 : bs.length < 4
      · simp [hlt4]
      · simp only [hlt4, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hover : 4 + (decodeU16BE ((bs.drop 2).take 2)).getD 0 > bs.length
        · simp [hover]
        · simp only [hover, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hdup : (seen.contains (UInt16.ofNat ((decodeU16BE (bs.take 2)).getD 0))) = true
          · simp only [hdup, ↓reduceIte]
          · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
            have hdrop1 :
                (bs.drop (4 + (decodeU16BE ((bs.drop 2).take 2)).getD 0)).length ≤ f1 := by
              rw [List.length_drop]; omega
            have hdrop2 :
                (bs.drop (4 + (decodeU16BE ((bs.drop 2).take 2)).getD 0)).length ≤ f2 := by
              rw [List.length_drop]; omega
            exact checkNoDupU16TlvAux_fuel f1 f2 _ _ hdrop1 hdrop2

/-- Valid parsed TLV prefix from offset `start` to `stop`. -/
private def TlvEntriesValid (bs : List UInt8) : Nat → List (UInt16 × Nat) → Nat → Prop
  | start, [], stop => start = stop
  | start, (id, elen) :: rest, stop =>
    start + 4 + elen ≤ stop ∧ stop ≤ bs.length ∧
    UInt16.ofNat ((decodeU16BE ((bs.drop start).take 2)).getD 0) = id ∧
    (decodeU16BE ((bs.drop (start + 2)).take 2)).getD 0 = elen ∧
    TlvEntriesValid bs (start + 4 + elen) rest stop

private theorem tlvEntriesValid_append (bs : List UInt8) :
    ∀ start es stop id elen,
      TlvEntriesValid bs start es stop →
      stop + 4 + elen ≤ bs.length →
      UInt16.ofNat ((decodeU16BE ((bs.drop stop).take 2)).getD 0) = id →
      (decodeU16BE ((bs.drop (stop + 2)).take 2)).getD 0 = elen →
      TlvEntriesValid bs start (es ++ [(id, elen)]) (stop + 4 + elen)
  | start, [], stop, id, elen, hv, hfit, hid, hlen => by
    dsimp only [TlvEntriesValid] at hv; subst hv
    exact ⟨Nat.le_refl _, hfit, hid, hlen, rfl⟩
  | start, (i0, l0) :: rest, stop, id, elen, ⟨h1, _, h2, h3, hrest⟩, hfit, hid, hlen =>
    ⟨by omega, hfit, h2, h3, tlvEntriesValid_append bs _ rest stop id elen hrest hfit hid hlen⟩

private theorem tlvEntriesValid_start_le :
    ∀ bs start es stop, TlvEntriesValid bs start es stop → start ≤ stop
  | _, _, [], _, h => Nat.le_of_eq h
  | bs, start, (_, _) :: rest, stop, ⟨h1, _, _, _, hrest⟩ => by
    have := tlvEntriesValid_start_le bs _ rest stop hrest; omega

private theorem bv64_add_ofNat (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem bv16_zext32_eq_iff (a b : BitVec 16) :
    BitVec.setWidth 32 a = BitVec.setWidth 32 b ↔ a = b := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    rwa [Base.bv_zext_toNat (m := 16) (n := 32) (by decide),
      Base.bv_zext_toNat (m := 16) (n := 32) (by decide)] at h1
  · intro h; rw [h]

/-- Canonical FrameCalc V2.9 WP proof for `bssl_tls_check_no_dup_u16_tlv` (`M7B-CAP-2`). -/
public theorem bssl_tls_check_no_dup_u16_tlv_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRead16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro)) :
    ∀ a m Q X, bsslTlsCheckNoDupU16TlvSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls_check_no_dup_u16_tlv_body a m Q X := by
  rintro ⟨bufPtr, len, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_tls_check_no_dup_u16_tlv_body
  dsimp only [bsslTlsCheckNoDupU16TlvSpec] at hspec
  by_cases hl0 : len = 0#64
  · subst hl0; rw [ite_eq_left rfl] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hl0 ?_
  rw [ite_eq_right hl0] at hspec
  by_cases hp0 : bufPtr = 0#64
  · subst hp0; rw [ite_eq_left rfl] at hspec
    exact wpRoInd_jnz_eq0_zero (by
      dsimp only [wpRoInd, op1, Op.wp, OpCode.wp, vals, Arg.val, lift1, i32]
      simpa [sslAdDecodeError] using hspec)
  refine wpRoInd_jnz_eq0_ne hp0 ?_
  rw [ite_eq_right hp0] at hspec
  obtain ⟨bs, hbsLen, hbsMem, hQ⟩ := hspec
  have hLenFit : bs.length < 2 ^ 64 := hbsLen ▸ len.isLt
  have hReadAt : ∀ (off : Nat) (hfit : off + 2 ≤ bs.length),
      ∃ b0 b1 : UInt8,
        BytesReadable ro m (bufPtr + BitVec.ofNat 64 off) [b0, b1] ∧
        (hsReadU16Bv b0 b1).toNat = (decodeU16BE ((bs.drop off).take 2)).getD 0 ∧
        UInt16.ofBitVec (hsReadU16Bv b0 b1) =
          UInt16.ofNat ((decodeU16BE ((bs.drop off).take 2)).getD 0) := by
    intro off hfit
    refine ⟨bs[off]'(by omega), bs[off + 1]'(by omega),
      bytesReadable_slice2 hbsMem off hfit hLenFit, ?_, ?_⟩
    · have hsl : (bs.drop off).take 2 = [bs[off]'(by omega), bs[off + 1]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
          List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
      rw [hsl, decodeU16BE_pair, hsReadU16Bv_toNat]
    · have hsl : (bs.drop off).take 2 = [bs[off]'(by omega), bs[off + 1]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
          List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
      rw [hsl, decodeU16BE_pair]
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (hsReadU16Bv (bs[off]'(by omega)) (bs[off + 1]'(by omega))).toNat =
        (BitVec.ofNat 16 ((bs[off]'(by omega)).toNat * 256 + (bs[off + 1]'(by omega)).toNat)).toNat
      rw [hsReadU16Bv_toNat, BitVec.toNat_ofNat]
      have h0 := (bs[off]'(by omega)).toNat_lt; have h1 := (bs[off + 1]'(by omega)).toNat_lt
      exact (Nat.mod_eq_of_lt (by omega : bs[off].toNat * 256 + bs[off + 1].toNat < 2 ^ 16)).symm
  refine wpRoInd_loop_pure (α := Nat × List (UInt16 × Nat))
    (proj := fun st => (BitVec.ofNat 64 st.1, ()))
    (μ := fun st => bs.length - st.1)
    (Inv := fun st => st.1 ≤ bs.length ∧ TlvEntriesValid bs 0 st.2 st.1 ∧
      checkNoDupU16TlvAux (bs.length - st.1) (bs.drop st.1) (st.2.map Prod.fst).reverse =
        checkNoDupU16Tlv bs)
    (hentry := fun J hJ => by
      have h0Eq : BitVec.ofNat 64 0 = (0 : BitVec 64) := rfl
      have h0 := hJ (0, []) ⟨Nat.zero_le _, rfl, by simp [checkNoDupU16Tlv]⟩
      rwa [h0Eq] at h0)
    (hbody := fun J ⟨pos, entries⟩ ⟨hposLe, hEnt, hInv⟩ ih => by
      simp only [Blocks.get]
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i16, i32, i64]
      dsimp only at hposLe hEnt hInv
      by_cases hlt : pos < bs.length
      · have hUlt : (BitVec.ofNat 64 pos).ult len = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64),
            hbsLen.symm, decide_eq_true_eq]; exact hlt
        refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
        have hDropLen : (bs.drop pos).length = bs.length - pos := List.length_drop
        have hDropNe : (bs.drop pos).isEmpty = false := by
          cases hd : bs.drop pos with
          | nil => have := congrArg List.length hd; rw [hDropLen] at this; simp at this; omega
          | cons _ _ => rfl
        have hFuelEq : bs.length - pos = (bs.length - pos - 1) + 1 := by omega
        rw [hFuelEq, checkNoDupU16TlvAux, hDropNe] at hInv
        simp only [Bool.false_eq_true, ↓reduceIte, hDropLen] at hInv
        have hSubPos : (len - BitVec.ofNat 64 pos).toNat = bs.length - pos := by
          rw [BitVec.toNat_sub_of_le (by
            rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64)]
            omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), hbsLen]
        by_cases hRem4 : bs.length - pos < 4
        · have hLt4 : (len - BitVec.ofNat 64 pos).ult (4 : BitVec 64) = true := by
            simp only [BitVec.ult, hSubPos, show (4 : BitVec 64).toNat = 4 from rfl,
              decide_eq_true_eq]; exact hRem4
          simp only [hRem4, decide_true, ↓reduceIte] at hInv
          exact ⟨fun _ => by rw [← hInv] at hQ; simpa [sslAdDecodeError] using hQ,
            fun hf => absurd (hLt4.symm.trans hf) (by decide)⟩
        · have hGe4 : (len - BitVec.ofNat 64 pos).ult (4 : BitVec 64) = false := by
            simp only [BitVec.ult, hSubPos, show (4 : BitVec 64).toNat = 4 from rfl,
              decide_eq_false_iff_not]; exact hRem4
          simp only [hRem4, decide_false, Bool.false_eq_true, ↓reduceIte] at hInv
          refine ⟨fun ht => absurd (hGe4.symm.trans ht) (by decide), fun _ => ?_⟩
          obtain ⟨a0, a1, haBr, haNat, haU16⟩ := hReadAt pos (by omega)
          refine ⟨fun r m' => r.1 = hsReadU16Bv a0 a1 ∧ m' = m, X,
            hRead16 (bufPtr + BitVec.ofNat 64 pos, ()) m _ X ⟨a0, a1, haBr, rfl, rfl⟩,
            ?_, fun _ _ _ _ h => h⟩
          rintro ⟨curIdBv, ⟨⟩⟩ m1 ⟨hCurId, hm1⟩; subst m1; subst hCurId
          have hPtr2 : bufPtr + BitVec.ofNat 64 pos + (2 : BitVec 64) =
              bufPtr + BitVec.ofNat 64 (pos + 2) := by
            rw [BitVec.add_assoc, show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
              bv64_add_ofNat pos 2 (by omega)]
          obtain ⟨l0, l1, hlBr, hlNat, _⟩ := hReadAt (pos + 2) (by omega)
          rw [hPtr2]
          refine ⟨fun r m' => r.1 = hsReadU16Bv l0 l1 ∧ m' = m, X,
            hRead16 (bufPtr + BitVec.ofNat 64 (pos + 2), ()) m _ X ⟨l0, l1, hlBr, rfl, rfl⟩,
            ?_, fun _ _ _ _ h => h⟩
          rintro ⟨curLenBv, ⟨⟩⟩ m2 ⟨hCurLen, hm2⟩; subst m2; subst hCurLen
          let curId : UInt16 := UInt16.ofBitVec (hsReadU16Bv a0 a1)
          let curLen : Nat := (decodeU16BE ((bs.drop (pos + 2)).take 2)).getD 0
          have hDrop2 : (bs.drop pos).drop 2 = bs.drop (pos + 2) := List.drop_drop
          rw [hDrop2] at hInv
          have hCurLenZext : (BitVec.setWidth 64 (hsReadU16Bv l0 l1)).toNat = curLen := by
            rw [Base.bv_zext_toNat (m := 16) (n := 64) (by decide), hlNat]
          have hSubPos4 : (len - BitVec.ofNat 64 pos - (4 : BitVec 64)).toNat =
              bs.length - pos - 4 := by
            rw [BitVec.toNat_sub_of_le (by
              rw [BitVec.le_def, hSubPos, show (4 : BitVec 64).toNat = 4 from rfl]; omega),
              hSubPos, show (4 : BitVec 64).toNat = 4 from rfl]
          by_cases hOver : 4 + curLen > bs.length - pos
          · have hLtCur : (len - BitVec.ofNat 64 pos - (4 : BitVec 64)).ult
                (BitVec.setWidth 64 (hsReadU16Bv l0 l1)) = true := by
              simp only [BitVec.ult, hSubPos4, hCurLenZext, decide_eq_true_eq]; omega
            have hOverT : decide (4 + (decodeU16BE ((bs.drop (pos + 2)).take 2)).getD 0 >
                bs.length - pos) = true := decide_eq_true hOver
            simp only [hOverT, ↓reduceIte] at hInv
            exact ⟨fun _ => by rw [← hInv] at hQ; simpa [sslAdDecodeError] using hQ,
              fun hf => absurd (hLtCur.symm.trans hf) (by decide)⟩
          · have hGeCur : (len - BitVec.ofNat 64 pos - (4 : BitVec 64)).ult
                (BitVec.setWidth 64 (hsReadU16Bv l0 l1)) = false := by
              simp only [BitVec.ult, hSubPos4, hCurLenZext, decide_eq_false_iff_not]; omega
            have hOverF : decide (4 + (decodeU16BE ((bs.drop (pos + 2)).take 2)).getD 0 >
                bs.length - pos) = false := decide_eq_false hOver
            simp only [hOverF, Bool.false_eq_true, ↓reduceIte] at hInv
            refine ⟨fun ht => absurd (hGeCur.symm.trans ht) (by decide), fun _ => ?_⟩
            -- Inner O(n) duplicate-scan loop over `entries` (no stack buffer!)
            rintro ⟨JIn, ⟨⟩⟩ hJIn
            have hScan : ∀ (rem : List (UInt16 × Nat)) (scan : Nat),
                TlvEntriesValid bs scan rem pos →
                (∀ e ∈ entries, e ∉ rem → e.1 ≠ curId) →
                (∀ e ∈ rem, e ∈ entries) →
                JIn (BitVec.ofNat 64 scan, ()) m := by
              intro rem
              induction rem with
              | nil =>
                intro scan hValid hNotPrev _
                dsimp only [TlvEntriesValid] at hValid; rw [hValid]
                apply hJIn.1 (BitVec.ofNat 64 pos, ()) m
                dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
                  liftCmp, CmpOp.evalBits, i16, i32, i64]
                have hUltF : (BitVec.ofNat 64 pos).ult (BitVec.ofNat 64 pos) = false := by
                  simp [BitVec.ult]
                refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
                have hNotCont : ((entries.map Prod.fst).reverse.contains curId) = false := by
                  cases hc : (entries.map Prod.fst).reverse.contains curId with
                  | false => rfl
                  | true =>
                    have hmem : curId ∈ entries.map Prod.fst := by
                      simpa using List.contains_iff_mem.mp hc
                    rcases List.mem_map.mp hmem with ⟨e, he, heq⟩
                    exact absurd heq (hNotPrev e he (by simp))
                have hNotCont' : ((entries.map Prod.fst).reverse.contains
                    (UInt16.ofNat ((decodeU16BE ((bs.drop pos).take 2)).getD 0))) = false := by
                  rwa [← haU16]
                simp only [hNotCont', Bool.false_eq_true, ↓reduceIte] at hInv
                have hPosNext : BitVec.ofNat 64 pos + (4 : BitVec 64) +
                    BitVec.setWidth 64 (hsReadU16Bv l0 l1) =
                    BitVec.ofNat 64 (pos + 4 + curLen) := by
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                    show (4 : BitVec 64).toNat = 4 from rfl, hCurLenZext,
                    Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : pos + 4 < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : pos + 4 + curLen < 2 ^ 64)]
                rw [hPosNext]
                have hEnt' : TlvEntriesValid bs 0 (entries ++ [(curId, curLen)])
                    (pos + 4 + curLen) :=
                  tlvEntriesValid_append bs 0 entries pos curId curLen hEnt (by omega)
                    haU16.symm rfl
                have hInv' : checkNoDupU16TlvAux (bs.length - (pos + 4 + curLen))
                    (bs.drop (pos + 4 + curLen))
                    (((entries ++ [(curId, curLen)]).map Prod.fst).reverse) =
                    checkNoDupU16Tlv bs := by
                  simp only [List.map_append, List.map_singleton, List.reverse_append,
                    List.reverse_singleton, List.singleton_append]
                  have hDropEq : (bs.drop pos).drop (4 + curLen) = bs.drop (pos + 4 + curLen) := by
                    rw [List.drop_drop, Nat.add_assoc]
                  rw [hDropEq, ← haU16] at hInv
                  rw [← hInv]
                  exact checkNoDupU16TlvAux_fuel _ _ _ _
                    (by rw [List.length_drop]; exact Nat.le_refl _)
                    (by rw [List.length_drop]; omega)
                exact ih (pos + 4 + curLen, entries ++ [(curId, curLen)]) (by dsimp only; omega)
                  ⟨by omega, hEnt', hInv'⟩
              | cons hd tl ihIn =>
                rcases hd with ⟨prevId, prevLen⟩
                intro scan ⟨hFitS, hStopLe, hIdEq, hLenEq, hRestV⟩ hNotPrev hSub
                have hScanLt : scan < pos := by omega
                apply hJIn.1 (BitVec.ofNat 64 scan, ()) m
                dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
                  liftCmp, CmpOp.evalBits, i16, i32, i64]
                have hUltT : (BitVec.ofNat 64 scan).ult (BitVec.ofNat 64 pos) = true := by
                  simp only [BitVec.ult, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : scan < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), decide_eq_true_eq]; exact hScanLt
                refine ⟨fun _ => ?_, fun hf => absurd (hUltT.symm.trans hf) (by decide)⟩
                obtain ⟨p0, p1, hpBr, hpNat, hpU16⟩ := hReadAt scan (by omega)
                refine ⟨fun r m' => r.1 = hsReadU16Bv p0 p1 ∧ m' = m, X,
                  hRead16 (bufPtr + BitVec.ofNat 64 scan, ()) m _ X ⟨p0, p1, hpBr, rfl, rfl⟩,
                  ?_, fun _ _ _ _ h => h⟩
                rintro ⟨prevIdBv, ⟨⟩⟩ m3 ⟨hPrevId, hm3⟩; subst m3; subst hPrevId
                have hPtrS2 : bufPtr + BitVec.ofNat 64 scan + (2 : BitVec 64) =
                    bufPtr + BitVec.ofNat 64 (scan + 2) := by
                  rw [BitVec.add_assoc, show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
                    bv64_add_ofNat scan 2 (by omega)]
                obtain ⟨q0, q1, hqBr, hqNat, _⟩ := hReadAt (scan + 2) (by omega)
                rw [hPtrS2]
                refine ⟨fun r m' => r.1 = hsReadU16Bv q0 q1 ∧ m' = m, X,
                  hRead16 (bufPtr + BitVec.ofNat 64 (scan + 2), ()) m _ X ⟨q0, q1, hqBr, rfl, rfl⟩,
                  ?_, fun _ _ _ _ h => h⟩
                rintro ⟨prevLenBv, ⟨⟩⟩ m4 ⟨hPrevLen, hm4⟩; subst m4; subst hPrevLen
                have hPrevEq : UInt16.ofBitVec (hsReadU16Bv p0 p1) = prevId := hpU16.trans hIdEq
                by_cases hDup : prevId = curId
                · have hBvEq : hsReadU16Bv p0 p1 = hsReadU16Bv a0 a1 := by
                    have h1 : UInt16.ofBitVec (hsReadU16Bv p0 p1) =
                        UInt16.ofBitVec (hsReadU16Bv a0 a1) := hPrevEq.trans hDup
                    exact congrArg UInt16.toBitVec h1
                  have hDecT : decide (BitVec.setWidth 32 (hsReadU16Bv p0 p1) =
                      BitVec.setWidth 32 (hsReadU16Bv a0 a1)) = true := by
                    rw [hBvEq]; simp
                  have hCont : ((entries.map Prod.fst).reverse.contains
                      (UInt16.ofNat ((decodeU16BE ((bs.drop pos).take 2)).getD 0))) = true := by
                    rw [← haU16, List.contains_iff_mem, List.mem_reverse, List.mem_map]
                    exact ⟨(prevId, prevLen), hSub _ (List.mem_cons_self ..), hDup⟩
                  simp only [hCont, ↓reduceIte] at hInv
                  exact ⟨fun _ => by rw [← hInv] at hQ; simpa [sslAdIllegalParameter] using hQ,
                    fun hf => absurd (hDecT.symm.trans hf) (by decide)⟩
                · have hBvNe : hsReadU16Bv p0 p1 ≠ hsReadU16Bv a0 a1 := fun h => by
                    apply hDup; rw [← hPrevEq, h]
                  have hDecF : decide (BitVec.setWidth 32 (hsReadU16Bv p0 p1) =
                      BitVec.setWidth 32 (hsReadU16Bv a0 a1)) = false := by
                    rw [decide_eq_false_iff_not]; intro h
                    exact hBvNe ((bv16_zext32_eq_iff _ _).mp h)
                  refine ⟨fun ht => absurd (hDecF.symm.trans ht) (by decide), fun _ => ?_⟩
                  have hScanNext : BitVec.ofNat 64 scan + (4 : BitVec 64) +
                      BitVec.setWidth 64 (hsReadU16Bv q0 q1) =
                      BitVec.ofNat 64 (scan + 4 + prevLen) := by
                    apply BitVec.eq_of_toNat_eq
                    have hqz : (BitVec.setWidth 64 (hsReadU16Bv q0 q1)).toNat = prevLen := by
                      rw [Base.bv_zext_toNat (m := 16) (n := 64) (by decide), hqNat, hLenEq]
                    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                      show (4 : BitVec 64).toNat = 4 from rfl, hqz,
                      Nat.mod_eq_of_lt (by omega : scan < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : scan + 4 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : scan + 4 + prevLen < 2 ^ 64)]
                  rw [hScanNext]
                  exact ihIn (scan + 4 + prevLen) hRestV
                    (fun e he hnotTl => by
                      by_cases hEqHd : e = (prevId, prevLen)
                      · subst hEqHd; exact hDup
                      · exact hNotPrev e he (fun hm => by
                          rcases List.mem_cons.mp hm with rfl | htl
                          · exact hEqHd rfl
                          · exact hnotTl htl))
                    (fun e he => hSub e (List.mem_cons_of_mem _ he))
            have h0Eq : (0 : BitVec 64) = BitVec.ofNat 64 0 := rfl
            rw [h0Eq]
            exact hScan entries 0 hEnt (fun e he hnot => absurd he hnot) (fun _ h => h)
      · have hposEq : pos = bs.length := by omega
        subst hposEq
        have hUltF : (BitVec.ofNat 64 bs.length).ult len = false := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenFit,
            decide_eq_false_iff_not]; omega
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        rw [Nat.sub_self, List.drop_length, checkNoDupU16TlvAux] at hInv
        rw [← hInv] at hQ; exact hQ)

#assert_std3 bssl_tls_check_no_dup_u16_tlv_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
