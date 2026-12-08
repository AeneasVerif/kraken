/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.CborSpec
public import LeanQbe.T.Examples.Codecs.CborProgram
public import LeanQbe.T.Examples.Codecs.CborProofs1
public import LeanQbe.T.Examples.Codecs.CborProofs2
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.WP
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc

/-!
# Verified Deterministic CBOR Codec Separation-Logic Proofs (`Codecs.CborProofs`)

Canonical environment `cborEnv`, `ModuleOk cborEnv cborModule`, and end-to-end
encode/decode round-trip WP theorem (`<= std3`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option framecalc.check true

namespace LeanQbe.T.Examples.Codecs

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.FC

@[expose] public section

/-- Canonical specification table for all 28 C0 functions in `cborModule`. -/
def cborTable : List SpecEntry :=
  [ SpecEntry.ofFn cbor_head_len cborHeadLenSpec true
  , SpecEntry.ofFn cbor_head_arg_ok cborHeadArgOkSpec true
  , SpecEntry.ofFn cbor_ext_len cborExtLenSpec true
  , SpecEntry.ofFn cbor_ext_min cborExtMinSpec true
  , SpecEntry.ofFn cbor_encode_head cborEncodeHeadSpec true
  , SpecEntry.ofFn cbor_read_be cborReadBeSpec true
  , SpecEntry.ofFn cbor_copy_range cborCopyRangeSpec true
  , SpecEntry.ofFn cbor_decode_head cborDecodeHeadSpec true
  , SpecEntry.ofFn cbor_utf8_step cborUtf8StepSpec true
  , SpecEntry.ofFn cbor_utf8_range cborUtf8RangeSpec true
  , SpecEntry.ofFn cbor_utf8_ok cborUtf8OkSpec true
  , SpecEntry.ofFn cbor_encode_bytes cborEncodeBytesSpec true
  , SpecEntry.ofFn cbor_is_bytes_mt cborIsBytesMtSpec true
  , SpecEntry.ofFn cbor_bytes_copy cborBytesCopySpec true
  , SpecEntry.ofFn cbor_decode_bytes cborDecodeBytesSpec true
  , SpecEntry.ofFn cbor_f16_ok cborF16OkSpec true
  , SpecEntry.ofFn cbor_f32_ok cborF32OkSpec true
  , SpecEntry.ofFn cbor_f64_ok cborF64OkSpec true
  , SpecEntry.ofFn cbor_float_ok cborFloatOkSpec true
  , SpecEntry.ofFn cbor_u64_min cborU64MinSpec true
  , SpecEntry.ofFn cbor_lex_lt cborLexLtSpec true
  , SpecEntry.ofFn cbor_pop_frames cborPopFramesSpec true
  , SpecEntry.ofFn cbor_det_head_valid cborDetHeadValidSpec true
  , SpecEntry.ofFn cbor_det_head_p1 cborDetHeadP1Spec true
  , SpecEntry.ofFn cbor_det_head_val cborDetHeadValSpec true
  , SpecEntry.ofFn cbor_is_scalar_mt cborIsScalarMtSpec true
  , SpecEntry.ofFn cbor_push_frame cborPushFrameSpec true
  , SpecEntry.ofFn cbor_validate_det cborValidateDetSpec true ]

/-- Canonical verification environment for `cborModule`. -/
def cborEnv : Env := Env.ofTable cborTable

end

public section

theorem cborModule_acyclic : cborModule.checkAcyclic = true := by decide

private theorem cborTable_names :
    cborTable.map SpecEntry.name = cborModule.fns.map Fn.name := by decide

private theorem cborFns_wf : AllFns Fn.Wf cborModule.fns := by
  dsimp only [cborModule, cbor_fns, AllFns]
  repeat (apply And.intro; · t_wf_reify)
  exact trivial

private theorem cbor_sat_row {Γ : Env} (hΓ : Γ.Sat cborTable) (fn : Fn) {S : Spec fn.as fn.rs}
    (hm : SpecEntry.ofFn fn S true ∈ cborTable := by
      dsimp only [cborTable]; repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    (hx : Spec.XFree S := by xfree) : Γ.Has fn.name S :=
  hΓ.has (e := SpecEntry.ofFn fn S true) hm hx

private theorem cborTable_impl (Γ : Env) (hΓ : Γ.Sat cborTable) :
    TableImpl Γ cborModule.fns cborTable :=
  let r := @cbor_sat_row Γ hΓ
  ⟨SpecEntry.Impl.of (cborHeadLen_wp Γ), SpecEntry.Impl.of (cborHeadArgOk_wp Γ),
   SpecEntry.Impl.of (cborExtLen_wp Γ), SpecEntry.Impl.of (cborExtMin_wp Γ),
   SpecEntry.Impl.of (cborEncodeHead_wp Γ (r cbor_head_arg_ok) (r cbor_head_len)),
   SpecEntry.Impl.of (cborReadBe_wp Γ), SpecEntry.Impl.of (cborCopyRange_wp Γ),
   SpecEntry.Impl.of (cborDecodeHead_wp Γ (r cbor_ext_len) (r cbor_ext_min) (r cbor_read_be)),
   SpecEntry.Impl.of (cborUtf8Step_wp Γ),
   SpecEntry.Impl.of (cborUtf8Range_wp Γ (r cbor_utf8_step)),
   SpecEntry.Impl.of (cborUtf8Ok_wp Γ (r cbor_utf8_range)),
   SpecEntry.Impl.of (cborEncodeBytes_wp Γ (r cbor_utf8_range)
     (r cbor_head_len) (r cbor_encode_head) (r cbor_copy_range)),
   SpecEntry.Impl.of (cborIsBytesMt_wp Γ),
   SpecEntry.Impl.of (cborBytesCopy_wp Γ (r cbor_utf8_range) (r cbor_copy_range)),
   SpecEntry.Impl.of (cborDecodeBytes_wp Γ (r cbor_is_bytes_mt) (r cbor_ext_len)
     (r cbor_read_be) (r cbor_ext_min) (r cbor_bytes_copy)),
   SpecEntry.Impl.of (cborF16Ok_wp Γ), SpecEntry.Impl.of (cborF32Ok_wp Γ),
   SpecEntry.Impl.of (cborF64Ok_wp Γ),
   SpecEntry.Impl.of (cborFloatOk_wp Γ (r cbor_f16_ok) (r cbor_f32_ok) (r cbor_f64_ok)),
   SpecEntry.Impl.of (cborU64Min_wp Γ), SpecEntry.Impl.of (cborLexLt_wp Γ (r cbor_u64_min)),
   SpecEntry.Impl.of (cborPopFrames_wp Γ (r cbor_lex_lt)),
   SpecEntry.Impl.of (cborDetHeadValid_wp Γ (r cbor_ext_len)
     (r cbor_read_be) (r cbor_float_ok) (r cbor_ext_min)),
   SpecEntry.Impl.of (cborDetHeadP1_wp Γ (r cbor_ext_len)),
   SpecEntry.Impl.of (cborDetHeadVal_wp Γ (r cbor_ext_len) (r cbor_read_be)),
   SpecEntry.Impl.of (cborIsScalarMt_wp Γ), SpecEntry.Impl.of (cborPushFrame_wp Γ),
   SpecEntry.Impl.of (cborValidateDet_wp Γ (r cbor_det_head_valid) (r cbor_det_head_p1)
     (r cbor_det_head_val) (r cbor_is_scalar_mt) (r cbor_pop_frames)
     (r cbor_utf8_range) (r cbor_push_frame)),
   trivial⟩

/-- Closed `ModuleOk` for all 28 functions in `cborModule` under `cborEnv` (`≤ std3`). -/
theorem cborModule_ok : ModuleOk cborEnv cborModule :=
  ModuleOk.ofCanonical cborModule_acyclic cborFns_wf cborTable_names cborTable_impl

private theorem cborEnv_sat : cborEnv.Sat cborTable :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclic cborModule_acyclic cborTable_names)

theorem cborEnv_has_encodeBytes : Env.Has cborEnv "cbor_encode_bytes" cborEncodeBytesSpec :=
  cbor_sat_row cborEnv_sat cbor_encode_bytes

theorem cborEnv_has_decodeBytes : Env.Has cborEnv "cbor_decode_bytes" cborDecodeBytesSpec :=
  cbor_sat_row cborEnv_sat cbor_decode_bytes

theorem cborEnv_has_validateDet : Env.Has cborEnv "cbor_validate_det" cborValidateDetSpec :=
  cbor_sat_row cborEnv_sat cbor_validate_det

/-- End-to-end sequential `cbor_encode_bytes` -> `cbor_decode_bytes` round-trip & RFC 8949 §4.2.1
canonicality theorem under `cborEnv` (`≤ std3`). -/
theorem cbor_encode_decode_roundtrip_wp
    (srcPtr srcLen dstPtr dstCap isText recPtr recCap : BitVec 64)
    (src dst rec : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : BitVec 64 → BitVec 64 → Mem 64 → Prop) (X : XPost)
    (hsLe : srcLen.toNat ≤ src.length) (hsFit : src.length ≤ 2 ^ 64)
    (htxt : isText ≠ 0#64 → validUtf8 (src.take srcLen.toNat) = true)
    (hdstCap : cborHeadLen srcLen.toNat + srcLen.toNat ≤ dstCap.toNat)
    (hdstLe : dstCap.toNat ≤ dst.length) (hdstFit : dst.length ≤ 2 ^ 64)
    (hrecCap : srcLen.toNat ≤ recCap.toNat) (hrecLe : recCap.toNat ≤ rec.length)
    (hrecFit : rec.length ≤ 2 ^ 64)
    (hm : (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ bytes recPtr rec ⋆ R) m)
    (hQ : ∀ decLen outLen dst' rec' m', dst'.length = dst.length → rec'.length = rec.length →
      outLen.toNat = cborHeadLen srcLen.toNat + srcLen.toNat →
      cborValidDet (dst'.take outLen.toNat) = true → decLen = srcLen →
      rec'.take srcLen.toNat = src.take srcLen.toNat →
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ bytes recPtr rec' ⋆ R) m' → Q decLen outLen m') :
    Func.wp cborEnv cbor_encode_bytes_body (srcPtr, srcLen, dstPtr, dstCap, isText, ()) m
      (fun (outLen, ()) m₁ => Func.wp cborEnv cbor_decode_bytes_body
        (dstPtr, outLen, recPtr, recCap, if isText != 0#64 then 3#64 else 2#64, ()) m₁
        (fun (decLen, ()) m₂ => Q decLen outLen m₂) X) X := by
  have hlt64 : (src.take srcLen.toNat).length < 0x10000000000000000 := by
    rw [List.length_take_of_le hsLe]; exact srcLen.isLt
  have hencSome : ∃ enc, cborEncodeBytes (isText != 0#64) (src.take srcLen.toNat) = some enc ∧
      enc.length = cborHeadLen srcLen.toNat + srcLen.toNat := by
    unfold cborEncodeBytes
    by_cases htb : (isText != 0#64) = true
    · rw [htb, htxt (bne_iff_ne.mp htb)]
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ite_eq_left hlt64]
      exact ⟨_, rfl, by
        simp [List.length_append, cborHeadBytes_length, List.length_take_of_le hsLe]⟩
    · rw [Bool.eq_false_iff.mpr htb]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ite_eq_left hlt64]
      exact ⟨_, rfl, by
        simp [List.length_append, cborHeadBytes_length, List.length_take_of_le hsLe]⟩
  rcases hencSome with ⟨enc, henc, _⟩
  have hvalid := cborValidDet_cborEncodeBytes henc
  have hdec := cborDecodeBytes_cborEncodeBytes henc
  let r := @cbor_sat_row cborEnv cborEnv_sat
  refine cborEncodeBytes_wp cborEnv (r cbor_utf8_range) (r cbor_head_len) (r cbor_encode_head)
    (r cbor_copy_range) (srcPtr, srcLen, dstPtr, dstCap, isText, ()) m _ X
    ⟨src, dst, (bytes recPtr rec ⋆ R), hsLe, hsFit, hdstLe, hdstFit, by framecalc using hm,
      fun outLen dst' m₁ hdst' hpost₁ hm₁ => ?_⟩
  rw [henc] at hpost₁; dsimp only at hpost₁
  rw [ite_eq_left (by omega : enc.length ≤ dstCap.toNat)] at hpost₁
  have houtNat : outLen.toNat = enc.length := by
    rw [hpost₁.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : enc.length < 2 ^ 64)]
  have hmtEq : (if isText != 0#64 then 3#64 else 2#64).toNat = if isText != 0#64 then 3 else 2 := by
    cases h : isText != 0#64 <;> decide
  refine cborDecodeBytes_wp cborEnv (r cbor_is_bytes_mt) (r cbor_ext_len) (r cbor_read_be)
    (r cbor_ext_min) (r cbor_bytes_copy)
    (dstPtr, outLen, recPtr, recCap, if isText != 0#64 then 3#64 else 2#64, ()) m₁ _ X
    ⟨dst', rec, (bytes srcPtr src ⋆ R), (by omega), by omega, hrecLe, hrecFit,
      by framecalc using hm₁, fun decLen rec' m₂ hrec' hpost₂ hm₂ => ?_⟩
  rw [houtNat, hpost₁.2, hmtEq, hdec] at hpost₂; dsimp only at hpost₂
  have hsliceLen : (src.take srcLen.toNat).length = srcLen.toNat := List.length_take_of_le hsLe
  rw [ite_eq_left (by rw [hsliceLen]; exact hrecCap), hsliceLen] at hpost₂
  have hdecSrc : decLen = srcLen := by
    rw [hpost₂.1]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt srcLen.isLt])
  exact hQ decLen outLen dst' rec' m₂ hdst' hrec' (by omega)
    (by rw [houtNat, hpost₁.2]; exact hvalid) hdecSrc hpost₂.2 (by framecalc using hm₂)

end

end LeanQbe.T.Examples.Codecs
