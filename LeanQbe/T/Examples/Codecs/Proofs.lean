/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.ProofsCrc
public import LeanQbe.T.Examples.Codecs.ProofsLz4
public import LeanQbe.T.Examples.Codecs.ProofsLz4Comp
public import LeanQbe.T.Examples.Codecs.ProofsUtf8
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc

/-!
# Systems Codecs Module Verification Hub & End-to-End LZ4 Round-Trip (`Codecs.Proofs`)

Assembles the four per-kernel separation-logic proof suites (`ProofsCrc`, `ProofsLz4`,
`ProofsLz4Comp`, `ProofsUtf8`) into:
* `codecsTable` / `codecsEnv`: canonical per-function specification table (`noExit := true`)
* `<fn>_wf`: kernel-checked `Func.Wf` certificates for all 10 functions in `codecsModule`
* `codecsModule_ok`: closed `ModuleOk codecsEnv codecsModule` (`≤ std3`, `0` sorry)
* `lz4Roundtrip_wp` & `lz4_compress_decompress_roundtrip_wp`: end-to-end sequential
  `lz4_compress_block` -> `lz4_decompress_block` round-trip soundness (`rec' = src`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Codecs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC

@[expose] public section

/-- Canonical specification table for all 10 C0 functions in `codecsModule`. -/
def codecsTable : List SpecEntry :=
  [ SpecEntry.ofFn crc32c_bit_byte crc32cBitByteSpec true
  , SpecEntry.ofFn crc32c_init_slice8 crc32cInitSlice8Spec true
  , SpecEntry.ofFn crc32c_update_slice8 crc32cUpdateSlice8Spec true
  , SpecEntry.ofFn crc32c_bytes crc32cBytesSpec true
  , SpecEntry.ofFn lz4_write_ext lz4WriteExtSpec true
  , SpecEntry.ofFn lz4_emit_final lz4EmitFinalSpec true
  , SpecEntry.ofFn lz4_compress_block lz4CompressBlockSpec true
  , SpecEntry.ofFn lz4_copy_match lz4CopyMatchSpec true
  , SpecEntry.ofFn lz4_decompress_block lz4DecompressBlockSpec true
  , SpecEntry.ofFn utf8_validate_bytes utf8ValidateBytesSpec true
  ]

/-- Canonical verification environment for `codecsModule`. -/
def codecsEnv : Env :=
  Env.ofTable codecsTable

/-- Sequential PHOAS wrapper composing `lz4_compress_block` and `lz4_decompress_block`. -/
def lz4RoundtripProg : Func [i64, i64, i64, i64, i64, i64, i64, i64] [i64, i64] :=
  fun _ _ (srcPtr, srcLen, dstPtr, dstCap, workPtr, workLen, recPtr, recCap, ()) =>
    .call "lz4_compress_block" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (.var srcPtr, .var srcLen, .var dstPtr, .var dstCap, .var workPtr, .var workLen, ())
      fun (outLen, ()) =>
        .call "lz4_decompress_block" (as := [i64, i64, i64, i64]) (bs := [i64])
          (.var dstPtr, .var outLen, .var recPtr, .var recCap, ())
          fun (decLen, ()) =>
            .ret (.var decLen, .var outLen, ())

/-- Pre/post contract for end-to-end LZ4 compress-then-decompress round-trip. -/
def lz4RoundtripSpec : Spec [i64, i64, i64, i64, i64, i64, i64, i64] [i64, i64]
  | (srcPtr, srcLen, dstPtr, dstCap, workPtr, workLen, recPtr, recCap, ()), m, Q, _ =>
    ∃ (src dst wb rec : List UInt8) (R : Mem 64 → Prop),
      srcLen.toNat ≤ 0x7E000000 ∧
      srcLen.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧
      lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat ∧
      dstCap.toNat ≤ dst.length ∧ dst.length ≤ 2 ^ 64 ∧
      workLen.toNat ≤ wb.length ∧ wb.length ≤ 2 ^ 64 ∧
      srcLen.toNat ≤ recCap.toNat ∧
      recCap ≠ 0xFFFFFFFFFFFFFFFF#64 ∧
      recCap.toNat ≤ rec.length ∧ rec.length ≤ 2 ^ 64 ∧
      (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ bytes workPtr wb ⋆ bytes recPtr rec ⋆ R) m ∧
      (∀ (decLen outLen : BitVec 64) (dst' wb' rec' : List UInt8) (m' : Mem 64),
        dst'.length = dst.length →
        wb'.length = wb.length →
        rec'.length = rec.length →
        outLen.toNat ≤ lz4MaxCompressedSize srcLen.toNat →
        decLen = srcLen →
        rec'.take srcLen.toNat = src.take srcLen.toNat →
        (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ bytes workPtr wb' ⋆
          bytes recPtr rec' ⋆ R) m' →
        Q (decLen, outLen, ()) m')

end

public section

private theorem crc32cBitByte_wf : Func.Wf crc32c_bit_byte_body := by t_wf_reify
private theorem crc32cInitSlice8_wf : Func.Wf crc32c_init_slice8_body := by t_wf_reify
private theorem crc32cUpdateSlice8_wf : Func.Wf crc32c_update_slice8_body := by t_wf_reify
private theorem crc32cBytes_wf : Func.Wf crc32c_bytes_body := by t_wf_reify
private theorem lz4WriteExt_wf : Func.Wf lz4_write_ext_body := by t_wf_reify
private theorem lz4EmitFinal_wf : Func.Wf lz4_emit_final_body := by t_wf_reify
private theorem lz4CompressBlock_wf : Func.Wf lz4_compress_block_body := by t_wf_reify
private theorem lz4CopyMatch_wf : Func.Wf lz4_copy_match_body := by t_wf_reify
private theorem lz4DecompressBlock_wf : Func.Wf lz4_decompress_block_body := by t_wf_reify
private theorem utf8ValidateBytes_wf : Func.Wf utf8_validate_bytes_body := by t_wf_reify
private theorem lz4RoundtripProg_wf : Func.Wf lz4RoundtripProg := by t_wf_reify

theorem codecsModule_acyclic : codecsModule.checkAcyclic = true := by decide

private theorem codecsTable_names :
    codecsTable.map SpecEntry.name = codecsModule.fns.map Fn.name := by
  decide

private theorem codecsFns_wf : AllFns Fn.Wf codecsModule.fns :=
  ⟨crc32cBitByte_wf, crc32cInitSlice8_wf, crc32cUpdateSlice8_wf, crc32cBytes_wf,
   lz4WriteExt_wf, lz4EmitFinal_wf, lz4CompressBlock_wf, lz4CopyMatch_wf,
   lz4DecompressBlock_wf, utf8ValidateBytes_wf, trivial⟩

private theorem sat_row {Γ : Env} (hΓ : Γ.Sat codecsTable) (fn : Fn) (S : Spec fn.as fn.rs)
    (hm : SpecEntry.ofFn fn S true ∈ codecsTable) (hx : Spec.XFree S) :
    Γ.Has fn.name S :=
  hΓ.has (e := SpecEntry.ofFn fn S true) hm hx

private theorem codecsTable_impl (Γ : Env) (hΓ : Γ.Sat codecsTable) :
    TableImpl Γ codecsModule.fns codecsTable :=
  ⟨SpecEntry.Impl.of (crc32cBitByte_wp Γ),
   SpecEntry.Impl.of (crc32cInitSlice8_wp Γ
     (sat_row hΓ crc32c_bit_byte crc32cBitByteSpec (by simp [codecsTable]) (by xfree))),
   SpecEntry.Impl.of (crc32cUpdateSlice8_wp Γ
     (sat_row hΓ crc32c_bit_byte crc32cBitByteSpec (by simp [codecsTable]) (by xfree))),
   SpecEntry.Impl.of (crc32cBytes_wp Γ
     (sat_row hΓ crc32c_bit_byte crc32cBitByteSpec (by simp [codecsTable]) (by xfree))
     (sat_row hΓ crc32c_init_slice8 crc32cInitSlice8Spec (by simp [codecsTable]) (by xfree))
     (sat_row hΓ crc32c_update_slice8 crc32cUpdateSlice8Spec (by simp [codecsTable]) (by xfree))),
   SpecEntry.Impl.of (lz4WriteExt_wp Γ),
   SpecEntry.Impl.of (lz4EmitFinal_wp Γ
     (sat_row hΓ lz4_write_ext lz4WriteExtSpec (by simp [codecsTable]) (by xfree))),
   SpecEntry.Impl.of (lz4CompressBlock_wp Γ
     (sat_row hΓ lz4_write_ext lz4WriteExtSpec (by simp [codecsTable]) (by xfree))
     (sat_row hΓ lz4_emit_final lz4EmitFinalSpec (by simp [codecsTable]) (by xfree))),
   SpecEntry.Impl.of (lz4CopyMatch_wp Γ),
   SpecEntry.Impl.of (lz4DecompressBlock_wp Γ
     (sat_row hΓ lz4_copy_match lz4CopyMatchSpec (by simp [codecsTable]) (by xfree))),
   SpecEntry.Impl.of (utf8ValidateBytes_wp Γ),
   trivial⟩

/-- Closed `ModuleOk` for all 10 functions in `codecsModule` under `codecsEnv` (`≤ std3`). -/
theorem codecsModule_ok : ModuleOk codecsEnv codecsModule :=
  ModuleOk.ofCanonical codecsModule_acyclic codecsFns_wf codecsTable_names codecsTable_impl

private theorem codecsEnv_sat : codecsEnv.Sat codecsTable :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclic codecsModule_acyclic codecsTable_names)

theorem codecsEnv_has_lz4Compress :
    Env.Has codecsEnv "lz4_compress_block" lz4CompressBlockSpec :=
  sat_row codecsEnv_sat lz4_compress_block lz4CompressBlockSpec (by simp [codecsTable]) (by xfree)

theorem codecsEnv_has_lz4Decompress :
    Env.Has codecsEnv "lz4_decompress_block" lz4DecompressBlockSpec :=
  sat_row codecsEnv_sat lz4_decompress_block lz4DecompressBlockSpec (by simp [codecsTable])
    (by xfree)

theorem codecsEnv_has_crc32cBytes :
    Env.Has codecsEnv "crc32c_bytes" crc32cBytesSpec :=
  sat_row codecsEnv_sat crc32c_bytes crc32cBytesSpec (by simp [codecsTable]) (by xfree)

theorem codecsEnv_has_utf8Validate :
    Env.Has codecsEnv "utf8_validate_bytes" utf8ValidateBytesSpec :=
  sat_row codecsEnv_sat utf8_validate_bytes utf8ValidateBytesSpec (by simp [codecsTable]) (by xfree)

private theorem lz4_roundtrip_seq
    {C : Tup Val [i64, i64, i64, i64, i64, i64] → Mem 64 → Post [i64] → XPost → Prop}
    {D : Tup Val [i64, i64, i64, i64] → Mem 64 → Post [i64] → XPost → Prop}
    (hC : ∀ xs m Q X, lz4CompressBlockSpec xs m Q X → C xs m Q X)
    (hD : ∀ xs m Q X, lz4DecompressBlockSpec xs m Q X → D xs m Q X)
    (srcPtr srcLen dstPtr dstCap workPtr workLen recPtr recCap : BitVec 64)
    (src dst wb rec : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64, i64]) (X : XPost)
    (hsrcMax : srcLen.toNat ≤ 0x7E000000)
    (hsrcLe : srcLen.toNat ≤ src.length) (hsrcFit : src.length ≤ 2 ^ 64)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hdstLe : dstCap.toNat ≤ dst.length) (hdstFit : dst.length ≤ 2 ^ 64)
    (hworkLe : workLen.toNat ≤ wb.length) (hworkFit : wb.length ≤ 2 ^ 64)
    (hrecCap : srcLen.toNat ≤ recCap.toNat) (hrecCapNe : recCap ≠ 0xFFFFFFFFFFFFFFFF#64)
    (hrecLe : recCap.toNat ≤ rec.length) (hrecFit : rec.length ≤ 2 ^ 64)
    (hm : (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ bytes workPtr wb ⋆ bytes recPtr rec ⋆ R) m)
    (hQ : ∀ decLen outLen dst' wb' rec' m',
      dst'.length = dst.length → wb'.length = wb.length → rec'.length = rec.length →
      outLen.toNat ≤ lz4MaxCompressedSize srcLen.toNat →
      decLen = srcLen → rec'.take srcLen.toNat = src.take srcLen.toNat →
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ bytes workPtr wb' ⋆ bytes recPtr rec' ⋆ R) m' →
      Q (decLen, outLen, ()) m') :
    C (srcPtr, srcLen, dstPtr, dstCap, workPtr, workLen, ()) m
      (fun (outLen, ()) m₁ =>
        D (dstPtr, outLen, recPtr, recCap, ()) m₁
          (fun (decLen, ()) m₂ => Q (decLen, outLen, ()) m₂) X)
      X := by
  refine hC _ m _ X
    ⟨src, dst, wb, (bytes recPtr rec ⋆ R), hsrcMax, hsrcLe, hsrcFit, hdstCap, hdstLe, hdstFit,
      hworkLe, hworkFit, by framecalc using hm,
      fun outLen dst' wb' m₁ hdst' hwb' houtLe henc hm₁ => ?_⟩
  have hdec : lz4Decode (dst'.take outLen.toNat) = some (src.take srcLen.toNat) :=
    lz4Decode_of_encodes henc
  have houtFit : outLen.toNat ≤ dst'.length := by omega
  have hhm1 :
      (bytes dstPtr dst' ⋆ bytes recPtr rec ⋆ (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ R)) m₁ := by
    framecalc using hm₁
  refine hD _ m₁ _ X
    ⟨dst', rec, (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ R), houtFit, by omega, hrecLe, hrecFit,
      hhm1, fun decLen rec' m₂ hrec' hpost hm₂ => ?_⟩
  rw [hdec] at hpost
  dsimp only at hpost
  have hsliceLen : (src.take srcLen.toNat).length = srcLen.toNat := List.length_take_of_le hsrcLe
  rw [ite_eq_left ⟨by rw [hsliceLen]; exact hrecCap, hrecCapNe⟩] at hpost
  rw [hsliceLen] at hpost
  rcases hpost with ⟨hdecEq, htake⟩
  have hdecSrc : decLen = srcLen := by
    rw [hdecEq]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt srcLen.isLt])
  exact hQ decLen outLen dst' wb' rec' m₂ hdst' hwb' hrec' houtLe hdecSrc htake
    (by framecalc using hm₂)

/-- End-to-end sequential `lz4RoundtripProg` WP soundness under `codecsEnv` (`≤ std3`). -/
theorem lz4Roundtrip_wp :
    ∀ xs m Q X, lz4RoundtripSpec xs m Q X →
      Func.wp codecsEnv lz4RoundtripProg xs m Q X := by
  rintro ⟨srcPtr, srcLen, dstPtr, dstCap, workPtr, workLen, recPtr, recCap, ⟨⟩⟩ mem Q X
    ⟨src, dst, wb, rec, R, hsrcMax, hsrcLe, hsrcFit, hdstCap, hdstLe, hdstFit,
      hworkLe, hworkFit, hrecCap, hrecCapNe, hrecLe, hrecFit, hm, hQ⟩
  unfold Func.wp lz4RoundtripProg
  simp only [wp, vals]
  refine ⟨fun (outLen, ()) m₁ =>
      codecsEnv "lz4_decompress_block" [i64, i64, i64, i64] [i64]
        (dstPtr, outLen, recPtr, recCap, ()) m₁
        (fun (decLen, ()) m₂ => Q (decLen, outLen, ()) m₂) X,
    X, ?_, fun _ _ h₁ => ⟨_, X, h₁, fun _ _ h => h, fun _ _ _ _ hx => hx⟩,
    fun _ _ _ _ hx => hx⟩
  exact lz4_roundtrip_seq codecsEnv_has_lz4Compress codecsEnv_has_lz4Decompress
    srcPtr srcLen dstPtr dstCap workPtr workLen recPtr recCap src dst wb rec R mem Q X
    hsrcMax hsrcLe hsrcFit hdstCap hdstLe hdstFit hworkLe hworkFit hrecCap hrecCapNe hrecLe
    hrecFit hm hQ

/-- Direct end-to-end sequential round-trip linking actual C0 `lz4_compress_block_body` and
    `lz4_decompress_block_body` under `codecsEnv` (`≤ std3`). -/
theorem lz4_compress_decompress_roundtrip_wp
    (srcPtr srcLen dstPtr dstCap workPtr workLen recPtr recCap : BitVec 64)
    (src dst wb rec : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : BitVec 64 → BitVec 64 → Mem 64 → Prop) (X : XPost)
    (hsrcMax : srcLen.toNat ≤ 0x7E000000)
    (hsrcLe : srcLen.toNat ≤ src.length) (hsrcFit : src.length ≤ 2 ^ 64)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hdstLe : dstCap.toNat ≤ dst.length) (hdstFit : dst.length ≤ 2 ^ 64)
    (hworkLe : workLen.toNat ≤ wb.length) (hworkFit : wb.length ≤ 2 ^ 64)
    (hrecCap : srcLen.toNat ≤ recCap.toNat) (hrecCapNe : recCap ≠ 0xFFFFFFFFFFFFFFFF#64)
    (hrecLe : recCap.toNat ≤ rec.length) (hrecFit : rec.length ≤ 2 ^ 64)
    (hm : (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ bytes workPtr wb ⋆ bytes recPtr rec ⋆ R) m)
    (hQ : ∀ decLen outLen dst' wb' rec' m',
      dst'.length = dst.length → wb'.length = wb.length → rec'.length = rec.length →
      outLen.toNat ≤ lz4MaxCompressedSize srcLen.toNat →
      decLen = srcLen → rec'.take srcLen.toNat = src.take srcLen.toNat →
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ bytes workPtr wb' ⋆ bytes recPtr rec' ⋆ R) m' →
      Q decLen outLen m') :
    Func.wp codecsEnv lz4_compress_block_body
      (srcPtr, srcLen, dstPtr, dstCap, workPtr, workLen, ()) m
      (fun (outLen, ()) m₁ =>
        Func.wp codecsEnv lz4_decompress_block_body
          (dstPtr, outLen, recPtr, recCap, ()) m₁
          (fun (decLen, ()) m₂ => Q decLen outLen m₂) X)
      X :=
  lz4_roundtrip_seq
    (lz4CompressBlock_wp codecsEnv
      (sat_row codecsEnv_sat lz4_write_ext lz4WriteExtSpec (by simp [codecsTable]) (by xfree))
      (sat_row codecsEnv_sat lz4_emit_final lz4EmitFinalSpec (by simp [codecsTable]) (by xfree)))
    (lz4DecompressBlock_wp codecsEnv
      (sat_row codecsEnv_sat lz4_copy_match lz4CopyMatchSpec (by simp [codecsTable]) (by xfree)))
    srcPtr srcLen dstPtr dstCap workPtr workLen recPtr recCap src dst wb rec R m
    (fun (decLen, outLen, ()) m₂ => Q decLen outLen m₂) X
    hsrcMax hsrcLe hsrcFit hdstCap hdstLe hdstFit hworkLe hworkFit hrecCap hrecCapNe hrecLe
    hrecFit hm hQ

end

end LeanQbe.T.Examples.Codecs
