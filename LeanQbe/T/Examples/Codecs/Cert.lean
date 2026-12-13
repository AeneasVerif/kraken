/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Proofs
public import LeanQbe.T.Examples.Codecs.CertKit
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.Module

/-!
# Arch-Free Verified `Codecs` Certificates, Dual-Arch `Realization`, & `Pack64` FastInterp
  (`Codecs.Cert`)

OS-neutral, ISA-independent (`0` `X64`/`Arm64` imports, `≤ std3`, `0` sorry) verification bundle
wiring all four systems codecs (`crc32c_bytes`, `lz4_compress_block`, `lz4_decompress_block`,
`utf8_validate_bytes`) into:

1. `codecsUnit` (`QbeUnit`) + `codecsInterpReal` (`@[interp_realization codecsUnit]`).
2. `NativeAbi` / `NativeDom` / `NativePost` / `QbeCallSpec` / `NativeProc` for all 4 entrypoints.
3. Arch-parametric `Realization sem codecsUnit` lifting (`CodeImage.Spec`, totality,
   cross-architecture determinism, and end-to-end dual-arch LZ4 round-trip soundness).
4. Single-compile fused `Pack64` `VerifiedMod` + 4 verified `Pack64` FastInterp entrypoints
   (`crc32cFiRun`, `utf8FiRun`, `lz4CompressFiRun`, `lz4DecompressFiRun`) with fuel-free
   soundness & end-to-end `ByteArray` LZ4 round-trip theorem (`≤ std3`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true

namespace LeanQbe.T.Examples.Codecs

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open CertKit (buf1Dom_spec list_replicate_add ba_append_rep_size loadBytes_prefix
  arena_in1_unpack arena_scr0_empty sep_at0_append2 sep_at0_append3 extract_of_loadBytes
  bv64_ofNat_lt bv64_ne_allOnes arena_in1_scr1_bounds arenaReadsOut_scr1 arenaReadsOut_scr2_0
  append_rep_inj append_rep2_inj loadBytes_exact_of_sep loadBytes_prefix_of_sep
  callSpec_in1_scr1_rc cross_arch_eq_rc runVerifiedPackedOpt_eq)

@[expose] public section

/-! ## 1. Verified Unit & Interpreter Realization -/

/-- Verified QBE module bundle covering all 10 `codecsModule` C0 functions (`≤ std3`). -/
def codecsUnit : QbeUnit :=
  ⟨codecsModule, codecsEnv, codecsModule_ok⟩

/-- Kernel-sound interpreter realization for `codecsUnit`. -/
@[interp_realization codecsUnit]
def codecsInterpReal : InterpRealization codecsUnit :=
  InterpRealization.ofUnit codecsUnit rfl

/-! ## 2. Native ABIs, Domains, & Postconditions (`crc32c`, `lz4`, `utf8`) -/

/-- Scratch size (`8192` B = `2048 × u32`) for Slicing-by-8 CRC32C table workspace. -/
def codecsWorkCrcBytes : Nat := 8192

/-- Scratch size (`16384` B = `4096 × u32`) for LZ4 block hash table workspace. -/
def codecsWorkLz4Bytes : Nat := 16384

/-- Default native LZ4 output/recovery scratch capacity (`70000` B, sufficient for 64 KiB). -/
def defaultLz4Cap : Nat := 70000

/-- Native ABI for `crc32c_bytes(buf, len, work, work_len)`: 1 RO input + 8 KiB scratch. -/
def crc32cAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[codecsWorkCrcBytes] #[]

/-- Native ABI for `utf8_validate_bytes(buf, len)`: 1 RO input, 0 scratch. -/
def utf8Abi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0]

/-- Native ABI for `lz4_compress_block(src, src_len, dst, dst_cap, work, work_len)`. -/
def lz4CompressAbi (dstCap : Nat := defaultLz4Cap) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
    #[dstCap, codecsWorkLz4Bytes] #[(0, dstCap)]

/-- Native ABI for `lz4_decompress_block(src, src_len, dst, dst_cap)`. -/
def lz4DecompressAbi (dstCap : Nat := defaultLz4Cap) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0]
    #[dstCap] #[(0, dstCap)]

/-- Single-input arena domain helper checking `abi` layout and `extra bs`. -/
abbrev buf1Dom (abi : NativeAbi) (extra : List UInt8 → Bool := fun _ => true) : NativeDom :=
  CertKit.buf1Dom abi extra

/-- Admissible input domain for `crc32c_bytes`. -/
def crc32cDom : NativeDom :=
  buf1Dom crc32cAbi

/-- Admissible input domain for `utf8_validate_bytes`. -/
def utf8Dom : NativeDom :=
  buf1Dom utf8Abi

/-- Admissible input domain for `lz4_compress_block` (`dstCap` accommodates worst-case). -/
def lz4CompressDom (dstCap : Nat := defaultLz4Cap) : NativeDom :=
  buf1Dom (lz4CompressAbi dstCap) fun src =>
    decide (src.length ≤ 0x7E000000 ∧ lz4MaxCompressedSize src.length ≤ dstCap)

/-- Admissible input domain for `lz4_decompress_block`. -/
def lz4DecompressDom (dstCap : Nat := defaultLz4Cap) : NativeDom :=
  buf1Dom (lz4DecompressAbi dstCap)

/-- Native postcondition for `crc32c_bytes`: exact RFC 3720 bitwise Castagnoli CRC32C. -/
def Crc32cNativePost : NativePost :=
  fun ins obs =>
    ∃ bs : List UInt8, ins = #[bs] ∧ obs.rc = (crc32cSpec bs).setWidth 64 ∧ obs.outs = #[]

/-- Native postcondition for `utf8_validate_bytes`: exact RFC 3629 UTF-8 validity boolean. -/
def Utf8NativePost : NativePost :=
  fun ins obs =>
    ∃ bs : List UInt8, ins = #[bs] ∧
      obs.rc = (if validUtf8 bs then 1#64 else 0#64) ∧ obs.outs = #[]

/-- Native postcondition for `lz4_compress_block`: valid LZ4 stream encoding `src`. -/
def Lz4CompressNativePost (dstCap : Nat := defaultLz4Cap) : NativePost :=
  fun ins obs =>
    ∃ (src dst' : List UInt8),
      ins = #[src] ∧
      obs.outs = #[dst'] ∧
      dst'.length = dstCap ∧
      obs.rc.toNat ≤ lz4MaxCompressedSize src.length ∧
      Lz4Encodes [] src (dst'.take obs.rc.toNat)

/-- Native postcondition for `lz4_decompress_block`: exact `lz4Decode` match or `-1` reject. -/
def Lz4DecompressNativePost (dstCap : Nat := defaultLz4Cap) : NativePost :=
  fun ins obs =>
    ∃ (src dst' : List UInt8),
      ins = #[src] ∧
      obs.outs = #[dst'] ∧
      dst'.length = dstCap ∧
      match lz4Decode src with
      | some out =>
        if out.length ≤ dstCap then
          obs.rc = BitVec.ofNat 64 out.length ∧ dst'.take out.length = out
        else
          obs.rc = 0xFFFFFFFFFFFFFFFF#64
      | none => obs.rc = 0xFFFFFFFFFFFFFFFF#64

end

/-! ## 3. Arena & Separation Helpers and `QbeCallSpec` / `NativeProc` -/

public section

private theorem wp_ofModule_of_env {fn : Fn} (hfn : fn ∈ codecsModule.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : codecsEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp (Env.ofModule codecsModule codecsEnv) fn.body xs m Q X :=
  CertKit.wp_ofMod_of_env codecsModule_ok hfn h

theorem buf1Dom_of {abi : NativeAbi} {extra : List UInt8 → Bool} {bs : List UInt8}
    (hwf : abi.wellFormed 1 = true)
    (hfit : bs.length + abi.scratch.toList.sum ≤ maxNativeArenaBytes)
    (hex : extra bs = true) :
    buf1Dom abi extra #[bs] = true :=
  CertKit.buf1Dom_of hwf hfit hex

private theorem lz4CompressAbi_wf (dstCap : Nat) :
    (lz4CompressAbi dstCap).wellFormed 1 = true := by
  simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, lz4CompressAbi, NativeAbi.ofArgs]

private theorem lz4DecompressAbi_wf (dstCap : Nat) :
    (lz4DecompressAbi dstCap).wellFormed 1 = true := by
  simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, lz4DecompressAbi, NativeAbi.ofArgs]

/-- `QbeCallSpec` for `crc32c_bytes(buf, len, work, work_len)` over `codecsUnit` (`≤ std3`). -/
theorem crc32c_callSpec :
    QbeCallSpec codecsUnit "crc32c_bytes" crc32cAbi crc32cDom Crc32cNativePost :=
  callSpec_in1_scr1_rc (U := codecsUnit) (f := crc32c_bytes)
    (by dsimp [codecsUnit, codecsModule, codecs_fns]; simp) rfl codecsWorkCrcBytes
    (fun bs => (crc32cSpec bs).setWidth 64)
    fun _ _ bs wb m _ _ h1 _ h2 hwb _ hm hQ =>
      codecsEnv_has_crc32cBytes _ m _ _
        ⟨bs, wb, emp, (by rw [h1]; exact Nat.le_refl _), (by omega),
          (by rw [h2, hwb]; exact Nat.le_refl _), (by omega), hm,
          fun _ m' _ _ => by rw [h1, List.take_length]; exact hQ m'⟩

/-- `QbeCallSpec` for `utf8_validate_bytes(buf, len)` over `codecsUnit` (`≤ std3`). -/
theorem utf8_callSpec :
    QbeCallSpec codecsUnit "utf8_validate_bytes" utf8Abi utf8Dom Utf8NativePost := by
  refine QbeCallSpec.ofIn (U := codecsUnit)
    ⟨⟨utf8_validate_bytes, by dsimp [codecsUnit, codecsModule, codecs_fns]; simp, rfl⟩,
      rfl, (fun ins hdom => (buf1Dom_spec hdom).1), ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi _ m hm
  obtain ⟨_, bs, hins, _⟩ := buf1Dom_spec hdom
  obtain ⟨p0, rfl, hp0, haIn⟩ := arena_in1_unpack hins hin hnwi
  obtain ⟨rfl, haScr⟩ := arena_scr0_empty hscr
  rw [haIn, haScr] at hm
  dsimp only [codecsUnit, utf8Abi, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg]
  rw [show [(p0, bs)].getD 0 (0#64, []) = (p0, bs) from rfl]
  dsimp only
  have hlenBs := bv64_ofNat_lt (show bs.length < 2 ^ 64 by omega)
  refine codecsEnv_has_utf8Validate _ m _ _
    ⟨bs, emp, (by rw [hlenBs]; exact Nat.le_refl _), by omega, by fperm hm, ?_⟩
  rw [hlenBs, List.take_length]
  exact ⟨#[], ArenaReadsOuts.empty, bs, hins, rfl, rfl⟩

/-- `QbeCallSpec` for `lz4_compress_block` at buffer capacity `dstCap` (`≤ std3`). -/
theorem lz4Compress_callSpec (dstCap : Nat := defaultLz4Cap) :
    QbeCallSpec codecsUnit "lz4_compress_block"
      (lz4CompressAbi dstCap) (lz4CompressDom dstCap) (Lz4CompressNativePost dstCap) := by
  refine QbeCallSpec.ofIn (U := codecsUnit)
    ⟨⟨lz4_compress_block, by dsimp [codecsUnit, codecsModule, codecs_fns]; simp, rfl⟩,
      NativeAbi.scratchWellFormed_of_wellFormed (lz4CompressAbi_wf dstCap),
      (fun ins hdom => (buf1Dom_spec hdom).1), ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  obtain ⟨_, src, hins, hex⟩ := buf1Dom_spec hdom
  simp only [decide_eq_true_eq] at hex
  rcases hex with ⟨hsrcMax, hcap⟩
  obtain ⟨p0, rfl, hp0, haIn⟩ := arena_in1_unpack hins hin hnwi
  obtain ⟨pd, pw, dst, wb, rfl, hdstLen, hwbLen, _, hpd, hpw, haScr⟩ :=
    CertKit.arena_scr2_unpack hscr hnws
  rw [haIn, haScr] at hm
  dsimp only [codecsUnit, lz4CompressAbi, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg]
  rw [show [(p0, src)].getD 0 (0#64, []) = (p0, src) from rfl,
    show [(pd, dst), (pw, wb)].getD 0 (0#64, []) = (pd, dst) from rfl,
    show [(pd, dst), (pw, wb)].getD 1 (0#64, []) = (pw, wb) from rfl]
  dsimp only
  have hlenSrc := bv64_ofNat_lt (show src.length < 2 ^ 64 by omega)
  have hlenCap : (BitVec.ofNat 64 dst.length).toNat = dstCap := by
    rw [hdstLen, bv64_ofNat_lt (by omega)]
  have hlenWork : (BitVec.ofNat 64 wb.length).toNat = codecsWorkLz4Bytes := by
    rw [hwbLen, bv64_ofNat_lt (by omega)]
  refine codecsEnv_has_lz4Compress _ m _ _
    ⟨src, dst, wb, emp,
      (by rw [hlenSrc]; exact hsrcMax), (by rw [hlenSrc]; exact Nat.le_refl _), (by omega),
      (by rw [hlenSrc, hlenCap]; exact hcap),
      (by rw [hlenCap, hdstLen]; exact Nat.le_refl _), (by omega),
      (by rw [hlenWork, hwbLen]; exact Nat.le_refl _), (by omega), by fperm hm,
      fun outLen dst' wb' m' hdst' _ houtLe henc hm' => ?_⟩
  obtain ⟨hdst'Len, houts⟩ := arenaReadsOut_scr2_0 hdst' hdstLen hpd (by fperm hm')
  refine ⟨#[dst'], houts, src, dst', hins, rfl, hdst'Len, ?_, ?_⟩
  · simpa [hlenSrc] using houtLe
  · simpa [hlenSrc, List.take_length] using henc

/-- `QbeCallSpec` for `lz4_decompress_block` at output capacity `dstCap` (`≤ std3`). -/
theorem lz4Decompress_callSpec (dstCap : Nat := defaultLz4Cap) :
    QbeCallSpec codecsUnit "lz4_decompress_block"
      (lz4DecompressAbi dstCap) (lz4DecompressDom dstCap) (Lz4DecompressNativePost dstCap) := by
  refine QbeCallSpec.ofIn (U := codecsUnit)
    ⟨⟨lz4_decompress_block, by dsimp [codecsUnit, codecsModule, codecs_fns]; simp, rfl⟩,
      NativeAbi.scratchWellFormed_of_wellFormed (lz4DecompressAbi_wf dstCap),
      (fun ins hdom => (buf1Dom_spec hdom).1), ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  obtain ⟨harena, src, hins, _⟩ := buf1Dom_spec hdom
  obtain ⟨p0, rfl, hp0, haIn⟩ := arena_in1_unpack hins hin hnwi
  obtain ⟨pd, dst, rfl, hdstLen, hpd, _, haScr⟩ := CertKit.arena_scr1_unpack hscr hnws
  obtain ⟨_, _, hcapLt64, hcapNe0⟩ := arena_in1_scr1_bounds (hins ▸ harena) rfl
  have hcapNeMax : BitVec.ofNat 64 dst.length ≠ 0xFFFFFFFFFFFFFFFF#64 := hdstLen ▸ hcapNe0
  have hlenSrc := bv64_ofNat_lt (show src.length < 2 ^ 64 by omega)
  have hlenCap : (BitVec.ofNat 64 dst.length).toNat = dstCap := by
    rw [hdstLen, bv64_ofNat_lt hcapLt64]
  rw [haIn, haScr] at hm
  dsimp only [codecsUnit, lz4DecompressAbi, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg]
  rw [show [(p0, src)].getD 0 (0#64, []) = (p0, src) from rfl,
    show [(pd, dst)].getD 0 (0#64, []) = (pd, dst) from rfl]
  dsimp only
  refine codecsEnv_has_lz4Decompress _ m _ _
    ⟨src, dst, emp, (by rw [hlenSrc]; exact Nat.le_refl _), (by omega),
      (by rw [hlenCap, hdstLen]; exact Nat.le_refl _), (by omega),
      by fperm hm, fun rc dst' m' hdst' hpost hm' => ?_⟩
  obtain ⟨hdst'Len, houts⟩ := arenaReadsOut_scr1 hdst' hdstLen hpd (by fperm hm')
  refine ⟨#[dst'], houts, src, dst', hins, rfl, hdst'Len, ?_⟩
  rw [hlenSrc, List.take_length, hlenCap] at hpost
  cases hdec : lz4Decode src with
  | none => rwa [hdec] at hpost
  | some out =>
    rw [hdec] at hpost
    dsimp only at hpost ⊢
    by_cases hfit : out.length ≤ dstCap
    · rw [ite_eq_left ⟨hfit, hcapNeMax⟩] at hpost
      rwa [ite_eq_left hfit]
    · rw [ite_eq_right (fun h => hfit h.1)] at hpost
      rwa [ite_eq_right hfit]

end

@[expose] public section

/-- Verified `NativeProc` for `crc32c_bytes`. -/
def crc32cProc : NativeProc where
  unit := codecsUnit
  fn := "crc32c_bytes"
  abi := crc32cAbi
  dom := crc32cDom
  post := Crc32cNativePost
  spec := crc32c_callSpec

/-- Verified `NativeProc` for `utf8_validate_bytes`. -/
def utf8Proc : NativeProc where
  unit := codecsUnit
  fn := "utf8_validate_bytes"
  abi := utf8Abi
  dom := utf8Dom
  post := Utf8NativePost
  spec := utf8_callSpec

/-- Verified `NativeProc` for `lz4_compress_block`. -/
def lz4CompressProc (dstCap : Nat := defaultLz4Cap) : NativeProc where
  unit := codecsUnit
  fn := "lz4_compress_block"
  abi := lz4CompressAbi dstCap
  dom := lz4CompressDom dstCap
  post := Lz4CompressNativePost dstCap
  spec := lz4Compress_callSpec dstCap

/-- Verified `NativeProc` for `lz4_decompress_block`. -/
def lz4DecompressProc (dstCap : Nat := defaultLz4Cap) : NativeProc where
  unit := codecsUnit
  fn := "lz4_decompress_block"
  abi := lz4DecompressAbi dstCap
  dom := lz4DecompressDom dstCap
  post := Lz4DecompressNativePost dstCap
  spec := lz4Decompress_callSpec dstCap

end

/-! ## 4. Arch-Parametric `Realization` Lifting & Dual-Arch Round-Trip Soundness -/

public section

/-- Bundle of verified x86-64 and AArch64 native realizations over `codecsUnit`. -/
structure DualArchCodecsCert (x64Sem arm64Sem : NativeSem) where
  x64Real : Realization x64Sem codecsUnit
  arm64Real : Realization arm64Sem codecsUnit
  hx64Crc : "crc32c_bytes" ∈ x64Real.exports
  hx64Lz4Comp : "lz4_compress_block" ∈ x64Real.exports
  hx64Lz4Decomp : "lz4_decompress_block" ∈ x64Real.exports
  hx64Utf8 : "utf8_validate_bytes" ∈ x64Real.exports
  harmCrc : "crc32c_bytes" ∈ arm64Real.exports
  harmLz4Comp : "lz4_compress_block" ∈ arm64Real.exports
  harmLz4Decomp : "lz4_decompress_block" ∈ arm64Real.exports
  harmUtf8 : "utf8_validate_bytes" ∈ arm64Real.exports

/-- Construct `DualArchCodecsCert` from two `Realization`s using kernel `exported` checks. -/
def DualArchCodecsCert.ofExported {x64Sem arm64Sem : NativeSem}
    (rX : Realization x64Sem codecsUnit) (rA : Realization arm64Sem codecsUnit)
    (hx1 : exported "crc32c_bytes" rX.exports = true)
    (hx2 : exported "lz4_compress_block" rX.exports = true)
    (hx3 : exported "lz4_decompress_block" rX.exports = true)
    (hx4 : exported "utf8_validate_bytes" rX.exports = true)
    (ha1 : exported "crc32c_bytes" rA.exports = true)
    (ha2 : exported "lz4_compress_block" rA.exports = true)
    (ha3 : exported "lz4_decompress_block" rA.exports = true)
    (ha4 : exported "utf8_validate_bytes" rA.exports = true) :
    DualArchCodecsCert x64Sem arm64Sem :=
  { x64Real := rX, arm64Real := rA
    hx64Crc := mem_of_exported hx1, hx64Lz4Comp := mem_of_exported hx2
    hx64Lz4Decomp := mem_of_exported hx3, hx64Utf8 := mem_of_exported hx4
    harmCrc := mem_of_exported ha1, harmLz4Comp := mem_of_exported ha2
    harmLz4Decomp := mem_of_exported ha3, harmUtf8 := mem_of_exported ha4 }

theorem real_crc32c_spec {sem : NativeSem} (R : Realization sem codecsUnit)
    (hfn : "crc32c_bytes" ∈ R.exports) :
    R.image.Spec sem crc32cDom "crc32c_bytes" crc32cAbi Crc32cNativePost :=
  R.lift hfn crc32c_callSpec

theorem real_utf8_spec {sem : NativeSem} (R : Realization sem codecsUnit)
    (hfn : "utf8_validate_bytes" ∈ R.exports) :
    R.image.Spec sem utf8Dom "utf8_validate_bytes" utf8Abi Utf8NativePost :=
  R.lift hfn utf8_callSpec

theorem real_lz4Compress_spec {sem : NativeSem} (R : Realization sem codecsUnit)
    (hfn : "lz4_compress_block" ∈ R.exports) (dstCap : Nat := defaultLz4Cap) :
    R.image.Spec sem (lz4CompressDom dstCap) "lz4_compress_block"
      (lz4CompressAbi dstCap) (Lz4CompressNativePost dstCap) :=
  R.lift hfn (lz4Compress_callSpec dstCap)

theorem real_lz4Decompress_spec {sem : NativeSem} (R : Realization sem codecsUnit)
    (hfn : "lz4_decompress_block" ∈ R.exports) (dstCap : Nat := defaultLz4Cap) :
    R.image.Spec sem (lz4DecompressDom dstCap) "lz4_decompress_block"
      (lz4DecompressAbi dstCap) (Lz4DecompressNativePost dstCap) :=
  R.lift hfn (lz4Decompress_callSpec dstCap)

theorem DualArchCodecsCert.crc32c_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (C : DualArchCodecsCert x64Sem arm64Sem)
    {bs : List UInt8} (hlen : bs.length + codecsWorkCrcBytes ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "crc32c_bytes" crc32cAbi #[bs] obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "crc32c_bytes" crc32cAbi #[bs] obsA) :
    obsX = obsA ∧ obsX.rc = (crc32cSpec bs).setWidth 64 := by
  have hdom : crc32cProc.dom #[bs] = true := by
    dsimp only [crc32cProc, crc32cDom]
    exact buf1Dom_of (abi := crc32cAbi) (extra := fun _ => true) rfl
      (by change bs.length + [codecsWorkCrcBytes].sum ≤ maxNativeArenaBytes; simpa using hlen) rfl
  exact cross_arch_eq_rc (P := crc32cProc) C.x64Real C.arm64Real (fun _ _ h => h)
    C.hx64Crc C.harmCrc hdom hrX hrA

theorem DualArchCodecsCert.utf8_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (C : DualArchCodecsCert x64Sem arm64Sem)
    {bs : List UInt8} (hlen : bs.length ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "utf8_validate_bytes" utf8Abi #[bs] obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "utf8_validate_bytes" utf8Abi #[bs] obsA) :
    obsX = obsA ∧ obsX.rc = (if validUtf8 bs then 1#64 else 0#64) := by
  have hdom : utf8Proc.dom #[bs] = true :=
    buf1Dom_of (abi := utf8Abi) (extra := fun _ => true) rfl
      (by dsimp [utf8Abi, NativeAbi.ofArgs]; simpa using hlen) rfl
  exact cross_arch_eq_rc (P := utf8Proc) C.x64Real C.arm64Real (fun _ _ h => h)
    C.hx64Utf8 C.harmUtf8 hdom hrX hrA

/-- End-to-end native LZ4 compress-then-decompress round-trip across ANY two realized machines
    (`semC`, `semD`), including cross-ISA compression on x86-64 -> decompression on AArch64. -/
theorem lz4_roundtrip_real {semC semD : NativeSem}
    (RC : Realization semC codecsUnit) (RD : Realization semD codecsUnit)
    (hfc : "lz4_compress_block" ∈ RC.exports) (hfd : "lz4_decompress_block" ∈ RD.exports)
    {compCap recCap : Nat} {src : List UInt8}
    (hmax : src.length ≤ 0x7E000000)
    (hcc : lz4MaxCompressedSize src.length ≤ compCap)
    (hrc : src.length ≤ recCap)
    (hfitC : src.length + (compCap + codecsWorkLz4Bytes) ≤ maxNativeArenaBytes)
    (hfitD : compCap + recCap ≤ maxNativeArenaBytes)
    {obsC : NativeObs}
    (hretC : RC.image.Returns semC "lz4_compress_block" (lz4CompressAbi compCap) #[src] obsC) :
    let comp := obsC.outs[0]!.take obsC.rc.toNat
    lz4Decode comp = some src ∧
    ∃ obsD : NativeObs,
      RD.image.Returns semD "lz4_decompress_block" (lz4DecompressAbi recCap) #[comp] obsD ∧
      obsD.rc = BitVec.ofNat 64 src.length ∧
      obsD.outs.size = 1 ∧
      obsD.outs[0]!.take src.length = src := by
  have hdomC : (lz4CompressProc compCap).dom #[src] = true := by
    dsimp only [lz4CompressProc, lz4CompressDom]
    exact buf1Dom_of (abi := lz4CompressAbi compCap)
      (extra := fun src =>
        decide (src.length ≤ 0x7E000000 ∧ lz4MaxCompressedSize src.length ≤ compCap))
      (lz4CompressAbi_wf compCap)
      (by change src.length + [compCap, codecsWorkLz4Bytes].sum ≤ maxNativeArenaBytes
          simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
          exact hfitC)
      (decide_eq_true ⟨hmax, hcc⟩)
  have hpC := NativeProc.post_of_returns
    (RC.returns (P := lz4CompressProc compCap) (ins := #[src]) hfc hdomC hretC)
  rcases hpC with ⟨src', dstC, heqIn, heqOut, hdstC, hleC, henc⟩
  have heqS : src = src' := by
    have h0 := congrArg (fun a : NativeInputs => a[0]?) heqIn
    simpa using h0
  subst heqS
  have hcompEq : obsC.outs[0]!.take obsC.rc.toNat = dstC.take obsC.rc.toNat := by
    simp [heqOut]
  rw [hcompEq]
  have hdec : lz4Decode (dstC.take obsC.rc.toNat) = some src := lz4Decode_of_encodes henc
  refine ⟨hdec, ?_⟩
  have hcompLen : (dstC.take obsC.rc.toNat).length ≤ compCap := by
    rw [List.length_take]; omega
  have hdomD : (lz4DecompressProc recCap).dom #[dstC.take obsC.rc.toNat] = true := by
    dsimp only [lz4DecompressProc, lz4DecompressDom]
    refine buf1Dom_of (abi := lz4DecompressAbi recCap) (extra := fun _ => true)
      (lz4DecompressAbi_wf recCap) ?_ rfl
    change (dstC.take obsC.rc.toNat).length + [recCap].sum ≤ maxNativeArenaBytes
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  obtain ⟨obsD, hretD, _, hpD⟩ :=
    RD.exists_returns (P := lz4DecompressProc recCap) hfd hdomD
  rcases hpD with ⟨srcD, dstD, heqInD, heqOutD, _, hpostD⟩
  have h0D : dstC.take obsC.rc.toNat = srcD := by
    have h0 := congrArg (fun a : NativeInputs => a[0]?) heqInD
    simpa using h0
  rw [← h0D, hdec] at hpostD
  dsimp only at hpostD
  rw [ite_eq_left hrc] at hpostD
  exact ⟨obsD, hretD, hpostD.1, by simp [heqOutD], by simpa [heqOutD] using hpostD.2⟩

end

/-! ## 5. Single-Compile Fused `Pack64` FastInterp Verification (`≤ std3`) -/

@[expose] public section

/-- Single-compile fused `VerifiedMod` covering all 10 functions in `codecsModule`. -/
def codecsVerifiedMod {P : Prog} (hc : FastInterp.compile codecsModule = .ok P) : VerifiedMod :=
  VerifiedMod.ofCompile hc

/-- Single shared `Pack64` bytecode bundle for `codecsVerifiedMod`. -/
def codecsPackedProg {P : Prog} (hc : FastInterp.compile codecsModule = .ok P) : PackedProg :=
  (codecsVerifiedMod hc).pack64

/-- Base-0 `SpecAt` contract for `crc32c_bytes` (`bs ++ replicate 8192 0` at `0#64`). -/
def Crc32cFiPre : Tup Val [i64, i64, i64, i64] → List UInt8 → Prop
  | (pBuf, len, pWork, wLen, ()), mem =>
    ∃ bs : List UInt8,
      mem = bs ++ List.replicate codecsWorkCrcBytes 0 ∧ pBuf = 0#64 ∧
      len = BitVec.ofNat 64 bs.length ∧ pWork = BitVec.ofNat 64 bs.length ∧
      wLen = BitVec.ofNat 64 codecsWorkCrcBytes ∧ bs.length + codecsWorkCrcBytes < 2 ^ 64

/-- Base-0 `SpecAt` postcondition for `crc32c_bytes`. -/
def Crc32cFiPost : Tup Val [i64, i64, i64, i64] → List UInt8 → BitVec 64 → Mem 64 → Prop
  | (_, _, _, _, ()), mem, rc, _ =>
    ∀ bs : List UInt8, mem = bs ++ List.replicate codecsWorkCrcBytes 0 →
      bs.length + codecsWorkCrcBytes < 2 ^ 64 → rc = (crc32cSpec bs).setWidth 64

/-- Base-0 `SpecAt` precondition for `utf8_validate_bytes` (`bs` at `0#64`). -/
def Utf8FiPre : Tup Val [i64, i64] → List UInt8 → Prop
  | (pBuf, len, ()), bs => pBuf = 0#64 ∧ len = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64

/-- Base-0 `SpecAt` postcondition for `utf8_validate_bytes`. -/
def Utf8FiPost : Tup Val [i64, i64] → List UInt8 → BitVec 64 → Mem 64 → Prop
  | (_, _, ()), bs, rc, _ => bs.length < 2 ^ 64 → rc = (if validUtf8 bs then 1#64 else 0#64)

/-- Base-0 `SpecAt` precondition for `lz4_compress_block` (`src ++ dst ++ work` at `0#64`). -/
def Lz4CompFiPre (dstCap : Nat) : Tup Val [i64, i64, i64, i64, i64, i64] → List UInt8 → Prop
  | (pSrc, lSrc, pDst, cDst, pWork, lWork, ()), mem =>
    ∃ src : List UInt8,
      mem = src ++ List.replicate (dstCap + codecsWorkLz4Bytes) 0 ∧
      pSrc = 0#64 ∧ lSrc = BitVec.ofNat 64 src.length ∧
      pDst = BitVec.ofNat 64 src.length ∧ cDst = BitVec.ofNat 64 dstCap ∧
      pWork = BitVec.ofNat 64 (src.length + dstCap) ∧
      lWork = BitVec.ofNat 64 codecsWorkLz4Bytes ∧ src.length ≤ 0x7E000000 ∧
      lz4MaxCompressedSize src.length ≤ dstCap ∧ src.length + dstCap + codecsWorkLz4Bytes < 2 ^ 64

/-- Base-0 `SpecAt` postcondition for `lz4_compress_block`. -/
def Lz4CompFiPost (dstCap : Nat) :
    Tup Val [i64, i64, i64, i64, i64, i64] → List UInt8 → BitVec 64 → Mem 64 → Prop
  | (_, _, _, _, _, _, ()), mem, rc, m' =>
    ∀ src : List UInt8,
      mem = src ++ List.replicate (dstCap + codecsWorkLz4Bytes) 0 →
      src.length ≤ 0x7E000000 → lz4MaxCompressedSize src.length ≤ dstCap →
      src.length + dstCap + codecsWorkLz4Bytes < 2 ^ 64 →
      rc.toNat ≤ lz4MaxCompressedSize src.length ∧
      ∃ dst' : List UInt8, dst'.length = dstCap ∧
        m'.loadBytes (BitVec.ofNat 64 src.length) dstCap = some dst' ∧
        Lz4Encodes [] src (dst'.take rc.toNat)

/-- Base-0 `SpecAt` precondition for `lz4_decompress_block` (`src ++ dst` at `0#64`). -/
def Lz4DecFiPre (dstCap : Nat) : Tup Val [i64, i64, i64, i64] → List UInt8 → Prop
  | (pSrc, lSrc, pDst, cDst, ()), mem =>
    ∃ src : List UInt8,
      mem = src ++ List.replicate dstCap 0 ∧ pSrc = 0#64 ∧ lSrc = BitVec.ofNat 64 src.length ∧
      pDst = BitVec.ofNat 64 src.length ∧ cDst = BitVec.ofNat 64 dstCap ∧
      src.length + dstCap < 2 ^ 64 ∧ dstCap < 2 ^ 64 - 1

/-- Base-0 `SpecAt` postcondition for `lz4_decompress_block`. -/
def Lz4DecFiPost (dstCap : Nat) :
    Tup Val [i64, i64, i64, i64] → List UInt8 → BitVec 64 → Mem 64 → Prop
  | (_, _, _, _, ()), mem, rc, m' =>
    ∀ src : List UInt8, mem = src ++ List.replicate dstCap 0 →
      src.length + dstCap < 2 ^ 64 → dstCap < 2 ^ 64 - 1 →
      match lz4Decode src with
      | some out =>
        if out.length ≤ dstCap then
          rc = BitVec.ofNat 64 out.length ∧
          m'.loadBytes (BitVec.ofNat 64 src.length) out.length = some out
        else rc = 0xFFFFFFFFFFFFFFFF#64
      | none => rc = 0xFFFFFFFFFFFFFFFF#64

end

public section
theorem crc32c_specAt :
    SpecAt [i64, i64, i64, i64] codecsEnv codecsModule crc32c_bytes Crc32cFiPre Crc32cFiPost := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, _, _, ⟨⟩⟩ _ ⟨bs, rfl, rfl, rfl, rfl, rfl, hfit⟩ _
  have hm := sep_at0_append2 bs (List.replicate codecsWorkCrcBytes 0) (by simp; omega)
  refine wp_ofModule_of_env (by dsimp [codecsModule, codecs_fns]; simp)
    (codecsEnv_has_crc32cBytes _ _ _ _
      ⟨bs, List.replicate codecsWorkCrcBytes 0, emp,
        (by rw [bv64_ofNat_lt (by omega)]; exact Nat.le_refl _), (by omega),
        (by rw [bv64_ofNat_lt (by unfold codecsWorkCrcBytes; decide)]; simp),
        (by simp; omega), by fperm hm, fun _ _ _ _ bs' hmEq _ => ?_⟩)
  cases append_rep_inj hmEq
  rw [bv64_ofNat_lt (by omega), List.take_length]

theorem utf8_specAt :
    SpecAt [i64, i64] codecsEnv codecsModule utf8_validate_bytes Utf8FiPre Utf8FiPost := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, ⟨⟩⟩ bs ⟨rfl, rfl, hfit⟩ _
  have hm : bytes 0#64 bs (bs.At 0#64) := rfl
  refine wp_ofModule_of_env (by dsimp [codecsModule, codecs_fns]; simp)
    (codecsEnv_has_utf8Validate _ _ _ _
      ⟨bs, emp, (by rw [bv64_ofNat_lt hfit]; exact Nat.le_refl _), (by omega),
        by fperm hm, fun _ => by rw [bv64_ofNat_lt hfit, List.take_length]⟩)

theorem lz4Compress_specAt (dstCap : Nat) :
    SpecAt [i64, i64, i64, i64, i64, i64] codecsEnv codecsModule lz4_compress_block
      (Lz4CompFiPre dstCap) (Lz4CompFiPost dstCap) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, ⟨⟩⟩ _
    ⟨src, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmax, hcap, hfit⟩ _
  have hm := sep_at0_append3 src (List.replicate dstCap 0)
    (List.replicate codecsWorkLz4Bytes 0) (by simp; omega)
  rw [list_replicate_add dstCap codecsWorkLz4Bytes 0, ← List.append_assoc]
  simp only [List.length_replicate] at hm
  have h1 := bv64_ofNat_lt (show src.length < 2 ^ 64 by omega)
  have h2 := bv64_ofNat_lt (show dstCap < 2 ^ 64 by omega)
  have h3 := bv64_ofNat_lt (show codecsWorkLz4Bytes < 2 ^ 64 by unfold codecsWorkLz4Bytes; decide)
  refine wp_ofModule_of_env (by dsimp [codecsModule, codecs_fns]; simp)
    (codecsEnv_has_lz4Compress _ _ _ _
      ⟨src, List.replicate dstCap 0, List.replicate codecsWorkLz4Bytes 0, emp,
        (by rw [h1]; exact hmax), (by rw [h1]; exact Nat.le_refl _), (by omega),
        (by rw [h1, h2]; exact hcap), (by rw [h2]; simp), (by simp; omega),
        (by rw [h3]; simp), (by simp; omega), by fperm hm,
        fun _ dst' _ m' hdst' _ houtLe henc hm' src' hmEq _ _ _ => ?_⟩)
  rw [List.append_assoc] at hmEq
  cases append_rep2_inj hmEq
  obtain ⟨hdstLen, hload⟩ := loadBytes_exact_of_sep hdst' (by fperm hm') (by omega)
  exact ⟨by simpa [h1] using houtLe, dst', hdstLen, hload,
    by simpa [h1, List.take_length] using henc⟩

theorem lz4Decompress_specAt (dstCap : Nat) :
    SpecAt [i64, i64, i64, i64] codecsEnv codecsModule lz4_decompress_block
      (Lz4DecFiPre dstCap) (Lz4DecFiPost dstCap) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, _, _, ⟨⟩⟩ _ ⟨src, rfl, rfl, rfl, rfl, rfl, hfit, hcapNe⟩ _
  have hm := sep_at0_append2 src (List.replicate dstCap 0) (by simp; omega)
  have h1 := bv64_ofNat_lt (show src.length < 2 ^ 64 by omega)
  have h2 := bv64_ofNat_lt (show dstCap < 2 ^ 64 by omega)
  have hne := bv64_ne_allOnes hcapNe
  refine wp_ofModule_of_env (by dsimp [codecsModule, codecs_fns]; simp)
    (codecsEnv_has_lz4Decompress _ _ _ _
      ⟨src, List.replicate dstCap 0, emp, (by rw [h1]; exact Nat.le_refl _), (by omega),
        (by rw [h2]; simp), (by simp; omega), by fperm hm,
        fun _ dst' m' hdst' hpost hm' src' hmEq _ _ => ?_⟩)
  cases append_rep_inj hmEq
  rw [h1, List.take_length, h2] at hpost
  cases hdec : lz4Decode src with
  | none => rwa [hdec] at hpost
  | some out =>
    rw [hdec] at hpost
    dsimp only at hpost ⊢
    by_cases hfitOut : out.length ≤ dstCap
    · rw [ite_eq_left ⟨hfitOut, hne⟩] at hpost
      rw [ite_eq_left hfitOut]
      exact ⟨hpost.1, loadBytes_prefix_of_sep hdst' hfitOut hpost.2 (by fperm hm') (by omega)⟩
    · rw [ite_eq_right (fun h => hfitOut h.1)] at hpost
      rwa [ite_eq_right hfitOut]

end

@[expose] public section

/-- Extract verified `Pack64` entrypoint for `crc32c_bytes`. -/
def crc32cFiVerified {P : Prog} (hc : FastInterp.compile codecsModule = .ok P) :
    Verified [i64, i64, i64, i64] :=
  (codecsVerifiedMod hc).entry codecsModule_ok rfl
    (by dsimp [codecsVerifiedMod, VerifiedMod.ofCompile, codecsModule, codecs_fns]; simp)
    crc32c_specAt
/-- Extract verified `Pack64` entrypoint for `utf8_validate_bytes`. -/
def utf8FiVerified {P : Prog} (hc : FastInterp.compile codecsModule = .ok P) :
    Verified [i64, i64] :=
  (codecsVerifiedMod hc).entry codecsModule_ok rfl
    (by dsimp [codecsVerifiedMod, VerifiedMod.ofCompile, codecsModule, codecs_fns]; simp)
    utf8_specAt
/-- Extract verified `Pack64` entrypoint for `lz4_compress_block`. -/
def lz4CompressFiVerified {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (dstCap : Nat := defaultLz4Cap) : Verified [i64, i64, i64, i64, i64, i64] :=
  (codecsVerifiedMod hc).entry codecsModule_ok rfl
    (by dsimp [codecsVerifiedMod, VerifiedMod.ofCompile, codecsModule, codecs_fns]; simp)
    (lz4Compress_specAt dstCap)
/-- Extract verified `Pack64` entrypoint for `lz4_decompress_block`. -/
def lz4DecompressFiVerified {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (dstCap : Nat := defaultLz4Cap) : Verified [i64, i64, i64, i64] :=
  (codecsVerifiedMod hc).entry codecsModule_ok rfl
    (by dsimp [codecsVerifiedMod, VerifiedMod.ofCompile, codecsModule, codecs_fns]; simp)
    (lz4Decompress_specAt dstCap)

/-- Fuel-free `Pack64` CRC32C execution over `bs : ByteArray`. -/
def crc32cFiRun {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (bs : ByteArray) (hFit : bs.size + codecsWorkCrcBytes < USize.size) : UInt64 :=
  let mem0 : ByteArray := bs ++ ByteArray.mk (Array.replicate codecsWorkCrcBytes 0)
  runVerifiedPackedRc (crc32cFiVerified hc) pp
    (0#64, BitVec.ofNat 64 bs.size, BitVec.ofNat 64 bs.size,
      BitVec.ofNat 64 codecsWorkCrcBytes, ())
    mem0
    ⟨bs.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, Nat.lt_of_lt_of_le hFit USize.size_le⟩
    (by rw [ba_append_rep_size]; exact hFit)

/-- Fuel-free `Pack64` UTF-8 validation execution over `bs : ByteArray`. -/
def utf8FiRun {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (bs : ByteArray) (hFit : bs.size < USize.size) : UInt64 :=
  runVerifiedPackedRc (utf8FiVerified hc) pp
    (0#64, BitVec.ofNat 64 bs.size, ())
    bs
    ⟨rfl, rfl, Nat.lt_of_lt_of_le hFit USize.size_le⟩
    hFit

/-- Fuel-free `Pack64` LZ4 compression execution returning `(compressedLen, compressedSlice)`. -/
def lz4CompressFiRun {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (dstCap : Nat := defaultLz4Cap) (src : ByteArray)
    (hMax : src.size ≤ 0x7E000000) (hCap : lz4MaxCompressedSize src.size ≤ dstCap)
    (hFit : src.size + dstCap + codecsWorkLz4Bytes < USize.size) : UInt64 × ByteArray :=
  let mem0 : ByteArray := src ++ ByteArray.mk (Array.replicate (dstCap + codecsWorkLz4Bytes) 0)
  runVerifiedPackedWith (lz4CompressFiVerified hc dstCap) pp
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 dstCap,
      BitVec.ofNat 64 (src.size + dstCap), BitVec.ofNat 64 codecsWorkLz4Bytes, ())
    mem0
    ⟨src.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, rfl, rfl, hMax, hCap, Nat.lt_of_lt_of_le hFit USize.size_le⟩
    (by rw [ba_append_rep_size]; omega)
    fun rc mem' => (rc, mem'.extract src.size (src.size + rc.toNat))

/-- Fuel-free `Pack64` LZ4 decompression returning `some dst` or `none` on reject (`-1`). -/
def lz4DecompressFiRun {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (dstCap : Nat := defaultLz4Cap) (src : ByteArray)
    (hFit : src.size + dstCap < USize.size) (hCapNe : dstCap < 2 ^ 64 - 1) :
    Option ByteArray :=
  let mem0 : ByteArray := src ++ ByteArray.mk (Array.replicate dstCap 0)
  runVerifiedPackedWith (lz4DecompressFiVerified hc dstCap) pp
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 dstCap, ())
    mem0
    ⟨src.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, Nat.lt_of_lt_of_le hFit USize.size_le, hCapNe⟩
    (by rw [ba_append_rep_size]; exact hFit)
    fun rc mem' =>
      if rc == 0xFFFFFFFFFFFFFFFF then none
      else some (mem'.extract src.size (src.size + rc.toNat))

end

public section

/-- Exact `Pack64` FastInterp correctness for `crc32c_bytes` (`≤ std3`). -/
theorem crc32cFiRun_eq {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (bs : ByteArray) (hFit : bs.size + codecsWorkCrcBytes < USize.size) :
    (crc32cFiRun hc pp bs hFit).toBitVec = (crc32cSpec bs.data.toList).setWidth 64 := by
  dsimp only [crc32cFiRun]
  obtain ⟨_, _, _, _, hpost⟩ := runVerifiedPackedRc_post (crc32cFiVerified hc) pp _ _ _ _
  exact hpost bs.data.toList (by simp [ByteArray.data_append, Array.toList_replicate])
    (Nat.lt_of_lt_of_le hFit USize.size_le)

/-- Exact `Pack64` FastInterp correctness for `utf8_validate_bytes` (`≤ std3`). -/
theorem utf8FiRun_eq {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (bs : ByteArray) (hFit : bs.size < USize.size) :
    (utf8FiRun hc pp bs hFit).toBitVec = (if validUtf8 bs.data.toList then 1#64 else 0#64) := by
  dsimp only [utf8FiRun]
  obtain ⟨_, _, _, _, hpost⟩ := runVerifiedPackedRc_post (utf8FiVerified hc) pp _ _ _ _
  exact hpost (Nat.lt_of_lt_of_le hFit USize.size_le)

/-- Exact `Pack64` FastInterp soundness for `lz4_compress_block` (`≤ std3`). -/
theorem lz4CompressFiRun_sound {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (dstCap : Nat := defaultLz4Cap) (src : ByteArray)
    (hMax : src.size ≤ 0x7E000000) (hCap : lz4MaxCompressedSize src.size ≤ dstCap)
    (hFit : src.size + dstCap + codecsWorkLz4Bytes < USize.size) :
    let res := lz4CompressFiRun hc pp dstCap src hMax hCap hFit
    res.1.toNat ≤ lz4MaxCompressedSize src.size ∧
    res.2.size = res.1.toNat ∧
    Lz4Encodes [] src.data.toList res.2.data.toList ∧
    lz4Decode res.2.data.toList = some src.data.toList := by
  dsimp only [lz4CompressFiRun]
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 dstCap,
      BitVec.ofNat 64 (src.size + dstCap), BitVec.ofNat 64 codecsWorkLz4Bytes, ())
  let mem0 : ByteArray := src ++ ByteArray.mk (Array.replicate (dstCap + codecsWorkLz4Bytes) 0)
  have hPre : (lz4CompressFiVerified hc dstCap).Pre args mem0.data.toList :=
    ⟨src.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, rfl, rfl, hMax, hCap, Nat.lt_of_lt_of_le hFit USize.size_le⟩
  have hMemSz : mem0.size < USize.size := by rw [ba_append_rep_size]; omega
  obtain ⟨rc, mem', m', heq, hsz, href, hpost⟩ :=
    runVerifiedPackedWith_sound (lz4CompressFiVerified hc dstCap) pp args mem0 hPre hMemSz
      (fun rc mem' => (rc, mem'.extract src.size (src.size + rc.toNat)))
  erw [heq]
  have hmemSize : mem'.size = src.size + (dstCap + codecsWorkLz4Bytes) := by
    rw [hsz, ba_append_rep_size]
  have hsp := hpost src.data.toList
    (by simp [mem0, ByteArray.data_append, Array.toList_replicate]) hMax hCap
    (Nat.lt_of_lt_of_le hFit USize.size_le)
  rcases hsp with ⟨hle, dst', hdstLen, hload, henc⟩
  have hrcNat : rc.toBitVec.toNat = rc.toNat := rfl
  rw [hrcNat] at hle henc
  have hfitDst : src.size + dstCap ≤ mem'.size := by rw [hmemSize]; omega
  have hfitOut : rc.toNat ≤ dstCap := Nat.le_trans hle hCap
  have htake : m'.loadBytes (BitVec.ofNat 64 src.size) rc.toNat = some (dst'.take rc.toNat) :=
    loadBytes_prefix hfitOut hload
  have hex : mem'.extract src.size (src.size + rc.toNat) = ⟨(dst'.take rc.toNat).toArray⟩ :=
    extract_of_loadBytes href (by rw [hmemSize]; exact Nat.lt_of_le_of_lt (by omega) hFit)
      (by omega) htake
  rw [hex]
  refine ⟨hle, ?_, henc, lz4Decode_of_encodes henc⟩
  change (dst'.take rc.toNat).length = rc.toNat
  simp [hdstLen, Nat.min_eq_left hfitOut]

/-- Exact `Pack64` FastInterp correctness for `lz4_decompress_block` (`≤ std3`). -/
theorem lz4DecompressFiRun_eq {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (dstCap : Nat := defaultLz4Cap) (src : ByteArray)
    (hFit : src.size + dstCap < USize.size) (hCapNe : dstCap < 2 ^ 64 - 1) :
    lz4DecompressFiRun hc pp dstCap src hFit hCapNe =
      match lz4Decode src.data.toList with
      | some out => if out.length ≤ dstCap then some ⟨out.toArray⟩ else none
      | none => none := by
  dsimp only [lz4DecompressFiRun]
  rw [runVerifiedPackedOpt_eq (lz4DecompressFiVerified hc dstCap) pp
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 dstCap, ())
    src dstCap hFit hCapNe
    ⟨src.data.toList, by simp [ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, Nat.lt_of_lt_of_le hFit USize.size_le, hCapNe⟩
    (lz4Decode src.data.toList)
    fun _ _ hpost => hpost src.data.toList
      (by simp [ByteArray.data_append, Array.toList_replicate])
      (Nat.lt_of_lt_of_le hFit USize.size_le) hCapNe]
  cases lz4Decode src.data.toList <;> rfl

/-- End-to-end zero-copy, fuel-free `Pack64` FastInterp LZ4 round-trip theorem (`≤ std3`):
    compressing `src` then decompressing always returns `some src`. -/
theorem lz4_fastInterp_roundtrip {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (compCap recCap : Nat) (src : ByteArray)
    (hMax : src.size ≤ 0x7E000000)
    (hCompCap : lz4MaxCompressedSize src.size ≤ compCap)
    (hRecCap : src.size ≤ recCap)
    (hFitC : src.size + compCap + codecsWorkLz4Bytes < USize.size)
    (_hFitD : compCap + recCap < USize.size)
    (hCapNe : recCap < 2 ^ 64 - 1) :
    let comp := (lz4CompressFiRun hc pp compCap src hMax hCompCap hFitC).2
    comp.size ≤ compCap ∧
    ∀ hFitD' : comp.size + recCap < USize.size,
      lz4DecompressFiRun hc pp recCap comp hFitD' hCapNe = some src := by
  have hs := lz4CompressFiRun_sound hc pp compCap src hMax hCompCap hFitC
  dsimp only at hs ⊢
  refine ⟨Nat.le_trans (by rw [hs.2.1]; exact hs.1) hCompCap, fun hFitD' => ?_⟩
  rw [lz4DecompressFiRun_eq hc pp recCap _ hFitD' hCapNe, hs.2.2.2]
  dsimp only
  have hlen : src.data.toList.length ≤ recCap := by simpa using hRecCap
  rw [ite_eq_left hlen]

/-! ## 6. Strict `≤ std3` Axiom Assertions -/

#assert_std3 crc32cByteBits_eq_step0
#assert_std3 crc32cSlice8Update_eq_bitUpdate
#assert_std3 lz4Decode_lz4Encode
#assert_std3 validUtf8Dfa_eq_validUtf8
#assert_std3 crc32cBytes_wp
#assert_std3 lz4CompressBlock_wp
#assert_std3 lz4DecompressBlock_wp
#assert_std3 utf8ValidateBytes_wp
#assert_std3 codecsModule_ok
#assert_std3 lz4Roundtrip_wp
#assert_std3 lz4_compress_decompress_roundtrip_wp
#assert_std3 codecsUnit
#assert_std3 codecsInterpReal
#assert_std3 crc32c_callSpec
#assert_std3 utf8_callSpec
#assert_std3 lz4Compress_callSpec
#assert_std3 lz4Decompress_callSpec
#assert_std3 crc32cProc
#assert_std3 utf8Proc
#assert_std3 lz4CompressProc
#assert_std3 lz4DecompressProc
#assert_std3 DualArchCodecsCert.crc32c_cross_arch_eq
#assert_std3 DualArchCodecsCert.utf8_cross_arch_eq
#assert_std3 lz4_roundtrip_real
#assert_std3 crc32c_specAt
#assert_std3 utf8_specAt
#assert_std3 lz4Compress_specAt
#assert_std3 lz4Decompress_specAt
#assert_std3 codecsVerifiedMod

run_meta do
  for nm in [
    ``codecsVerifiedMod, ``crc32cFiVerified, ``utf8FiVerified,
    ``lz4CompressFiVerified, ``lz4DecompressFiVerified,
    ``crc32cFiRun_eq, ``utf8FiRun_eq,
    ``lz4CompressFiRun_sound, ``lz4DecompressFiRun_eq,
    ``lz4_fastInterp_roundtrip
  ] do
    let env ← Lean.getEnv
    let some ci := env.find? nm
      | throwError "{nm}: missing constant"
    if ci.isUnsafe then
      throwError "{nm}: marked unsafe"
    for ax in ← Lean.collectAxioms nm do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{nm}: unexpected axiom outside std3: {ax}"

end

end LeanQbe.T.Examples.Codecs
