/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.DataKernels.Proofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free `QbeUnit`, `NativeProc`, Dual-Arch `Realization byteSem` Bundle & `#assert_std3`
(`LeanQbe.T.Examples.Crypto.DataKernels.Cert`)

Packages the verified high-speed SWAR 64-bit data kernels (`memchr_swar`, `popcnt_buf`,
`popcnt_buf_hw`, `utf8_validate`) into:
1. Verified `QbeUnit`s (`dataKernelsUnit` & `popcntHwUnit`) and certified interpreter realizations
   (`dataKernelsInterpReal` & `popcntHwInterpReal`).
2. Zero-scratch C byte-buffer `NativeAbi`s, `QbeCallSpec`s, and `NativeProc`s (`memchrProc`,
   `popcntBufProc`, `popcntBufHwProc`, `utf8ValidateProc`).
3. `DualArchDataKernelsCert`: arch-parametric dual-architecture (`x86-64` & `AArch64`)
   `Realization byteSem` certificate bundle proving dual-arch `CodeImage.Spec`, consistency,
   totality (`exists_returns`), and cross-architecture functional equivalence (`x86-64 ≡ AArch64`).
   (Instantiated on concrete `Amd64.Native.byteSem` and `Arm64.Native.byteSem` machine-code images
   in `LeanQbeTest.T.DataKernelsTest` so `LeanQbe.T.Examples.Hub` stays 100% arch-isolated.)
4. `#assert_std3` kernel axiom audits across all specifications, proofs, and certificates.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.DataKernels

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native

@[expose] public section

/-! ## 1. Verified `QbeUnit`s & Certified `InterpRealization`s -/

/-- Closed verified `QbeUnit` for the dual-arch data kernels (`memchr_swar`, `popcnt_buf`,
`utf8_validate`). -/
def dataKernelsUnit : QbeUnit :=
  ⟨dataKernelsModule, dataKernelsEnv, dataKernelsModule_ok⟩

/-- `dataKernelsUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
instance : ModuleNoStackAlloc dataKernelsUnit.mod := ⟨by decide⟩

/-- Closed verified `QbeUnit` for the 4×-unrolled hardware `popcnt` kernel (`popcnt_buf_hw`). -/
def popcntHwUnit : QbeUnit :=
  ⟨popcntHwModule, popcntHwEnv, popcntHwModule_ok⟩

/-- Certified interpreter realization of `dataKernelsUnit`. -/
def dataKernelsInterpReal : InterpRealization dataKernelsUnit :=
  InterpRealization.ofUnit dataKernelsUnit rfl

/-- Certified interpreter realization of `popcntHwUnit`. -/
def popcntHwInterpReal : InterpRealization popcntHwUnit :=
  InterpRealization.ofUnit popcntHwUnit rfl

/-! ## 2. Byte-Buffer C ABIs, Domains & Postconditions (`0` Scratch Buffers) -/

/-- 3-register C ABI `(buf, len, needle)` for `memchr_swar(const uint8_t *buf, uint64_t len,
uint64_t needle)` with zero scratch buffers (`outs = #[]`). -/
def memchrAbi (needle : UInt8) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .imm needle.toUInt64]

/-- Decidable input domain for `memchr_swar` (`ins.size = 1` and `ins[0].length ≤ 2^40`). -/
def memchrDom (needle : UInt8) : NativeDom :=
  nativeArenaDom (memchrAbi needle) maxNativeArenaBytes

/-- Postcondition for `memchr_swar`: return register `obs.rc` equals `memchrSpec ins[0] needle`. -/
def memchrPost (needle : UInt8) : NativePost := fun ins obs =>
  ∃ (_ : 0 < ins.size),
    obs.rc = BitVec.ofNat 64 (memchrSpec ins[0] needle) ∧
    obs.outs = #[]

/-- 2-register C ABI `(buf, len)` shared by `popcnt_buf`, `popcnt_buf_hw`, and `utf8_validate`. -/
def buf1Abi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0]

/-- Decidable input domain for 1-buffer kernels (`ins.size = 1` and `ins[0].length ≤ 2^40`). -/
def buf1Dom : NativeDom :=
  nativeArenaDom buf1Abi maxNativeArenaBytes

/-- Postcondition for `popcnt_buf` and `popcnt_buf_hw`: `obs.rc` equals `popcntBufSpec ins[0]`. -/
def popcntBufPost : NativePost := fun ins obs =>
  ∃ (_ : 0 < ins.size),
    obs.rc = BitVec.ofNat 64 (popcntBufSpec ins[0]) ∧
    obs.outs = #[]

/-- Postcondition for `utf8_validate`: `obs.rc` is `1#64` iff `utf8ValidSpec ins[0] = true`
(equivalently `Utf8Valid ins[0]` per RFC 3629 §3–§4), and `0#64` otherwise. -/
def utf8ValidatePost : NativePost := fun ins obs =>
  ∃ (_ : 0 < ins.size),
    obs.rc = (if utf8ValidSpec ins[0] then 1#64 else 0#64) ∧
    (obs.rc = 1#64 ↔ Utf8Valid ins[0]) ∧
    obs.outs = #[]

end

public section

/-! ## 3. `QbeCallSpec` Proofs & Verified `NativeProc`s -/

private theorem head_len_le_sum {xs : List (List UInt8)} (h : 1 ≤ xs.length) :
    xs[0].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, rest⟩
  · simp at h
  · simp

private theorem arena_single_buf {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {p0 : BitVec 64} {b0 : List UInt8} {inRest : List (BitVec 64 × List UInt8)}
    (hin : inBufs = (p0, b0) :: inRest) (hscr : scrBufs = [])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    (bytes p0 b0 ⋆ arenaMem inRest) m := by
  subst hin; subst hscr
  dsimp only [arenaMem] at hm
  rw [sep_emp] at hm
  exact hm

/-- Domain admission lemma for `memchrDom`. -/
theorem memchrDom_of_len (needle : UInt8) {bs : List UInt8}
    (h : bs.length ≤ maxNativeArenaBytes) :
    memchrDom needle #[bs] = true := by
  simp only [memchrDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, memchrAbi, NativeAbi.ofArgs], ?_⟩
  simpa [memchrAbi, NativeAbi.ofArgs] using h

/-- Domain admission lemma for `buf1Dom`. -/
theorem buf1Dom_of_len {bs : List UInt8} (h : bs.length ≤ maxNativeArenaBytes) :
    buf1Dom #[bs] = true := by
  simp only [buf1Dom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, buf1Abi, NativeAbi.ofArgs], ?_⟩
  simpa [buf1Abi, NativeAbi.ofArgs] using h

/-- Arch-free `QbeCallSpec` for `memchr_swar`. -/
theorem memchr_callSpec (needle : UInt8) :
    QbeCallSpec dataKernelsUnit "memchr_swar"
      (memchrAbi needle) (memchrDom needle) (memchrPost needle) := by
  refine ⟨memchrSwar, ?_, rfl, fun _ h => h, ?_⟩
  · exact List.mem_cons_self
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : (memchrAbi needle).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (memchrAbi needle).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwf := NativeAbi.wellFormed_of_guardDom hdom'
  have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, memchrAbi, NativeAbi.ofArgs] at hwf; omega
  have hsum : (ins.toList.map List.length).sum ≤ 2 ^ 40 := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [memchrAbi, NativeAbi.ofArgs, maxNativeArenaBytes] using hx
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hscrNil : scrBufs = [] := List.eq_nil_of_length_eq_zero (by
    simpa [memchrAbi, NativeAbi.ofArgs] using hscrLen)
  rcases hcons : inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · rw [hcons] at hinLen; simp at hinLen; omega
  · have hb0 : b0 = ins[0] := by
      have := hinEq 0 (by omega)
      simpa [hcons] using this
    have hl0 : b0.length ≤ 2 ^ 40 := by
      have hp := head_len_le_sum (xs := ins.toList) (by simpa using hins1)
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hm' := arena_single_buf rfl hscrNil (hcons ▸ hm)
    have hlen_bv : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hn_eq : UInt8.ofNat (needle.toUInt64.toBitVec.toNat % 256) = needle := by
      rw [UInt64.toNat_toBitVec, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt needle.toNat_lt,
          UInt8.ofNat_toNat]
    dsimp only [dataKernelsUnit, memchrAbi, NativeAbi.ofArgs, List.toList_toArray,
      nativeArgs, evalNativeArg, List.getElem?_cons_zero]
    refine memchrSwar_wp dataKernelsEnv _ m _ _
      ⟨b0, arenaMem inRest, hm', hlen_bv, by omega, ?_⟩
    rw [hn_eq, hb0]
    subst hscrNil
    exact ⟨#[], ArenaReadsOuts.empty, hins1, rfl, rfl⟩

/-- Arch-free `QbeCallSpec` for dual-arch `popcnt_buf`. -/
theorem popcntBuf_callSpec :
    QbeCallSpec dataKernelsUnit "popcnt_buf" buf1Abi buf1Dom popcntBufPost := by
  refine ⟨popcntBuf, ?_, rfl, fun _ h => h, ?_⟩
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : buf1Abi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + buf1Abi.scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwf := NativeAbi.wellFormed_of_guardDom hdom'
  have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, buf1Abi, NativeAbi.ofArgs] at hwf; omega
  have hsum : (ins.toList.map List.length).sum ≤ 2 ^ 40 := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [buf1Abi, NativeAbi.ofArgs, maxNativeArenaBytes] using hx
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hscrNil : scrBufs = [] := List.eq_nil_of_length_eq_zero (by
    simpa [buf1Abi, NativeAbi.ofArgs] using hscrLen)
  rcases hcons : inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · rw [hcons] at hinLen; simp at hinLen; omega
  · have hb0 : b0 = ins[0] := by
      have := hinEq 0 (by omega)
      simpa [hcons] using this
    have hl0 : b0.length ≤ 2 ^ 40 := by
      have hp := head_len_le_sum (xs := ins.toList) (by simpa using hins1)
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hm' := arena_single_buf rfl hscrNil (hcons ▸ hm)
    have hlen_bv : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only [dataKernelsUnit, buf1Abi, NativeAbi.ofArgs, List.toList_toArray,
      nativeArgs, evalNativeArg, List.getElem?_cons_zero]
    refine popcntBuf_wp dataKernelsEnv _ m _ _
      ⟨b0, arenaMem inRest, hm', hlen_bv, by omega, ?_⟩
    rw [hb0]
    subst hscrNil
    exact ⟨#[], ArenaReadsOuts.empty, hins1, rfl, rfl⟩

/-- Arch-free `QbeCallSpec` for hardware-`popcnt` `popcnt_buf_hw`. -/
theorem popcntBufHw_callSpec :
    QbeCallSpec popcntHwUnit "popcnt_buf_hw" buf1Abi buf1Dom popcntBufPost := by
  refine ⟨popcntBufHw, ?_, rfl, fun _ h => h, ?_⟩
  · exact List.mem_cons_self
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : buf1Abi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + buf1Abi.scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwf := NativeAbi.wellFormed_of_guardDom hdom'
  have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, buf1Abi, NativeAbi.ofArgs] at hwf; omega
  have hsum : (ins.toList.map List.length).sum ≤ 2 ^ 40 := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [buf1Abi, NativeAbi.ofArgs, maxNativeArenaBytes] using hx
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hscrNil : scrBufs = [] := List.eq_nil_of_length_eq_zero (by
    simpa [buf1Abi, NativeAbi.ofArgs] using hscrLen)
  rcases hcons : inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · rw [hcons] at hinLen; simp at hinLen; omega
  · have hb0 : b0 = ins[0] := by
      have := hinEq 0 (by omega)
      simpa [hcons] using this
    have hl0 : b0.length ≤ 2 ^ 40 := by
      have hp := head_len_le_sum (xs := ins.toList) (by simpa using hins1)
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hm' := arena_single_buf rfl hscrNil (hcons ▸ hm)
    have hlen_bv : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only [popcntHwUnit, buf1Abi, NativeAbi.ofArgs, List.toList_toArray,
      nativeArgs, evalNativeArg, List.getElem?_cons_zero]
    refine popcntBufHw_wp popcntHwEnv _ m _ _
      ⟨b0, arenaMem inRest, hm', hlen_bv, by omega, ?_⟩
    rw [hb0]
    subst hscrNil
    exact ⟨#[], ArenaReadsOuts.empty, hins1, rfl, rfl⟩

/-- Arch-free `QbeCallSpec` for RFC 3629 `utf8_validate`. -/
theorem utf8Validate_callSpec :
    QbeCallSpec dataKernelsUnit "utf8_validate" buf1Abi buf1Dom utf8ValidatePost := by
  refine ⟨utf8Validate, ?_, rfl, fun _ h => h, ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : buf1Abi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + buf1Abi.scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwf := NativeAbi.wellFormed_of_guardDom hdom'
  have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, buf1Abi, NativeAbi.ofArgs] at hwf; omega
  have hsum : (ins.toList.map List.length).sum ≤ 2 ^ 40 := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [buf1Abi, NativeAbi.ofArgs, maxNativeArenaBytes] using hx
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hscrNil : scrBufs = [] := List.eq_nil_of_length_eq_zero (by
    simpa [buf1Abi, NativeAbi.ofArgs] using hscrLen)
  rcases hcons : inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · rw [hcons] at hinLen; simp at hinLen; omega
  · have hb0 : b0 = ins[0] := by
      have := hinEq 0 (by omega)
      simpa [hcons] using this
    have hl0 : b0.length ≤ 2 ^ 40 := by
      have hp := head_len_le_sum (xs := ins.toList) (by simpa using hins1)
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hm' := arena_single_buf rfl hscrNil (hcons ▸ hm)
    have hlen_bv : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only [dataKernelsUnit, buf1Abi, NativeAbi.ofArgs, List.toList_toArray,
      nativeArgs, evalNativeArg, List.getElem?_cons_zero]
    refine utf8Validate_wp dataKernelsEnv _ m _ _
      ⟨b0, arenaMem inRest, hm', hlen_bv, by omega, ?_⟩
    rw [hb0]
    subst hscrNil
    refine ⟨#[], ArenaReadsOuts.empty, hins1, rfl, ?_, rfl⟩
    rw [← utf8ValidSpec_iff_utf8Valid]
    cases utf8ValidSpec ins[0] <;> decide

end

@[expose] public section

/-- Arch-free verified `NativeProc` for `memchr_swar`. -/
def memchrProc (needle : UInt8) : NativeProc where
  unit := dataKernelsUnit
  fn   := "memchr_swar"
  abi  := memchrAbi needle
  dom  := memchrDom needle
  post := memchrPost needle
  spec := memchr_callSpec needle

/-- Arch-free verified `NativeProc` for dual-arch `popcnt_buf`. -/
def popcntBufProc : NativeProc where
  unit := dataKernelsUnit
  fn   := "popcnt_buf"
  abi  := buf1Abi
  dom  := buf1Dom
  post := popcntBufPost
  spec := popcntBuf_callSpec

/-- Arch-free verified `NativeProc` for hardware-`popcnt` `popcnt_buf_hw`. -/
def popcntBufHwProc : NativeProc where
  unit := popcntHwUnit
  fn   := "popcnt_buf_hw"
  abi  := buf1Abi
  dom  := buf1Dom
  post := popcntBufPost
  spec := popcntBufHw_callSpec

/-- Arch-free verified `NativeProc` for RFC 3629 `utf8_validate`. -/
def utf8ValidateProc : NativeProc where
  unit := dataKernelsUnit
  fn   := "utf8_validate"
  abi  := buf1Abi
  dom  := buf1Dom
  post := utf8ValidatePost
  spec := utf8Validate_callSpec

/-! ## 4. Dual-Architecture (`x86-64` & `AArch64`) `Realization byteSem` Bundle -/

/-- Dual-architecture host-free `byteSem` certificate bundle pairing an `x86-64` realization
(`x64Sem.arch = .x86_64`) and an `AArch64` realization (`arm64Sem.arch = .aarch64`) of
`dataKernelsUnit` (`memchr_swar`, `popcnt_buf`, `utf8_validate`). -/
structure DualArchDataKernelsCert (x64Sem arm64Sem : NativeSem) where
  hx64Arch   : x64Sem.arch = .x86_64
  harm64Arch : arm64Sem.arch = .aarch64
  x64Real    : Realization x64Sem dataKernelsUnit
  arm64Real  : Realization arm64Sem dataKernelsUnit
  hx64Memchr : "memchr_swar" ∈ x64Real.exports
  hx64Popcnt : "popcnt_buf" ∈ x64Real.exports
  hx64Utf8   : "utf8_validate" ∈ x64Real.exports
  harmMemchr : "memchr_swar" ∈ arm64Real.exports
  harmPopcnt : "popcnt_buf" ∈ arm64Real.exports
  harmUtf8   : "utf8_validate" ∈ arm64Real.exports

end

public section

namespace DualArchDataKernelsCert

/-- Dual-arch `CodeImage.Spec` for `memchr_swar` on both x86-64 and AArch64. -/
theorem memchr_dual_spec {x64Sem arm64Sem : NativeSem}
    (C : DualArchDataKernelsCert x64Sem arm64Sem) (needle : UInt8) :
    C.x64Real.image.Spec x64Sem (memchrDom needle) "memchr_swar"
      (memchrAbi needle) (memchrPost needle) ∧
    C.arm64Real.image.Spec arm64Sem (memchrDom needle) "memchr_swar"
      (memchrAbi needle) (memchrPost needle) :=
  ⟨C.x64Real.lift C.hx64Memchr (memchr_callSpec needle),
   C.arm64Real.lift C.harmMemchr (memchr_callSpec needle)⟩

/-- Dual-arch `CodeImage.Spec` for `popcnt_buf` on both x86-64 and AArch64. -/
theorem popcnt_dual_spec {x64Sem arm64Sem : NativeSem}
    (C : DualArchDataKernelsCert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem buf1Dom "popcnt_buf" buf1Abi popcntBufPost ∧
    C.arm64Real.image.Spec arm64Sem buf1Dom "popcnt_buf" buf1Abi popcntBufPost :=
  ⟨C.x64Real.lift C.hx64Popcnt popcntBuf_callSpec,
   C.arm64Real.lift C.harmPopcnt popcntBuf_callSpec⟩

/-- Dual-arch `CodeImage.Spec` for `utf8_validate` on both x86-64 and AArch64. -/
theorem utf8_dual_spec {x64Sem arm64Sem : NativeSem}
    (C : DualArchDataKernelsCert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem buf1Dom "utf8_validate" buf1Abi utf8ValidatePost ∧
    C.arm64Real.image.Spec arm64Sem buf1Dom "utf8_validate" buf1Abi utf8ValidatePost :=
  ⟨C.x64Real.lift C.hx64Utf8 utf8Validate_callSpec,
   C.arm64Real.lift C.harmUtf8 utf8Validate_callSpec⟩

/-- Cross-architecture observation agreement for `memchr_swar`: every x86-64 `byteSem` run and
AArch64 `byteSem` run on `#[bs]` return the exact same index `memchrSpec bs needle`. -/
theorem memchr_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (C : DualArchDataKernelsCert x64Sem arm64Sem) (needle : UInt8)
    {bs : List UInt8} (hlen : bs.length ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "memchr_swar" (memchrAbi needle) #[bs] obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "memchr_swar" (memchrAbi needle) #[bs] obsA) :
    obsX = obsA ∧ obsX.rc = BitVec.ofNat 64 (memchrSpec bs needle) := by
  have hdom : (memchrProc needle).dom #[bs] = true := memchrDom_of_len needle hlen
  have hpX := NativeProc.post_of_returns
    (C.x64Real.returns (P := memchrProc needle) (ins := #[bs]) C.hx64Memchr hdom hrX)
  have hpA := NativeProc.post_of_returns
    (C.arm64Real.returns (P := memchrProc needle) (ins := #[bs]) C.harmMemchr hdom hrA)
  rcases hpX with ⟨_, hrcX, houtX⟩
  rcases hpA with ⟨_, hrcA, houtA⟩
  cases obsX; cases obsA
  simp only at hrcX houtX hrcA houtA
  subst hrcX; subst houtX; subst hrcA; subst houtA
  exact ⟨rfl, rfl⟩

/-- Cross-architecture observation agreement for `popcnt_buf`: every x86-64 `byteSem` run and
AArch64 `byteSem` run on `#[bs]` return the exact same bitcount `popcntBufSpec bs`. -/
theorem popcnt_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (C : DualArchDataKernelsCert x64Sem arm64Sem)
    {bs : List UInt8} (hlen : bs.length ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "popcnt_buf" buf1Abi #[bs] obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "popcnt_buf" buf1Abi #[bs] obsA) :
    obsX = obsA ∧ obsX.rc = BitVec.ofNat 64 (popcntBufSpec bs) := by
  have hdom : popcntBufProc.dom #[bs] = true := buf1Dom_of_len hlen
  have hpX := NativeProc.post_of_returns
    (C.x64Real.returns (P := popcntBufProc) (ins := #[bs]) C.hx64Popcnt hdom hrX)
  have hpA := NativeProc.post_of_returns
    (C.arm64Real.returns (P := popcntBufProc) (ins := #[bs]) C.harmPopcnt hdom hrA)
  rcases hpX with ⟨_, hrcX, houtX⟩
  rcases hpA with ⟨_, hrcA, houtA⟩
  cases obsX; cases obsA
  simp only at hrcX houtX hrcA houtA
  subst hrcX; subst houtX; subst hrcA; subst houtA
  exact ⟨rfl, rfl⟩

/-- Cross-architecture observation agreement for `utf8_validate`: every x86-64 `byteSem` run and
AArch64 `byteSem` run on `#[bs]` return the exact same RFC 3629 verdict (`1#64 ↔ Utf8Valid bs`). -/
theorem utf8_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (C : DualArchDataKernelsCert x64Sem arm64Sem)
    {bs : List UInt8} (hlen : bs.length ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "utf8_validate" buf1Abi #[bs] obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "utf8_validate" buf1Abi #[bs] obsA) :
    obsX = obsA ∧ (obsX.rc = 1#64 ↔ Utf8Valid bs) := by
  have hdom : utf8ValidateProc.dom #[bs] = true := buf1Dom_of_len hlen
  have hpX := NativeProc.post_of_returns
    (C.x64Real.returns (P := utf8ValidateProc) (ins := #[bs]) C.hx64Utf8 hdom hrX)
  have hpA := NativeProc.post_of_returns
    (C.arm64Real.returns (P := utf8ValidateProc) (ins := #[bs]) C.harmUtf8 hdom hrA)
  rcases hpX with ⟨_, hrcX, hiffX, houtX⟩
  rcases hpA with ⟨_, hrcA, _, houtA⟩
  have hiff : obsX.rc = 1#64 ↔ Utf8Valid bs := by simpa using hiffX
  cases obsX; cases obsA
  simp only at hrcX houtX hrcA houtA hiff ⊢
  rw [hrcX, hrcA, houtX, houtA]
  exact ⟨rfl, by rw [← hrcX]; exact hiff⟩

end DualArchDataKernelsCert

/-! ## 5. Strict `<= std3` Axiom Assertions -/

#assert_std3 memchrSpec_eq_findIdx
#assert_std3 memchrSpec_getElem
#assert_std3 memchrSpec_minimal
#assert_std3 memchrSpec_lt_iff
#assert_std3 popcntBufSpec_append
#assert_std3 popcntBufSpec_le
#assert_std3 utf8ValidSpec_iff_utf8Valid
#assert_std3 memchrSwar_wp
#assert_std3 popcntBuf_wp
#assert_std3 popcntBufHw_wp
#assert_std3 utf8Validate_wp
#assert_std3 dataKernelsModule_ok
#assert_std3 popcntHwModule_ok
#assert_std3 dataKernelsUnit
#assert_std3 popcntHwUnit
#assert_std3 dataKernelsInterpReal
#assert_std3 popcntHwInterpReal
#assert_std3 memchr_callSpec
#assert_std3 popcntBuf_callSpec
#assert_std3 popcntBufHw_callSpec
#assert_std3 utf8Validate_callSpec
#assert_std3 memchrProc
#assert_std3 popcntBufProc
#assert_std3 popcntBufHwProc
#assert_std3 utf8ValidateProc
#assert_std3 DualArchDataKernelsCert.memchr_dual_spec
#assert_std3 DualArchDataKernelsCert.popcnt_dual_spec
#assert_std3 DualArchDataKernelsCert.utf8_dual_spec
#assert_std3 DualArchDataKernelsCert.memchr_cross_arch_eq
#assert_std3 DualArchDataKernelsCert.popcnt_cross_arch_eq
#assert_std3 DualArchDataKernelsCert.utf8_cross_arch_eq

end

end LeanQbe.T.Examples.Crypto.DataKernels
