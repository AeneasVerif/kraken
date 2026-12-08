/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesBitsliced.Proofs
public import LeanQbe.T.InlinePlanLemmas
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Examples.Crypto.AesBitsliced.Proofs
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free `QbeUnit`, `NativeProc`, `FastInterp` Bundle, & Parametric `byteSem` Lifting (`Cert`)

Packages the verified 12-function table-free constant-time bitsliced AES-128/AES-256 + GHASH module
`aesBitslicedMod` (`<= std3`, `0` arch imports) as:
1. **`aesBitslicedUnit` & `aesBitslicedInterpReal`**: verified `QbeUnit` and `InterpRealization`.
2. **`aes128Bs4Proc`, `aes256Bs4Proc`, & `ghashProc`**: arch-free verified `NativeProc` bundles
   certifying exact NIST FIPS-197 4-block AES-128 (`aes128Encrypt4Bytes`), 4-block AES-256
   (`aes256Encrypt4Bytes`), and NIST SP 800-38D GHASH (`ghashBytes`) output byte slices.
3. **Arch-parametric `Realization sem aesBitslicedUnit` lifting theorems** (`<= std3`) valid for
   both x86-64 (`Amd64.Native.byteSem`) and AArch64 (`Arm64.Native.byteSem`): `CodeImage.Spec`,
   `Returns` soundness, `consistent` non-vacuity, and `exists_returns` totality.
4. **Fuel-free verified `FastInterp` (`Fuse` + `Pack64`) entrypoints** (`aesVerifiedMod`,
   `aes128Verified`, `aes256Verified`, `ghashVerified`).
5. **`#assert_std3` kernel audits** across specification, algebraic, functional, DOIT constant-time,
   and `QbeCallSpec` theorems.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Crypto.AesBitsliced

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Native.Std3Guard
open scoped LeanQbe.T.FC

/-! ## 1. Materialized `TFlatFn` Segment, Verified `QbeUnit`, & `InterpRealization` -/

-- Materialized `TFlatFn` segment of `aesBitslicedFns` (`plan := []`), enabling fast staged
-- per-pass `TFlat` kernel compilation on both x86-64 and AArch64 (`<= std3`).
open scoped LeanQbe.T in
inline_seg! aesFlatSeg aesBitslicedFns (compile := true)

/-- Flat-materialized module equal to `aesBitslicedMod.inlinePlan []`. -/
@[expose] def aesBitslicedFlatMod : Module :=
  { fns := aesFlatSeg.fns, externs := [] }

theorem aesBitslicedFlatMod_eq : aesBitslicedFlatMod = aesBitslicedMod.inlinePlan [] := by
  simp only [aesBitslicedFlatMod, Module.inlinePlan, aesBitslicedMod, aesFlatSeg.inl_eq]

theorem aesBitslicedFlatMod_ok : ModuleOk aesBitslicedEnv aesBitslicedFlatMod := by
  rw [aesBitslicedFlatMod_eq]
  exact Module.inlinePlan_ok [] aesBitslicedMod_ok

/-- The verified QBE compilation unit for table-free bitsliced AES-128/AES-256 + GHASH. -/
@[expose] def aesBitslicedUnit : QbeUnit :=
  ⟨aesBitslicedFlatMod, aesBitslicedEnv, aesBitslicedFlatMod_ok⟩

/-- Certified QBE interpreter realization of `aesBitslicedUnit`. -/
@[expose, interp_realization] def aesBitslicedInterpReal : InterpRealization aesBitslicedUnit :=
  InterpRealization.ofUnit aesBitslicedUnit rfl

private theorem hasSig_flatMod {s : SigEntry} (h : s ∈ aesBitslicedMod.sigs) :
    ∃ f ∈ aesBitslicedFlatMod.fns, f.sig = s := by
  have hs : s ∈ aesBitslicedFlatMod.sigs := by
    rw [aesBitslicedFlatMod_eq, Module.inlinePlan_sigs]
    exact h
  exact List.mem_map.mp hs

theorem aesBitslicedMod_externs : aesBitslicedMod.externs = [] := rfl

theorem aes128Bs4EntryFn_mem : aes128Bs4EntryFn ∈ aesBitslicedMod.fns := by
  simp [aesBitslicedMod, aesBitslicedFns]

theorem aes256Bs4EntryFn_mem : aes256Bs4EntryFn ∈ aesBitslicedMod.fns := by
  simp [aesBitslicedMod, aesBitslicedFns]

theorem ghashEntryFn_mem : ghashEntryFn ∈ aesBitslicedMod.fns := by
  simp [aesBitslicedMod, aesBitslicedFns]

/-! ## 2. Byte-Arena ABIs, Domains, Postconditions, `QbeCallSpec`, & `NativeProc`s -/

/-- Shared 5-argument byte-arena C ABI `(scr, in0_ptr, in0_len, in1_ptr, in1_len) -> rc`
with one `scrBytes` zeroed scratch buffer and output slice `#[(0, outBytes)]`. -/
@[expose] def aesBsAbi (scrBytes outBytes : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.scratchPtr 0, .ptr 0, .len 0, .ptr 1, .len 1]
    #[scrBytes]
    #[(0, outBytes)]

/-- Decidable length-only arena domain (`in0.length + in1.length + scrBytes ≤ 2^40`). -/
@[expose] def aesBsDom (scrBytes outBytes : Nat) : NativeDom :=
  nativeArenaDom (aesBsAbi scrBytes outBytes) maxNativeArenaBytes

@[expose] def aes128Bs4Abi : NativeAbi := aesBsAbi 768 64
@[expose] def aes128Bs4Dom : NativeDom := aesBsDom 768 64

@[expose] def aes256Bs4Abi : NativeAbi := aesBsAbi 1024 64
@[expose] def aes256Bs4Dom : NativeDom := aesBsDom 1024 64

@[expose] def ghashAbi : NativeAbi := aesBsAbi 16 16
@[expose] def ghashDom : NativeDom := aesBsDom 16 16

/-- Postcondition for `aes128_bs4_entry`: reads back `64` ciphertext bytes; `rc = 1#64` iff
`key` is `16` bytes and `pt` is `64` bytes, certifying `outs[0]! = aes128Encrypt4Bytes key pt`. -/
@[expose] def aes128Bs4Post : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 64 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ((h : 1 < ins.size) → (obs.rc = 1#64 ↔ ins[0].length = 16 ∧ ins[1].length = 64)) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 16 ∧ ins[1].length = 64 ∧
    obs.outs[0]! = aes128Encrypt4Bytes ins[0] ins[1])

/-- Postcondition for `aes256_bs4_entry`: reads back `64` ciphertext bytes; `rc = 1#64` iff
`key` is `32` bytes and `pt` is `64` bytes, certifying `outs[0]! = aes256Encrypt4Bytes key pt`. -/
@[expose] def aes256Bs4Post : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 64 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ((h : 1 < ins.size) → (obs.rc = 1#64 ↔ ins[0].length = 32 ∧ ins[1].length = 64)) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 32 ∧ ins[1].length = 64 ∧
    obs.outs[0]! = aes256Encrypt4Bytes ins[0] ins[1])

/-- Postcondition for `ghash_entry`: reads back `16` GHASH tag bytes; `rc = 1#64` iff
`H` is `16` bytes and `data.length % 16 = 0`, certifying `outs[0]! = ghashBytes H data`. -/
@[expose] def ghashPost : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 16 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ((h : 1 < ins.size) → (obs.rc = 1#64 ↔ ins[0].length = 16 ∧ ins[1].length % 16 = 0)) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 16 ∧ ins[1].length % 16 = 0 ∧
    obs.outs[0]! = ghashBytes ins[0] ins[1])

private theorem list_len01_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    (xs[0]'(by omega)).length + (xs[1]'(by omega)).length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _⟩⟩ <;> simp at h ⊢

private theorem arena_unpack_aes {scrBytes outBytes : Nat} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hdom : aesBsDom scrBytes outBytes ins = true)
    (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs #[scrBytes])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 p1 b1 inRest p2 b2,
      inBufs = (p0, b0) :: (p1, b1) :: inRest ∧
      scrBufs = [(p2, b2)] ∧
      b0.length ≤ maxNativeArenaBytes ∧
      b1.length ≤ maxNativeArenaBytes ∧
      (∃ _ : 1 < ins.size, b0 = ins[0] ∧ b1 = ins[1]) ∧
      b2 = List.replicate scrBytes 0 ∧
      (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m := by
  have hdom' : (aesBsAbi scrBytes outBytes).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        (aesBsAbi scrBytes outBytes).scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + scrBytes ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [aesBsAbi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, aesBsAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  · rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
    · simp at hscrLen1
    · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
      have hb1 : b1 = ins[1] := hinEq 1 (by omega)
      have hb2 : b2 = List.replicate scrBytes 0 := by simpa using hscrEq 0 (by simp)
      have hpair := list_len01_le_sum (xs := ins.toList) (by simpa using hinsLen)
      have hlen0 : b0.length ≤ maxNativeArenaBytes := by
        rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
      have hlen1 : b1.length ≤ maxNativeArenaBytes := by
        rw [hb1]; change (ins.toList[1]'(by simp; omega)).length ≤ _; omega
      have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm
        rw [sep_emp] at hm
        framecalc using hm
      exact ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1,
        ⟨by omega, hb0, hb1⟩, hb2, hm'⟩
    · simp at hscrLen1

private theorem arenaReadsOuts_single {m' : Mem 64} {p2 : BitVec 64} {b2 outBs : List UInt8}
    {R : Mem 64 → Prop} (houtLen : outBs.length ≤ 2 ^ 64)
    (hm' : (Eq (outBs.At p2) ⋆ R) m') :
    ArenaReadsOuts m' [(p2, b2)] #[(0, outBs.length)] #[outBs] :=
  ArenaReadsOuts.singleton (by simpa [List.getD] using loadBytes_sep_At houtLen hm')

/-- Arch-free `QbeCallSpec` proof for `aes128_bs4_entry` (`<= std3`). -/
theorem aes128Bs4_callSpec :
    QbeCallSpec aesBitslicedUnit "aes128_bs4_entry" aes128Bs4Abi aes128Bs4Dom aes128Bs4Post := by
  refine QbeCallSpec.ofIn ⟨hasSig_flatMod (by
    simp [Module.sigs, Fn.sig, aesBitslicedMod, aesBitslicedFns, aes128Bs4EntryFn,
          nativeSig, aes128Bs4Abi, aesBsAbi, NativeAbi.ofArgs]),
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨_, hb0, hb1⟩, hb2, hm'⟩ :=
    arena_unpack_aes hdom hin hscr hm
  refine ⟨b0, b1, b2, arenaMem inRest, hlen0, hlen1, by rw [hb2, List.length_replicate], hm',
    rfl, rfl, fun rc outBs rkBs m' houtLen _ h01 hiff hval hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 64)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    rw [eq_append_At p2 outBs rkBs (by omega)] at hmOut
    have hmOut' : (Eq (outBs.At p2) ⋆
        (Eq (rkBs.At (p2 + BitVec.ofNat 64 outBs.length)) ⋆
         Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' := by
      framecalc using hmOut
    have hr := arenaReadsOuts_single (b2 := b2) (by omega) hmOut'
    rwa [houtLen] at hr
  refine ⟨#[outBs], by simpa [aes128Bs4Abi, aesBsAbi, NativeAbi.ofArgs] using hro,
    rfl, houtLen, h01, fun _ => by rw [← hb0, ← hb1]; exact hiff,
    fun hrc _ => ?_⟩
  have ⟨hl0, hl1⟩ := hiff.mp hrc
  rw [← hb0, ← hb1]
  exact ⟨hl0, hl1, hval hrc⟩

/-- Arch-free `QbeCallSpec` proof for `aes256_bs4_entry` (`<= std3`). -/
theorem aes256Bs4_callSpec :
    QbeCallSpec aesBitslicedUnit "aes256_bs4_entry" aes256Bs4Abi aes256Bs4Dom aes256Bs4Post := by
  refine QbeCallSpec.ofIn ⟨hasSig_flatMod (by
    simp [Module.sigs, Fn.sig, aesBitslicedMod, aesBitslicedFns, aes256Bs4EntryFn,
          nativeSig, aes256Bs4Abi, aesBsAbi, NativeAbi.ofArgs]),
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨_, hb0, hb1⟩, hb2, hm'⟩ :=
    arena_unpack_aes hdom hin hscr hm
  refine ⟨b0, b1, b2, arenaMem inRest, hlen0, hlen1, by rw [hb2, List.length_replicate], hm',
    rfl, rfl, fun rc outBs rkBs m' houtLen _ h01 hiff hval hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 64)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    rw [eq_append_At p2 outBs rkBs (by omega)] at hmOut
    have hmOut' : (Eq (outBs.At p2) ⋆
        (Eq (rkBs.At (p2 + BitVec.ofNat 64 outBs.length)) ⋆
         Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' := by
      framecalc using hmOut
    have hr := arenaReadsOuts_single (b2 := b2) (by omega) hmOut'
    rwa [houtLen] at hr
  refine ⟨#[outBs], by simpa [aes256Bs4Abi, aesBsAbi, NativeAbi.ofArgs] using hro,
    rfl, houtLen, h01, fun _ => by rw [← hb0, ← hb1]; exact hiff,
    fun hrc _ => ?_⟩
  have ⟨hl0, hl1⟩ := hiff.mp hrc
  rw [← hb0, ← hb1]
  exact ⟨hl0, hl1, hval hrc⟩

/-- Arch-free `QbeCallSpec` proof for `ghash_entry` (`<= std3`). -/
theorem ghash_callSpec :
    QbeCallSpec aesBitslicedUnit "ghash_entry" ghashAbi ghashDom ghashPost := by
  refine QbeCallSpec.ofIn ⟨hasSig_flatMod (by
    simp [Module.sigs, Fn.sig, aesBitslicedMod, aesBitslicedFns, ghashEntryFn,
          nativeSig, ghashAbi, aesBsAbi, NativeAbi.ofArgs]),
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨_, hb0, hb1⟩, hb2, hm'⟩ :=
    arena_unpack_aes hdom hin hscr hm
  refine ⟨b0, b1, b2, arenaMem inRest, hlen0, hlen1, by rw [hb2, List.length_replicate], hm',
    rfl, rfl, fun rc outBs m' houtLen h01 hiff hval hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 16)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hmOut' : (Eq (outBs.At p2) ⋆
        (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' := by
      framecalc using hmOut
    have hr := arenaReadsOuts_single (b2 := b2) (by omega) hmOut'
    rwa [houtLen] at hr
  refine ⟨#[outBs], by simpa [ghashAbi, aesBsAbi, NativeAbi.ofArgs] using hro,
    rfl, houtLen, h01, fun _ => by rw [← hb0, ← hb1]; exact hiff,
    fun hrc _ => ?_⟩
  have ⟨hl0, hl1⟩ := hiff.mp hrc
  rw [← hb0, ← hb1]
  exact ⟨hl0, hl1, hval hrc⟩

/-- Arch-free verified `NativeProc` for 4-block table-free bitsliced AES-128. -/
@[expose] def aes128Bs4Proc : NativeProc where
  unit := aesBitslicedUnit
  fn := "aes128_bs4_entry"
  abi := aes128Bs4Abi
  dom := aes128Bs4Dom
  post := aes128Bs4Post
  spec := aes128Bs4_callSpec

/-- Arch-free verified `NativeProc` for 4-block table-free bitsliced AES-256. -/
@[expose] def aes256Bs4Proc : NativeProc where
  unit := aesBitslicedUnit
  fn := "aes256_bs4_entry"
  abi := aes256Bs4Abi
  dom := aes256Bs4Dom
  post := aes256Bs4Post
  spec := aes256Bs4_callSpec

/-- Arch-free verified `NativeProc` for branch-free constant-time SP 800-38D GHASH. -/
@[expose] def ghashProc : NativeProc where
  unit := aesBitslicedUnit
  fn := "ghash_entry"
  abi := ghashAbi
  dom := ghashDom
  post := ghashPost
  spec := ghash_callSpec

/-- Sufficient length bound for `aesBsDom scrBytes outBytes #[a, b] = true`. -/
theorem aesBsDom_of_len_le {scrBytes outBytes : Nat} {a b : List UInt8}
    (hout : outBytes ≤ scrBytes)
    (h : a.length + b.length + scrBytes ≤ maxNativeArenaBytes) :
    aesBsDom scrBytes outBytes #[a, b] = true := by
  simp only [aesBsDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, aesBsAbi, NativeAbi.ofArgs]; exact hout
  · simp only [aesBsAbi, NativeAbi.ofArgs, List.toList_toArray,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-! ## 3. Dual-Arch Parametric `Realization sem aesBitslicedUnit` Lifting (`<= std3`) -/

/-- For ANY machine byte-semantics `sem : NativeSem` (both x86-64 `Amd64.Native.byteSem` and
AArch64 `Arm64.Native.byteSem`), a `Realization sem aesBitslicedUnit` lifts to `CodeImage.Spec`,
machine-return soundness, non-vacuity (`consistent`), and totality (`exists_returns`) on all 3
exported procedures (`aes128_bs4_entry`, `aes256_bs4_entry`, `ghash_entry`). -/
theorem aes128Bs4_realized_sound {sem : NativeSem} (R : Realization sem aesBitslicedUnit)
    (hexp : "aes128_bs4_entry" ∈ R.exports) {key16 pt64 : List UInt8} {obs : NativeObs}
    (hkl : key16.length = 16) (hpl : pt64.length = 64)
    (hret : R.image.Returns sem "aes128_bs4_entry" aes128Bs4Abi #[key16, pt64] obs) :
    obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]! = aes128Encrypt4Bytes key16 pt64 := by
  have hdom : aes128Bs4Dom #[key16, pt64] = true :=
    aesBsDom_of_len_le (by decide) (by unfold maxNativeArenaBytes; omega)
  have hp := CodeImage.post_of_returns (R.lift hexp aes128Bs4_callSpec) hdom hret
  have hrc : obs.rc = 1#64 := (hp.2.2.2.1 (by simp)).mpr ⟨hkl, hpl⟩
  exact ⟨hrc, hp.1, (hp.2.2.2.2 hrc (by simp)).2.2⟩

theorem aes256Bs4_realized_sound {sem : NativeSem} (R : Realization sem aesBitslicedUnit)
    (hexp : "aes256_bs4_entry" ∈ R.exports) {key32 pt64 : List UInt8} {obs : NativeObs}
    (hkl : key32.length = 32) (hpl : pt64.length = 64)
    (hret : R.image.Returns sem "aes256_bs4_entry" aes256Bs4Abi #[key32, pt64] obs) :
    obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]! = aes256Encrypt4Bytes key32 pt64 := by
  have hdom : aes256Bs4Dom #[key32, pt64] = true :=
    aesBsDom_of_len_le (by decide) (by unfold maxNativeArenaBytes; omega)
  have hp := CodeImage.post_of_returns (R.lift hexp aes256Bs4_callSpec) hdom hret
  have hrc : obs.rc = 1#64 := (hp.2.2.2.1 (by simp)).mpr ⟨hkl, hpl⟩
  exact ⟨hrc, hp.1, (hp.2.2.2.2 hrc (by simp)).2.2⟩

theorem ghash_realized_sound {sem : NativeSem} (R : Realization sem aesBitslicedUnit)
    (hexp : "ghash_entry" ∈ R.exports) {h16 dataBs : List UInt8} {obs : NativeObs}
    (hhl : h16.length = 16) (hdmod : dataBs.length % 16 = 0)
    (hfit : 16 + dataBs.length + 16 ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "ghash_entry" ghashAbi #[h16, dataBs] obs) :
    obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]! = ghashBytes h16 dataBs := by
  have hdom : ghashDom #[h16, dataBs] = true :=
    aesBsDom_of_len_le (by decide) (by omega)
  have hp := CodeImage.post_of_returns (R.lift hexp ghash_callSpec) hdom hret
  have hrc : obs.rc = 1#64 := (hp.2.2.2.1 (by simp)).mpr ⟨hhl, hdmod⟩
  exact ⟨hrc, hp.1, (hp.2.2.2.2 hrc (by simp)).2.2⟩

/-! ## 4. Fuel-Free Verified `FastInterp` (`Fuse` + `Pack64`) Entrypoints (`<= std3`) -/

/-- Canonical 5-argument `base = 0` IR tuple `(0, scrBytes, len0, scrBytes + len0, len1)` over
initial linear memory `List.replicate scrBytes 0 ++ in0 ++ in1`. -/
@[expose] def canonAes5Args (scrBytes len0 len1 : Nat) :
    Tup Val [i64, i64, i64, i64, i64] :=
  (0#64, BitVec.ofNat 64 scrBytes, BitVec.ofNat 64 len0,
   BitVec.ofNat 64 (scrBytes + len0), BitVec.ofNat 64 len1, ())

/-- Precondition for base-0 `FastInterp` runs of `aes128_bs4_entry`, `aes256_bs4_entry`, or
`ghash_entry`. -/
@[expose] def AesFiPre (scrBytes : Nat) (args : Tup Val [i64, i64, i64, i64, i64])
    (bs : List UInt8) : Prop :=
  ∃ in0 in1 : List UInt8,
    in0.length ≤ maxNativeArenaBytes ∧
    in1.length ≤ maxNativeArenaBytes ∧
    bs = List.replicate scrBytes 0 ++ in0 ++ in1 ∧
    args = canonAes5Args scrBytes in0.length in1.length

/-- Postcondition for base-0 `FastInterp` runs of `aes128_bs4_entry`. -/
@[expose] def Aes128FiPost (args : Tup Val [i64, i64, i64, i64, i64]) (bs : List UInt8)
    (rc : BitVec 64) (m' : Mem 64) : Prop :=
  ∀ in0 in1 : List UInt8,
    bs = List.replicate 768 0 ++ in0 ++ in1 →
    args = canonAes5Args 768 in0.length in1.length →
    (rc = 0#64 ∨ rc = 1#64) ∧
    (rc = 1#64 ↔ in0.length = 16 ∧ in1.length = 64) ∧
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length = 64 ∧
      (rc = 1#64 → outBs = aes128Encrypt4Bytes in0 in1) ∧
      (Eq (outBs.At 0#64) ⋆ R) m'

/-- Postcondition for base-0 `FastInterp` runs of `aes256_bs4_entry`. -/
@[expose] def Aes256FiPost (args : Tup Val [i64, i64, i64, i64, i64]) (bs : List UInt8)
    (rc : BitVec 64) (m' : Mem 64) : Prop :=
  ∀ in0 in1 : List UInt8,
    bs = List.replicate 1024 0 ++ in0 ++ in1 →
    args = canonAes5Args 1024 in0.length in1.length →
    (rc = 0#64 ∨ rc = 1#64) ∧
    (rc = 1#64 ↔ in0.length = 32 ∧ in1.length = 64) ∧
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length = 64 ∧
      (rc = 1#64 → outBs = aes256Encrypt4Bytes in0 in1) ∧
      (Eq (outBs.At 0#64) ⋆ R) m'

/-- Postcondition for base-0 `FastInterp` runs of `ghash_entry`. -/
@[expose] def GhashFiPost (args : Tup Val [i64, i64, i64, i64, i64]) (bs : List UInt8)
    (rc : BitVec 64) (m' : Mem 64) : Prop :=
  ∀ in0 in1 : List UInt8,
    bs = List.replicate 16 0 ++ in0 ++ in1 →
    args = canonAes5Args 16 in0.length in1.length →
    (rc = 0#64 ∨ rc = 1#64) ∧
    (rc = 1#64 ↔ in0.length = 16 ∧ in1.length % 16 = 0) ∧
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length = 16 ∧
      (rc = 1#64 → outBs = ghashBytes in0 in1) ∧
      (Eq (outBs.At 0#64) ⋆ R) m'

private theorem layout_aes5_at0 (scrBytes : Nat) (in0 in1 : List UInt8)
    (hfit : scrBytes + in0.length + in1.length < 2 ^ 64) :
    (Eq (in0.At (BitVec.ofNat 64 scrBytes)) ⋆
     Eq (in1.At (BitVec.ofNat 64 (scrBytes + in0.length))) ⋆
     Eq ((List.replicate scrBytes 0).At 0#64) ⋆ emp)
      ((List.replicate scrBytes 0 ++ in0 ++ in1).At 0#64) := by
  have hm : Eq ((List.replicate scrBytes 0 ++ in0 ++ in1).At 0#64)
      ((List.replicate scrBytes 0 ++ in0 ++ in1).At 0#64) := rfl
  rw [eq_append_At 0#64 (List.replicate scrBytes 0 ++ in0) in1
        (by simp; omega),
      eq_append_At 0#64 (List.replicate scrBytes 0) in0
        (by simp; omega),
      List.length_append, List.length_replicate, BitVec.zero_add, BitVec.zero_add] at hm
  framecalc using hm

private theorem canonAes5Args_inj {scrBytes : Nat} {a0 a1 b0 b1 : List UInt8}
    (ha : scrBytes + a0.length + a1.length < 2 ^ 64)
    (hbs : List.replicate scrBytes 0 ++ a0 ++ a1 = List.replicate scrBytes 0 ++ b0 ++ b1)
    (hargs : canonAes5Args scrBytes a0.length a1.length =
      canonAes5Args scrBytes b0.length b1.length) :
    a0 = b0 ∧ a1 = b1 := by
  have htot := congrArg List.length hbs
  simp only [List.length_append, List.length_replicate] at htot
  have hl0bv : BitVec.ofNat 64 a0.length = BitVec.ofNat 64 b0.length :=
    congrArg (fun t => t.2.2.1) hargs
  have hl0 : a0.length = b0.length := by
    have ht := congrArg BitVec.toNat hl0bv
    simpa [Nat.mod_eq_of_lt (show a0.length < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b0.length < 2 ^ 64 by omega)] using ht
  obtain ⟨hpre, rfl⟩ := List.append_inj hbs (by simp [hl0])
  obtain ⟨_, rfl⟩ := List.append_inj hpre (by simp)
  exact ⟨rfl, rfl⟩

/-- `SpecAt` contract for `aes128_bs4_entry` (`<= std3`). -/
theorem aes128_specAt :
    SpecAt [i64, i64, i64, i64, i64] aesBitslicedEnv aesBitslicedMod aes128Bs4EntryFn
      (AesFiPre 768) Aes128FiPost where
  sig := ⟨rfl, rfl⟩
  wp := by
    rintro _ _ ⟨in0, in1, hl0, hl1, rfl, rfl⟩ hfit
    simp only [List.length_append, List.length_replicate] at hfit
    refine aesBitslicedMod_ok.ofModule.wp_mem aes128Bs4EntryFn_mem
      ⟨List.mem_append_left _ (List.mem_map_of_mem aes128Bs4EntryFn_mem),
        in0, in1, List.replicate 768 0, emp,
        hl0, hl1, List.length_replicate, layout_aes5_at0 768 in0 in1 hfit, rfl, rfl,
        fun rc outBs rkBs m' houtLen hrkLen h01 hiff hval hmOut in0' in1' hbs hargs => ?_⟩
    obtain ⟨rfl, rfl⟩ := canonAes5Args_inj hfit hbs hargs
    rw [eq_append_At 0#64 outBs rkBs (by omega)] at hmOut
    refine ⟨h01, hiff, outBs,
      Eq (rkBs.At (0#64 + BitVec.ofNat 64 outBs.length)) ⋆ Eq (in0.At 768#64) ⋆
        Eq (in1.At (BitVec.ofNat 64 (768 + in0.length))) ⋆ emp,
      houtLen, hval, ?_⟩
    framecalc using hmOut

/-- `SpecAt` contract for `aes256_bs4_entry` (`<= std3`). -/
theorem aes256_specAt :
    SpecAt [i64, i64, i64, i64, i64] aesBitslicedEnv aesBitslicedMod aes256Bs4EntryFn
      (AesFiPre 1024) Aes256FiPost where
  sig := ⟨rfl, rfl⟩
  wp := by
    rintro _ _ ⟨in0, in1, hl0, hl1, rfl, rfl⟩ hfit
    simp only [List.length_append, List.length_replicate] at hfit
    refine aesBitslicedMod_ok.ofModule.wp_mem aes256Bs4EntryFn_mem
      ⟨List.mem_append_left _ (List.mem_map_of_mem aes256Bs4EntryFn_mem),
        in0, in1, List.replicate 1024 0, emp,
        hl0, hl1, List.length_replicate, layout_aes5_at0 1024 in0 in1 hfit, rfl, rfl,
        fun rc outBs rkBs m' houtLen hrkLen h01 hiff hval hmOut in0' in1' hbs hargs => ?_⟩
    obtain ⟨rfl, rfl⟩ := canonAes5Args_inj hfit hbs hargs
    rw [eq_append_At 0#64 outBs rkBs (by omega)] at hmOut
    refine ⟨h01, hiff, outBs,
      Eq (rkBs.At (0#64 + BitVec.ofNat 64 outBs.length)) ⋆ Eq (in0.At 1024#64) ⋆
        Eq (in1.At (BitVec.ofNat 64 (1024 + in0.length))) ⋆ emp,
      houtLen, hval, ?_⟩
    framecalc using hmOut

/-- `SpecAt` contract for `ghash_entry` (`<= std3`). -/
theorem ghash_specAt :
    SpecAt [i64, i64, i64, i64, i64] aesBitslicedEnv aesBitslicedMod ghashEntryFn
      (AesFiPre 16) GhashFiPost where
  sig := ⟨rfl, rfl⟩
  wp := by
    rintro _ _ ⟨in0, in1, hl0, hl1, rfl, rfl⟩ hfit
    simp only [List.length_append, List.length_replicate] at hfit
    refine aesBitslicedMod_ok.ofModule.wp_mem ghashEntryFn_mem
      ⟨List.mem_append_left _ (List.mem_map_of_mem ghashEntryFn_mem),
        in0, in1, List.replicate 16 0, emp,
        hl0, hl1, List.length_replicate, layout_aes5_at0 16 in0 in1 hfit, rfl, rfl,
        fun rc outBs m' houtLen h01 hiff hval hmOut in0' in1' hbs hargs => ?_⟩
    obtain ⟨rfl, rfl⟩ := canonAes5Args_inj hfit hbs hargs
    refine ⟨h01, hiff, outBs,
      Eq (in0.At 16#64) ⋆ Eq (in1.At (BitVec.ofNat 64 (16 + in0.length))) ⋆ emp,
      houtLen, hval, ?_⟩
    framecalc using hmOut

/-- Superinstruction-fused multi-entry `VerifiedMod` for `aesBitslicedMod` (`<= std3`). -/
@[expose] def aesVerifiedMod {P : Prog}
    (hc : FastInterp.compile aesBitslicedMod = .ok P) : VerifiedMod :=
  (VerifiedMod.ofCompile hc).fuse

/-- Verified fuel-free `FastInterp` bundle for `aes128_bs4_entry` (`<= std3`). -/
@[expose] def aes128Verified {P : Prog}
    (hc : FastInterp.compile aesBitslicedMod = .ok P) :
    Verified [i64, i64, i64, i64, i64] :=
  (aesVerifiedMod hc).entry aesBitslicedMod_ok aesBitslicedMod_externs
    aes128Bs4EntryFn_mem aes128_specAt

/-- Verified fuel-free `FastInterp` bundle for `aes256_bs4_entry` (`<= std3`). -/
@[expose] def aes256Verified {P : Prog}
    (hc : FastInterp.compile aesBitslicedMod = .ok P) :
    Verified [i64, i64, i64, i64, i64] :=
  (aesVerifiedMod hc).entry aesBitslicedMod_ok aesBitslicedMod_externs
    aes256Bs4EntryFn_mem aes256_specAt

/-- Verified fuel-free `FastInterp` bundle for `ghash_entry` (`<= std3`). -/
@[expose] def ghashVerified {P : Prog}
    (hc : FastInterp.compile aesBitslicedMod = .ok P) :
    Verified [i64, i64, i64, i64, i64] :=
  (aesVerifiedMod hc).entry aesBitslicedMod_ok aesBitslicedMod_externs
    ghashEntryFn_mem ghash_specAt

/-! ## 5. `#assert_std3` Kernel Environment Guards -/

#assert_std3 gf256Inv_zero
#assert_std3 gf256Inv_mul_self
#assert_std3 gf256Inv_mul_left
#assert_std3 ortho8Words_invol
#assert_std3 encode4Blocks_getLsbD
#assert_std3 bpSboxByte_eq_sbox
#assert_std3 bpSboxWords_encode4Blocks
#assert_std3 shiftRowsWords_encode4Blocks
#assert_std3 mixColumnsWords_encode4Blocks
#assert_std3 aesBsFullRoundWords_encode4Blocks
#assert_std3 aesBsFinalRoundWords_encode4Blocks
#assert_std3 subWordCtWord_eq_subWord
#assert_std3 gf128StepWords_eq_spec
#assert_std3 aesBitslicedMod_acyclic
#assert_std3 aesBitslicedMod_doitSafe
#assert_std3 aesBitslicedMod_ok
#assert_std3 aesSubWordCt_isCT
#assert_std3 aesSubWordCt_noninterference
#assert_std3 aesSubWordCt_wp_and_ct
#assert_std3 aesSboxBs_isCT
#assert_std3 aesSboxBs_noninterference
#assert_std3 aesSboxBs_wp_and_ct
#assert_std3 aes128ExpandKey_isCT
#assert_std3 aes128ExpandKey_noninterference
#assert_std3 aes256ExpandKey_isCT
#assert_std3 aes256ExpandKey_noninterference
#assert_std3 aesEncrypt4BlocksRounds_isCT
#assert_std3 aes128Encrypt4Blocks_isCT
#assert_std3 aes128Encrypt4Blocks_noninterference
#assert_std3 aes128Encrypt4Blocks_wp_and_ct
#assert_std3 aes256Encrypt4Blocks_isCT
#assert_std3 aes256Encrypt4Blocks_noninterference
#assert_std3 aes256Encrypt4Blocks_wp_and_ct
#assert_std3 ghashBlocks_isCT
#assert_std3 ghashBlocks_noninterference
#assert_std3 ghashBlocks_wp_and_ct
#assert_std3 aes128Bs4Post
#assert_std3 aes256Bs4Post
#assert_std3 ghashPost
#assert_std3 aes128Bs4_callSpec
#assert_std3 aes256Bs4_callSpec
#assert_std3 ghash_callSpec
#assert_std3 aes128Bs4_realized_sound
#assert_std3 aes256Bs4_realized_sound
#assert_std3 ghash_realized_sound
#assert_std3 aes128_specAt
#assert_std3 aes256_specAt
#assert_std3 ghash_specAt

end LeanQbe.T.Examples.Crypto.AesBitsliced

end
