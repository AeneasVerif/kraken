module

public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Proofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas

/-!
# NIST P-256 ECC Portable `QbeUnit`, `NativeProc`, & `DualArchP256EccCert`

Arch-free (`0` `Amd64`/`Arm64` imports, `<= std3`, `0` `sorry`) packaging of the verified
13-function constant-time NIST P-256 ECC module `p256EccMod`:
1. **`p256EccUnit` & `p256EccInterpReal`**: verified `QbeUnit` and `InterpRealization`.
2. **`p256ScalarmultProc` (`p256Scalarmult_callSpec`)**: arch-free `NativeProc` for
   `p256_scalarmult_bytes` reading `(scalar32, point64)` with a 768-byte scratch buffer and
   reading back the 64-byte canonical affine output `#[(0, 64)]`.
3. **Arch-parametric `Realization sem p256EccUnit` lifts & `DualArchP256EccCert`**:
   closed `CodeImage.Spec`, non-vacuity, totality, exact determinism, and byte-for-byte
   cross-architecture agreement (`obsX = obsA`) between x86-64 and AArch64 `byteSem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.P256Ecc

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native

/-! ## 1. Verified `QbeUnit` & `InterpRealization` -/

@[expose] public section

/-- Verified 13-function QBE unit for constant-time NIST P-256 ECC. -/
def p256EccUnit : QbeUnit :=
  ⟨p256EccMod, p256EccEnv, p256EccMod_ok⟩

/-- Certified interpreter realization of `p256EccUnit`. -/
@[interp_realization] def p256EccInterpReal : InterpRealization p256EccUnit :=
  InterpRealization.ofUnit p256EccUnit rfl

/-! ## 2. Arch-Free `NativeProc` & `QbeCallSpec` (`p256ScalarmultProc`) -/

/-- 6-argument C ABI `(pscalar, slen, ppt, plen, pout, olen) -> rc` with one 768-byte zeroed
scratch buffer (`64` B affine output + `704` B workspace) and 64-byte output readback. -/
def p256ScalarmultAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
    #[768] #[(0, 64)]

/-- Decidable length-only arena domain (`slen + plen + 768 ≤ 2^40`). -/
def p256ScalarmultDom : NativeDom :=
  nativeArenaDom p256ScalarmultAbi maxNativeArenaBytes

/-- Exact NIST P-256 functional postcondition for `p256_scalarmult_bytes`. -/
def p256ScalarmultPost : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 64 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ((h : 1 < ins.size) →
    (obs.rc = 1#64 ↔
      ins[0].length = 32 ∧ ins[1].length = 64 ∧
      littleEndian (ins[1].take 32) < p256 ∧ littleEndian (ins[1].drop 32) < p256)) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 32 ∧ ins[1].length = 64 ∧
    littleEndian (ins[1].take 32) < p256 ∧ littleEndian (ins[1].drop 32) < p256 ∧
    obs.outs = #[p256ScalarMulBytes ins[0] ins[1]]) ∧
  (obs.rc = 0#64 → obs.outs = #[List.replicate 64 0])

/-- Arch-free dual-architecture certificate pairing an x86-64 `byteSem` realization and an
AArch64 `byteSem` realization of `p256EccUnit`. -/
structure DualArchP256EccCert (x64Sem arm64Sem : NativeSem) where
  hx64Arch : x64Sem.arch = .x86_64
  harm64Arch : arm64Sem.arch = .aarch64
  x64Real : Realization x64Sem p256EccUnit
  arm64Real : Realization arm64Sem p256EccUnit
  hx64Bytes : "p256_scalarmult_bytes" ∈ x64Real.exports
  harm64Bytes : "p256_scalarmult_bytes" ∈ arm64Real.exports

end

public section

theorem p256EccMod_externs : p256EccMod.externs = [] := rfl

theorem p256ScalarmultFn_mem : p256ScalarmultFn ∈ p256EccMod.fns := by
  simp [p256EccMod]

theorem p256ScalarmultBytesFn_mem : p256ScalarmultBytesFn ∈ p256EccMod.fns := by
  simp [p256EccMod]

private theorem len01_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem p256Ecc_arena_unpack {ins : NativeInputs}
    (hdom : p256ScalarmultDom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[768])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 p1 b1 inRest p2 b2,
      inBufs = (p0, b0) :: (p1, b1) :: inRest ∧
      scrBufs = [(p2, b2)] ∧
      b0.length ≤ maxNativeArenaBytes ∧ b1.length ≤ maxNativeArenaBytes ∧
      (∃ h : 1 < ins.size, b0 = ins[0] ∧ b1 = ins[1]) ∧
      b2 = List.replicate 768 0 ∧
      (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m := by
  have hdom' : p256ScalarmultAbi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        p256ScalarmultAbi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + 768 ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [p256ScalarmultAbi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, p256ScalarmultAbi, NativeAbi.ofArgs] at hwfAbi; omega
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
      have hb2 : b2 = List.replicate 768 0 := hscrEq 0 (by simp)
      have htl : 2 ≤ ins.toList.length := by simpa using hinsLen
      have hpair : (ins.toList[0]'(by omega)).length + (ins.toList[1]'(by omega)).length ≤
          (ins.toList.map List.length).sum :=
        len01_le_sum (xs := ins.toList) htl
      have hlen0 : b0.length ≤ maxNativeArenaBytes := by
        rw [hb0]; change (ins.toList[0]'(by omega)).length ≤ _; omega
      have hlen1 : b1.length ≤ maxNativeArenaBytes := by
        rw [hb1]; change (ins.toList[1]'(by omega)).length ≤ _; omega
      have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm; rw [sep_emp] at hm; exact sep_ac hm
      exact ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1,
        ⟨by omega, hb0, hb1⟩, hb2, hm'⟩
    · simp at hscrLen1

private theorem arenaReadsOuts_prefix64 {m' : Mem 64} {p2 : BitVec 64} {b2 outBs : List UInt8}
    {R : Mem 64 → Prop} (hlen : outBs.length = 768) (hm' : (Eq (outBs.At p2) ⋆ R) m') :
    ArenaReadsOuts m' [(p2, b2)] #[(0, 64)] #[outBs.take 64] := by
  have h1 : (outBs.take 64).length = 64 := List.length_take_of_le (by omega)
  have h2 : (outBs.drop 64).length = 704 := by rw [List.length_drop, hlen]
  have hsplit : Eq (outBs.At p2) =
      (Eq ((outBs.take 64).At p2) ⋆ Eq ((outBs.drop 64).At (p2 + 64#64))) := by
    conv => lhs; rw [← List.take_append_drop 64 outBs]
    rw [Mem.At_append_sep (outBs.take 64) (outBs.drop 64) p2 (by rw [h1, h2]; decide), h1]
  rw [hsplit] at hm'
  have hmPref : (Eq ((outBs.take 64).At p2) ⋆ (Eq ((outBs.drop 64).At (p2 + 64#64)) ⋆ R)) m' :=
    sep_ac hm'
  have hr : ArenaReadsOuts m' [(p2, b2)] #[(0, (outBs.take 64).length)] #[outBs.take 64] :=
    ArenaReadsOuts.singleton (by
      simpa [List.getD] using loadBytes_sep_At (by rw [h1]; decide) hmPref)
  rwa [h1] at hr

/-- Arch-free `QbeCallSpec` contract for `p256_scalarmult_bytes`. -/
theorem p256Scalarmult_callSpec :
    QbeCallSpec p256EccUnit "p256_scalarmult_bytes"
      p256ScalarmultAbi p256ScalarmultDom p256ScalarmultPost := by
  refine ⟨p256ScalarmultBytesFn.body,
    by simp [p256EccUnit, p256EccMod, p256ScalarmultBytesFn,
      nativeSig, p256ScalarmultAbi, NativeAbi.ofArgs],
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨hinsLen, hb0, hb1⟩, hb2, hm'⟩ :=
    p256Ecc_arena_unpack hdom hin hscr hm
  have hb2Len : b2.length = 768 := by rw [hb2, List.length_replicate]
  have hlen2 : b2.length ≤ maxNativeArenaBytes := by
    rw [hb2Len]; unfold maxNativeArenaBytes; decide
  refine p256ScalarmultBytes_correct p256EccEnv (fun _ _ _ _ h => h) _ m _ _
    ⟨b0, b1, b2, arenaMem inRest, hlen0, hlen1, hlen2, hm', rfl, rfl, rfl,
      fun rc outBs m' houtLen h01 hiff hval hzero hmOut => ?_⟩
  have hout768 : outBs.length = 768 := houtLen.trans hb2Len
  have htake64 : (outBs.take 64).length = 64 := List.length_take_of_le (by omega)
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 64)] #[outBs.take 64] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hmOut' :
        (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' := sep_ac hmOut
    exact arenaReadsOuts_prefix64 hout768 hmOut'
  refine ⟨#[outBs.take 64], by simpa [p256ScalarmultAbi, NativeAbi.ofArgs] using hro,
    rfl, htake64, h01,
    fun _ => by
      rw [← hb0, ← hb1]
      exact ⟨fun hrc => let ⟨h0, h1, _, hx, hy⟩ := hiff.mp hrc; ⟨h0, h1, hx, hy⟩,
        fun ⟨h0, h1, hx, hy⟩ => hiff.mpr ⟨h0, h1, hb2Len, hx, hy⟩⟩,
    fun hrc _ => by
      have ⟨hl0, hl1, _, hx, hy⟩ := hiff.mp hrc
      rw [← hb0, ← hb1, hval hrc]
      exact ⟨hl0, hl1, hx, hy, rfl⟩,
    fun hrc0 => by
      rw [hzero hrc0, hb2]
      have : (List.replicate 768 (0 : UInt8)).take 64 = List.replicate 64 0 := by
        rw [List.take_replicate]; rfl
      rw [this]⟩

end

@[expose] public section

/-- Arch-free verified `NativeProc` for NIST P-256 `p256_scalarmult_bytes`. -/
def p256ScalarmultProc : NativeProc where
  unit := p256EccUnit
  fn := "p256_scalarmult_bytes"
  abi := p256ScalarmultAbi
  dom := p256ScalarmultDom
  post := p256ScalarmultPost
  spec := p256Scalarmult_callSpec

end

public section

/-- Sufficient length bound for `p256ScalarmultDom #[s, pt] = true`. -/
theorem p256ScalarmultDom_of_len_le {s pt : List UInt8}
    (h : s.length + pt.length + 768 ≤ maxNativeArenaBytes) :
    p256ScalarmultDom #[s, pt] = true := by
  simp only [p256ScalarmultDom, nativeArenaDom, NativeAbi.guardDom,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed,
    p256ScalarmultAbi, NativeAbi.ofArgs], ?_⟩
  simp only [p256ScalarmultAbi, NativeAbi.ofArgs, List.toList_toArray,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- Any 32-byte scalar and 64-byte point satisfy `p256ScalarmultDom #[s, pt] = true`. -/
theorem p256ScalarmultDom_of_len32_64 {s pt : List UInt8}
    (hs : s.length = 32) (hpt : pt.length = 64) :
    p256ScalarmultDom #[s, pt] = true :=
  p256ScalarmultDom_of_len_le (by rw [hs, hpt]; unfold maxNativeArenaBytes; decide)

/-! ## 3. Arch-Parametric Realization Lifts & `DualArchP256EccCert` Cross-Arch Agreement -/

/-- Lift any realization `R : Realization sem p256EccUnit` exporting `"p256_scalarmult_bytes"`
to a closed machine-level `CodeImage.Spec` contract. -/
theorem p256Ecc_spec_of_realization {sem : NativeSem}
    (R : Realization sem p256EccUnit) (hmem : "p256_scalarmult_bytes" ∈ R.exports) :
    R.image.Spec sem p256ScalarmultDom "p256_scalarmult_bytes"
      p256ScalarmultAbi p256ScalarmultPost :=
  R.lift hmem p256Scalarmult_callSpec

/-- Non-vacuity / consistency of `p256_scalarmult_bytes` for any realization `R`. -/
theorem p256Ecc_consistent_of_realization {sem : NativeSem}
    (R : Realization sem p256EccUnit) (hmem : "p256_scalarmult_bytes" ∈ R.exports)
    {s pt : List UInt8} (hs : s.length = 32) (hpt : pt.length = 64) :
    ¬ QbeCallSpec p256EccUnit "p256_scalarmult_bytes"
        p256ScalarmultAbi p256ScalarmultDom (fun _ _ => False) :=
  R.consistent (P := p256ScalarmultProc) (ins := #[s, pt]) hmem
    (p256ScalarmultDom_of_len32_64 hs hpt)

/-- Exact NIST P-256 determinism for every machine-semantics return `obs` on canonical inputs. -/
theorem p256Ecc_returns_eq_spec {sem : NativeSem}
    (R : Realization sem p256EccUnit) (hmem : "p256_scalarmult_bytes" ∈ R.exports)
    {s pt : List UInt8} {obs : NativeObs}
    (hs : s.length = 32) (hpt : pt.length = 64)
    (hx : littleEndian (pt.take 32) < p256) (hy : littleEndian (pt.drop 32) < p256)
    (hr : R.image.Returns sem "p256_scalarmult_bytes" p256ScalarmultAbi #[s, pt] obs) :
    obs.rc = 1#64 ∧ obs.outs = #[p256ScalarMulBytes s pt] := by
  have hret : p256ScalarmultProc.Returns #[s, pt] obs :=
    R.returns (P := p256ScalarmultProc) hmem (p256ScalarmultDom_of_len32_64 hs hpt) hr
  obtain ⟨_, _, _, hiff, hval, _⟩ := NativeProc.post_of_returns hret
  have hsz : 1 < (#[s, pt] : NativeInputs).size := by simp
  have hrc : obs.rc = 1#64 := (hiff hsz).mpr ⟨hs, hpt, hx, hy⟩
  exact ⟨hrc, (hval hrc hsz).2.2.2.2⟩

/-- Machine-level totality: on every canonical `(scalar32, point64)`, `R.image` terminates with
`obs.rc = 1#64` and `obs.outs = #[p256ScalarMulBytes s pt]`. -/
theorem p256Ecc_exists_returns_of_realization {sem : NativeSem}
    (R : Realization sem p256EccUnit) (hmem : "p256_scalarmult_bytes" ∈ R.exports)
    (s pt : List UInt8) (hs : s.length = 32) (hpt : pt.length = 64)
    (hx : littleEndian (pt.take 32) < p256) (hy : littleEndian (pt.drop 32) < p256) :
    ∃ obs, R.image.Returns sem "p256_scalarmult_bytes" p256ScalarmultAbi #[s, pt] obs ∧
      p256ScalarmultProc.Returns #[s, pt] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[p256ScalarMulBytes s pt] := by
  obtain ⟨obs, hret, hpRet, _⟩ :=
    R.exists_returns (P := p256ScalarmultProc) (ins := #[s, pt]) hmem
      (p256ScalarmultDom_of_len32_64 hs hpt)
  obtain ⟨hrc, houts⟩ := p256Ecc_returns_eq_spec R hmem hs hpt hx hy hret
  exact ⟨obs, hret, hpRet, hrc, houts⟩

/-- Simultaneous x86-64 and AArch64 `CodeImage.Spec` from `DualArchP256EccCert`. -/
theorem DualArchP256EccCert.dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256EccCert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p256ScalarmultDom "p256_scalarmult_bytes"
      p256ScalarmultAbi p256ScalarmultPost ∧
    c.arm64Real.image.Spec arm64Sem p256ScalarmultDom "p256_scalarmult_bytes"
      p256ScalarmultAbi p256ScalarmultPost :=
  ⟨p256Ecc_spec_of_realization c.x64Real c.hx64Bytes,
   p256Ecc_spec_of_realization c.arm64Real c.harm64Bytes⟩

/-- Byte-for-byte cross-architecture agreement (`obsX = obsA`) between x86-64 `byteSem` and
AArch64 `byteSem` on ALL inputs in `p256ScalarmultDom` (both accept and reject paths!). -/
theorem DualArchP256EccCert.cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256EccCert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p256ScalarmultDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p256_scalarmult_bytes" p256ScalarmultAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p256_scalarmult_bytes" p256ScalarmultAbi ins obsA) :
    obsX = obsA ∧ p256ScalarmultPost ins obsX := by
  have hpX := CodeImage.post_of_returns c.dual_spec.1 hdom hrX
  have hpA := CodeImage.post_of_returns c.dual_spec.2 hdom hrA
  have hins2 : 1 < ins.size := by
    have hwf := p256Scalarmult_callSpec.abi_wellFormed_of_dom hdom
    simp [NativeAbi.wellFormed, p256ScalarmultAbi, NativeAbi.ofArgs] at hwf; omega
  have ⟨_, _, hrcX, hiffX, hvalX, h0X⟩ := hpX
  have ⟨_, _, hrcA, hiffA, hvalA, h0A⟩ := hpA
  have hrcEq : obsX.rc = obsA.rc := by
    rcases hrcX with hx0 | hx1 <;> rcases hrcA with ha0 | ha1
    · rw [hx0, ha0]
    · exfalso; have := (hiffX hins2).mpr ((hiffA hins2).mp ha1)
      rw [hx0] at this; exact absurd this (by decide)
    · exfalso; have := (hiffA hins2).mpr ((hiffX hins2).mp hx1)
      rw [ha0] at this; exact absurd this (by decide)
    · rw [hx1, ha1]
  have houtsEq : obsX.outs = obsA.outs := by
    rcases hrcX with hx0 | hx1
    · rw [h0X hx0, h0A (hrcEq ▸ hx0)]
    · rw [(hvalX hx1 hins2).2.2.2.2, (hvalA (hrcEq ▸ hx1) hins2).2.2.2.2]
  rcases obsX with ⟨rc1, outs1⟩; rcases obsA with ⟨rc2, outs2⟩
  dsimp only at hrcEq houtsEq
  exact ⟨by rw [hrcEq, houtsEq], hpX⟩

end

end LeanQbe.T.Examples.FiatCrypto.P256Ecc
