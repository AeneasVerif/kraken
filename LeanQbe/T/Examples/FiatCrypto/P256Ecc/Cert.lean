module

public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Proofs
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# NIST P-256 ECC Portable `QbeUnit`, Closed `ModuleOkG ObsSem.ct`, `NativeProc`, & Dual-Arch Cert

Arch-free (`0` `Amd64`/`Arm64` imports, `<= std3`, `0` `sorry`) packaging of the verified
13-function constant-time NIST P-256 ECC module `p256EccMod`:
1. **`p256EccUnit` & `p256EccInterpReal`**: verified `QbeUnit` and `InterpRealization`.
2. **`p256ScalarmultProc` (`p256Scalarmult_callSpec`)**: arch-free `NativeProc` for
   `p256_scalarmult_bytes` reading `(scalar32, point64)` with a 768-byte scratch buffer and
   reading back the 64-byte canonical affine output `#[(0, 64)]`.
3. **Arch-parametric `Realization sem p256EccUnit` lifts & `DualArchP256EccCert`**:
   closed `CodeImage.Spec`, non-vacuity, totality, exact determinism, and byte-for-byte
   cross-architecture agreement (`obsX = obsA`) between x86-64 and AArch64 `byteSem`.
4. **Closed DOIT constant-time module soundness (`p256EccMod_ct_ok : ModuleOkG ObsSem.ct
   p256EccCtEnv p256EccMod`)**: discharges all 13/13 functions in `p256EccMod` (including aliased
   field kernels, `p256PointNeg_isCT`, `p256Scalarmult_isCT`, `p256ScalarmultBytes_isCT`, 2-run
   noninterference, and conjoined functional + CT correctness).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.FiatCrypto.P256Ecc

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.P256
open scoped LeanQbe.T.FC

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

public theorem p256EccMod_externs : p256EccMod.externs = [] := rfl

public theorem p256ScalarmultFn_mem : p256ScalarmultFn ∈ p256EccMod.fns := by
  dsimp only [p256EccMod]
  repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

public theorem p256ScalarmultBytesFn_mem : p256ScalarmultBytesFn ∈ p256EccMod.fns := by
  dsimp only [p256EccMod]
  repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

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
    dsimp only [p256ScalarmultAbi, NativeAbi.ofArgs] at hx
    simpa only [List.toList_toArray, List.sum_cons, List.sum_nil, Nat.add_zero] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, p256ScalarmultAbi, NativeAbi.ofArgs] at hwfAbi
    exact Nat.succ_le_of_lt hwfAbi.1.2
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen2 : 2 ≤ inBufs.length := hinLen ▸ hinsLen
  have hscrLen1 : scrBufs.length = 1 := by simpa using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  · rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
    · simp at hscrLen1
    · have h0lt : 0 < ins.size := Nat.lt_of_lt_of_le (by decide) hinsLen
      have h1lt : 1 < ins.size := hinsLen
      have hb0 : b0 = ins[0] := hinEq 0 h0lt
      have hb1 : b1 = ins[1] := hinEq 1 h1lt
      have hb2 : b2 = List.replicate 768 0 := hscrEq 0 (by simp)
      have htl : 2 ≤ ins.toList.length := by simpa using hinsLen
      have h0tl : 0 < ins.toList.length := Nat.lt_of_lt_of_le (by decide) htl
      have h1tl : 1 < ins.toList.length := htl
      have hpair : (ins.toList[0]'h0tl).length + (ins.toList[1]'h1tl).length ≤
          (ins.toList.map List.length).sum :=
        len01_le_sum (xs := ins.toList) htl
      have hsumLe : (ins.toList.map List.length).sum ≤ maxNativeArenaBytes :=
        Nat.le_trans (Nat.le_add_right _ 768) hsum
      have hlen0 : b0.length ≤ maxNativeArenaBytes := by
        rw [hb0]; change (ins.toList[0]'h0tl).length ≤ _
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hpair hsumLe)
      have hlen1 : b1.length ≤ maxNativeArenaBytes := by
        rw [hb1]; change (ins.toList[1]'h1tl).length ≤ _
        exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hpair hsumLe)
      have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm; rw [sep_emp] at hm; fperm hm
      exact ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1,
        ⟨h1lt, hb0, hb1⟩, hb2, hm'⟩
    · simp at hscrLen1

private theorem arenaReadsOuts_prefix64 {m' : Mem 64} {p2 : BitVec 64} {b2 outBs : List UInt8}
    {R : Mem 64 → Prop} (hlen : outBs.length = 768) (hm' : (Eq (outBs.At p2) ⋆ R) m') :
    ArenaReadsOuts m' [(p2, b2)] #[(0, 64)] #[outBs.take 64] := by
  have h1 : (outBs.take 64).length = 64 := List.length_take_of_le (hlen.symm ▸ by decide)
  have h2 : (outBs.drop 64).length = 704 := by rw [List.length_drop, hlen]
  have hsplit : Eq (outBs.At p2) =
      (Eq ((outBs.take 64).At p2) ⋆ Eq ((outBs.drop 64).At (p2 + 64#64))) := by
    conv => lhs; rw [← List.take_append_drop 64 outBs]
    rw [Mem.At_append_sep (outBs.take 64) (outBs.drop 64) p2 (by rw [h1, h2]; decide), h1]
  rw [hsplit] at hm'
  have hmPref : (Eq ((outBs.take 64).At p2) ⋆ (Eq ((outBs.drop 64).At (p2 + 64#64)) ⋆ R)) m' :=
    by fperm hm'
  have hr : ArenaReadsOuts m' [(p2, b2)] #[(0, (outBs.take 64).length)] #[outBs.take 64] :=
    ArenaReadsOuts.singleton (by
      simpa [List.getD] using loadBytes_sep_At (by rw [h1]; decide) hmPref)
  rwa [h1] at hr

private theorem p256Scalarmult_callSpec_aux :
    QbeCallSpec p256EccUnit "p256_scalarmult_bytes"
      p256ScalarmultAbi p256ScalarmultDom p256ScalarmultPost := by
  refine ⟨p256ScalarmultBytesFn.body, p256ScalarmultBytesFn_mem, rfl, fun _ h => h, ?_⟩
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
  have htake64 : (outBs.take 64).length = 64 := List.length_take_of_le (hout768.symm ▸ by decide)
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 64)] #[outBs.take 64] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hmOut' :
        (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' := by fperm hmOut
    exact arenaReadsOuts_prefix64 hout768 hmOut'
  refine ⟨#[outBs.take 64], hro,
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

/-- Arch-free `QbeCallSpec` contract for `p256_scalarmult_bytes`. -/
public theorem p256Scalarmult_callSpec :
    QbeCallSpec p256EccUnit "p256_scalarmult_bytes"
      p256ScalarmultAbi p256ScalarmultDom p256ScalarmultPost :=
  p256Scalarmult_callSpec_aux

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

private theorem p256ScalarmultDom_of_len_le_aux {s pt : List UInt8}
    (h : s.length + pt.length + 768 ≤ maxNativeArenaBytes) :
    p256ScalarmultDom #[s, pt] = true := by
  dsimp only [p256ScalarmultDom, nativeArenaDom, NativeAbi.guardDom]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨show p256ScalarmultAbi.wellFormed 2 = true by decide, ?_⟩
  dsimp only [p256ScalarmultAbi, NativeAbi.ofArgs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact h

/-- Sufficient length bound for `p256ScalarmultDom #[s, pt] = true`. -/
public theorem p256ScalarmultDom_of_len_le {s pt : List UInt8}
    (h : s.length + pt.length + 768 ≤ maxNativeArenaBytes) :
    p256ScalarmultDom #[s, pt] = true :=
  p256ScalarmultDom_of_len_le_aux h

/-- Any 32-byte scalar and 64-byte point satisfy `p256ScalarmultDom #[s, pt] = true`. -/
public theorem p256ScalarmultDom_of_len32_64 {s pt : List UInt8}
    (hs : s.length = 32) (hpt : pt.length = 64) :
    p256ScalarmultDom #[s, pt] = true :=
  p256ScalarmultDom_of_len_le (by rw [hs, hpt]; unfold maxNativeArenaBytes; decide)

/-! ## 3. Arch-Parametric Realization Lifts & `DualArchP256EccCert` Cross-Arch Agreement -/

/-- Lift any realization `R : Realization sem p256EccUnit` exporting `"p256_scalarmult_bytes"`
to a closed machine-level `CodeImage.Spec` contract. -/
public theorem p256Ecc_spec_of_realization {sem : NativeSem}
    (R : Realization sem p256EccUnit) (hmem : "p256_scalarmult_bytes" ∈ R.exports) :
    R.image.Spec sem p256ScalarmultDom "p256_scalarmult_bytes"
      p256ScalarmultAbi p256ScalarmultPost :=
  R.lift hmem p256Scalarmult_callSpec

/-- Non-vacuity / consistency of `p256_scalarmult_bytes` for any realization `R`. -/
public theorem p256Ecc_consistent_of_realization {sem : NativeSem}
    (R : Realization sem p256EccUnit) (hmem : "p256_scalarmult_bytes" ∈ R.exports)
    {s pt : List UInt8} (hs : s.length = 32) (hpt : pt.length = 64) :
    ¬ QbeCallSpec p256EccUnit "p256_scalarmult_bytes"
        p256ScalarmultAbi p256ScalarmultDom (fun _ _ => False) :=
  R.consistent (P := p256ScalarmultProc) (ins := #[s, pt]) hmem
    (p256ScalarmultDom_of_len32_64 hs hpt)

/-- Exact NIST P-256 determinism for every machine-semantics return `obs` on canonical inputs. -/
public theorem p256Ecc_returns_eq_spec {sem : NativeSem}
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
public theorem p256Ecc_exists_returns_of_realization {sem : NativeSem}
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
public theorem DualArchP256EccCert.dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256EccCert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p256ScalarmultDom "p256_scalarmult_bytes"
      p256ScalarmultAbi p256ScalarmultPost ∧
    c.arm64Real.image.Spec arm64Sem p256ScalarmultDom "p256_scalarmult_bytes"
      p256ScalarmultAbi p256ScalarmultPost :=
  ⟨p256Ecc_spec_of_realization c.x64Real c.hx64Bytes,
   p256Ecc_spec_of_realization c.arm64Real c.harm64Bytes⟩

private theorem DualArchP256EccCert.cross_arch_eq_aux {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256EccCert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p256ScalarmultDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p256_scalarmult_bytes" p256ScalarmultAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p256_scalarmult_bytes" p256ScalarmultAbi ins obsA) :
    obsX = obsA ∧ p256ScalarmultPost ins obsX := by
  have hpX := CodeImage.post_of_returns c.dual_spec.1 hdom hrX
  have hpA := CodeImage.post_of_returns c.dual_spec.2 hdom hrA
  have hins2 : 1 < ins.size := by
    have hwf := p256Scalarmult_callSpec.abi_wellFormed_of_dom hdom
    simp [NativeAbi.wellFormed, p256ScalarmultAbi, NativeAbi.ofArgs] at hwf
    exact hwf.1.2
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

/-- Byte-for-byte cross-architecture agreement (`obsX = obsA`) between x86-64 `byteSem` and
AArch64 `byteSem` on ALL inputs in `p256ScalarmultDom` (both accept and reject paths!). -/
public theorem DualArchP256EccCert.cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256EccCert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p256ScalarmultDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p256_scalarmult_bytes" p256ScalarmultAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p256_scalarmult_bytes" p256ScalarmultAbi ins obsA) :
    obsX = obsA ∧ p256ScalarmultPost ins obsX :=
  DualArchP256EccCert.cross_arch_eq_aux c hdom hrX hrA

/-! ## 4. Generalized `ModuleOkG`, Public Leakage Traces, & Closed 13-Fn `p256EccCtEnv` -/

@[expose] public section

/-- Generalized `ModuleOk` over an arbitrary observable semantics `S : ObsSem W` and
specification environment `Γ : WpEnvG W`. -/
structure ModuleOkG {W : Type} (S : ObsSem W) (Γ : WpEnvG W) (M : Module) : Prop where
  nodup : M.namesNodup
  fnsOk : ∀ pre fn post, M.fns = pre ++ fn :: post →
    fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
      ∀ xs m w Q X, Γ.call fn.name fn.as fn.rs xs m w Q X →
        Func.wpGen S Γ fn.body xs m w Q X

/-- Public pointer inputs `(out, pp)` for `p256_point_neg`. -/
structure P256PointNegPub where
  out : BitVec 64
  pp : BitVec 64

/-- Secret memory state for `p256_point_neg` (supports both disjoint and `out = pp`). -/
structure P256PointNegSec where
  R : Mem 64 → Prop
  m : Mem 64

/-- Two-layout memory validity (`disjoint ∨ out = pp`) for `p256_point_neg`. -/
def p256PointNegValid (pub : P256PointNegPub) (sec : P256PointNegSec) : Prop :=
  (jacAny pub.out ⋆ jacAny pub.pp ⋆ sec.R) sec.m ∨
  (pub.out = pub.pp ∧ (jacAny pub.pp ⋆ sec.R) sec.m)

/-- Public pointer inputs `(out, pscalar, ppt, ws)` for `p256_scalarmult`. -/
structure P256ScalarmultPub where
  out : BitVec 64
  pscalar : BitVec 64
  ppt : BitVec 64
  ws : BitVec 64

/-- Secret witness state for `p256_scalarmult`. -/
structure P256ScalarmultSec where
  ks : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- Public buffer-pointer inputs `(pscalar, ppt, pout)` for `p256_scalarmult_bytes`. -/
structure P256ScalarmultBytesPub where
  pscalar : BitVec 64
  ppt : BitVec 64
  pout : BitVec 64

/-- Secret byte-buffer state for valid-input `p256_scalarmult_bytes` (`slen=32, plen=64, olen=768`,
canonical `x, y < p256`). -/
structure P256ScalarmultBytesSec where
  sBs : List UInt8
  ptBs : List UInt8
  out0 : List UInt8
  R : Mem 64 → Prop
  m : Mem 64

/-- Valid-length (`32, 64, 768`) & canonical-coordinate (`x, y < p256`) precondition for
`p256_scalarmult_bytes`. -/
def p256ScalarmultBytesValid (pub : P256ScalarmultBytesPub)
    (sec : P256ScalarmultBytesSec) : Prop :=
  sec.sBs.length = 32 ∧ sec.ptBs.length = 64 ∧ sec.out0.length = 768 ∧
  littleEndian (sec.ptBs.take 32) < p256 ∧ littleEndian (sec.ptBs.drop 32) < p256 ∧
  (Eq (sec.sBs.At pub.pscalar) ⋆ Eq (sec.ptBs.At pub.ppt) ⋆
    Eq (sec.out0.At pub.pout) ⋆ sec.R) sec.m

end

@[expose] public section

abbrev eccLoad4Leak := Kit.load4Leak
abbrev eccStore4Leak := Kit.store4Leak
def eccCopy4Leak (dst src : BitVec 64) : LeakTrace := eccLoad4Leak src ++ eccStore4Leak dst
def eccBinLeak (out pa pb : BitVec 64) : LeakTrace :=
  eccLoad4Leak pa ++ eccLoad4Leak pb ++ eccStore4Leak out
def eccUnLeak (out pa : BitVec 64) : LeakTrace := eccLoad4Leak pa ++ eccStore4Leak out
def eccCall2Leak (f : Sym) (out pa : BitVec 64) : LeakTrace := .call f :: eccUnLeak out pa
def eccCall3Leak (f : Sym) (out pa pb : BitVec 64) : LeakTrace := .call f :: eccBinLeak out pa pb
def eccCallSelLeak (out pa pb : BitVec 64) : LeakTrace :=
  .call "p256_selectznz" :: eccBinLeak out pa pb
def eccPointSelLeak (out pa pb : BitVec 64) : LeakTrace :=
  eccCallSelLeak out pa pb ++ eccCallSelLeak (out + 32#64) (pa + 32#64) (pb + 32#64) ++
  eccCallSelLeak (out + 64#64) (pa + 64#64) (pb + 64#64)
def feSqrNBodyLeak (px : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | k + 1 =>
    match k with
    | 0 => eccCall2Leak "p256_sqr" px px ++ [.branch false]
    | _ => eccCall2Leak "p256_sqr" px px ++ [.branch true] ++ feSqrNBodyLeak px k
def feSqrNCallLeak (px : BitVec 64) (n : Nat) : LeakTrace :=
  .call "p256_fe_sqr_n" :: feSqrNBodyLeak px n

def feInvCoreLeak (pa ws : BitVec 64) : LeakTrace :=
  let e2 := ws; let e4 := ws + 32#64; let e8 := ws + 64#64
  let e16 := ws + 96#64; let e32 := ws + 128#64; let r := ws + 160#64
  eccCall2Leak "p256_sqr" r pa ++ eccCall3Leak "p256_mul" e2 r pa ++
  eccCopy4Leak r e2 ++ feSqrNCallLeak r 2 ++ eccCall3Leak "p256_mul" e4 r e2 ++
  eccCopy4Leak r e4 ++ feSqrNCallLeak r 4 ++ eccCall3Leak "p256_mul" e8 r e4 ++
  eccCopy4Leak r e8 ++ feSqrNCallLeak r 8 ++ eccCall3Leak "p256_mul" e16 r e8 ++
  eccCopy4Leak r e16 ++ feSqrNCallLeak r 16 ++ eccCall3Leak "p256_mul" e32 r e16 ++
  eccCopy4Leak r e32 ++ feSqrNCallLeak r 32 ++ eccCall3Leak "p256_mul" r r pa ++
  feSqrNCallLeak r 96 ++ feSqrNCallLeak r 32 ++ eccCall3Leak "p256_mul" r r e32 ++
  feSqrNCallLeak r 32 ++ eccCall3Leak "p256_mul" r r e32 ++
  feSqrNCallLeak r 16 ++ eccCall3Leak "p256_mul" r r e16 ++
  feSqrNCallLeak r 8 ++ eccCall3Leak "p256_mul" r r e8 ++
  feSqrNCallLeak r 4 ++ eccCall3Leak "p256_mul" r r e4 ++
  feSqrNCallLeak r 2 ++ eccCall3Leak "p256_mul" r r e2 ++ feSqrNCallLeak r 2

def feInvBodyLeak (out pa ws : BitVec 64) : LeakTrace :=
  feInvCoreLeak pa ws ++ eccCall3Leak "p256_mul" out (ws + 160#64) pa

def feInvCallLeak (out pa ws : BitVec 64) : LeakTrace :=
  .call "p256_fe_inv" :: feInvBodyLeak out pa ws

def pointNegBodyLeak (out pp : BitVec 64) : LeakTrace :=
  eccCopy4Leak out pp ++ eccCall2Leak "p256_opp" (out + 32#64) (pp + 32#64) ++
  eccCopy4Leak (out + 64#64) (pp + 64#64)

def pointDoubleCoreLeak (pp ws : BitVec 64) : LeakTrace :=
  let x1 := pp; let y1 := pp + 32#64; let z1 := pp + 64#64
  let s0 := ws; let s1 := ws + 32#64; let s2 := ws + 64#64
  let s3 := ws + 96#64; let s4 := ws + 128#64; let s5 := ws + 160#64
  eccCall2Leak "p256_sqr" s0 z1 ++ eccCall2Leak "p256_sqr" s1 y1 ++
  eccCall3Leak "p256_mul" s2 x1 s1 ++ eccCall3Leak "p256_sub" s3 x1 s0 ++
  eccCall3Leak "p256_add" s4 x1 s0 ++ eccCall3Leak "p256_mul" s5 s3 s4 ++
  eccCall3Leak "p256_add" s3 s5 s5 ++ eccCall3Leak "p256_add" s3 s3 s5 ++
  eccCall3Leak "p256_add" s4 s2 s2 ++ eccCall3Leak "p256_add" s4 s4 s4 ++
  eccCall3Leak "p256_add" s5 s4 s4 ++ eccCall2Leak "p256_sqr" s2 s3 ++
  eccCall3Leak "p256_sub" s2 s2 s5 ++ eccCall3Leak "p256_add" s5 y1 z1 ++
  eccCall2Leak "p256_sqr" s5 s5 ++ eccCall3Leak "p256_sub" s5 s5 s1 ++
  eccCall3Leak "p256_sub" s5 s5 s0 ++ eccCall2Leak "p256_sqr" s0 s1 ++
  eccCall3Leak "p256_add" s0 s0 s0 ++ eccCall3Leak "p256_add" s0 s0 s0 ++
  eccCall3Leak "p256_add" s0 s0 s0 ++ eccCall3Leak "p256_sub" s4 s4 s2 ++
  eccCall3Leak "p256_mul" s4 s3 s4 ++ eccCall3Leak "p256_sub" s4 s4 s0

def pointDoubleBodyLeak (out pp ws : BitVec 64) : LeakTrace :=
  pointDoubleCoreLeak pp ws ++
  eccCopy4Leak out (ws + 64#64) ++ eccCopy4Leak (out + 32#64) (ws + 128#64) ++
  eccCopy4Leak (out + 64#64) (ws + 160#64)

def pointDoubleCallLeak (out pp ws : BitVec 64) : LeakTrace :=
  .call "p256_point_double" :: pointDoubleBodyLeak out pp ws

def pointAddBodyLeak (out pp pq ws : BitVec 64) : LeakTrace :=
  let dblOut := ws + 288#64; let x1 := pp; let y1 := pp + 32#64; let z1 := pp + 64#64
  let x2 := pq; let y2 := pq + 32#64; let z2 := pq + 64#64
  let s0 := ws; let s1 := ws + 32#64; let s2 := ws + 64#64; let s3 := ws + 96#64
  let s4 := ws + 128#64; let s5 := ws + 160#64
  let s6 := ws + 192#64; let s7 := ws + 224#64; let s8 := ws + 256#64
  pointDoubleCallLeak dblOut pp ws ++
  eccCall2Leak "p256_sqr" s0 z1 ++ eccCall2Leak "p256_sqr" s1 z2 ++
  eccCall3Leak "p256_mul" s2 x1 s1 ++ eccCall3Leak "p256_mul" s3 x2 s0 ++
  eccCall3Leak "p256_mul" s1 s1 z2 ++ eccCall3Leak "p256_mul" s4 y1 s1 ++
  eccCall3Leak "p256_mul" s0 s0 z1 ++ eccCall3Leak "p256_mul" s5 y2 s0 ++
  eccCall3Leak "p256_sub" s0 s3 s2 ++ eccCall3Leak "p256_sub" s1 s5 s4 ++
  eccLoad4Leak s0 ++ eccLoad4Leak s1 ++ eccLoad4Leak z2 ++ eccLoad4Leak z1 ++
  eccCall2Leak "p256_sqr" s3 s0 ++ eccCall3Leak "p256_mul" s5 s0 s3 ++
  eccCall3Leak "p256_mul" s2 s2 s3 ++ eccCall2Leak "p256_sqr" s3 s1 ++
  eccCall3Leak "p256_sub" s6 s3 s5 ++ eccCall3Leak "p256_sub" s6 s6 s2 ++
  eccCall3Leak "p256_sub" s6 s6 s2 ++ eccCall3Leak "p256_sub" s2 s2 s6 ++
  eccCall3Leak "p256_mul" s2 s1 s2 ++ eccCall3Leak "p256_mul" s4 s4 s5 ++
  eccCall3Leak "p256_sub" s7 s2 s4 ++ eccCall3Leak "p256_mul" s8 z1 z2 ++
  eccCall3Leak "p256_mul" s8 s8 s0 ++
  eccPointSelLeak s6 s6 dblOut ++ eccPointSelLeak s6 s6 pp ++ eccPointSelLeak out s6 pq

def pointAddCallLeak (out pp pq ws : BitVec 64) : LeakTrace :=
  .call "p256_point_add" :: pointAddBodyLeak out pp pq ws

def scalarmultLoopLeak (ws : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | k + 1 =>
    match k with
    | 0 =>
      pointDoubleCallLeak (ws + 480#64) (ws + 480#64) ws ++
      pointAddCallLeak (ws + 576#64) (ws + 480#64) (ws + 384#64) ws ++
      eccPointSelLeak (ws + 480#64) (ws + 480#64) (ws + 576#64) ++ [.branch false]
    | _ =>
      pointDoubleCallLeak (ws + 480#64) (ws + 480#64) ws ++
      pointAddCallLeak (ws + 576#64) (ws + 480#64) (ws + 384#64) ws ++
      eccPointSelLeak (ws + 480#64) (ws + 480#64) (ws + 576#64) ++ [.branch true] ++
      scalarmultLoopLeak ws k

/-- Deterministic public leakage trace for `p256_point_neg`. -/
def p256PointNegPubLeak (pub : P256PointNegPub) : LeakTrace :=
  pointNegBodyLeak pub.out pub.pp

/-- Complete public leakage trace of `p256_scalarmult(out, pscalar, ppt, ws)` — depends ONLY on
the 4 public buffer pointers, never on the secret scalar or secret point coordinates! -/
def p256ScalarmultPubLeak (pub : P256ScalarmultPub) : LeakTrace :=
  let out := pub.out; let pscalar := pub.pscalar; let ppt := pub.ppt; let ws := pub.ws
  let pP := ws + 384#64; let pAcc := ws + 480#64; let pTmp := ws + 576#64; let pCst := ws + 672#64
  eccLoad4Leak pscalar ++ eccStore4Leak pCst ++
  eccCall3Leak "p256_mul" pP ppt pCst ++
  eccCall3Leak "p256_mul" (pP + 32#64) (ppt + 32#64) pCst ++
  eccLoad4Leak ppt ++ eccLoad4Leak (ppt + 32#64) ++ eccStore4Leak pCst ++ eccStore4Leak ws ++
  eccCallSelLeak (pP + 64#64) pCst ws ++
  eccStore4Leak pAcc ++ eccStore4Leak (pAcc + 32#64) ++ eccStore4Leak (pAcc + 64#64) ++
  scalarmultLoopLeak ws 256 ++ feInvCallLeak pTmp (pAcc + 64#64) ws ++
  eccCall2Leak "p256_sqr" (pTmp + 32#64) pTmp ++
  eccCall3Leak "p256_mul" (pTmp + 64#64) (pTmp + 32#64) pTmp ++
  eccCall3Leak "p256_mul" (pTmp + 32#64) pAcc (pTmp + 32#64) ++
  eccCall3Leak "p256_mul" (pTmp + 64#64) (pAcc + 32#64) (pTmp + 64#64) ++
  eccStore4Leak pCst ++ eccCall3Leak "p256_mul" out (pTmp + 32#64) pCst ++
  eccCall3Leak "p256_mul" (out + 32#64) (pTmp + 64#64) pCst

/-- Complete public leakage trace of `p256_scalarmult_bytes` on valid-length canonical inputs —
depends strictly on the 3 public buffer pointers `(pscalar, ppt, pout)`. -/
def p256ScalarmultBytesBodyLeak (pscalar ppt pout : BitVec 64) : LeakTrace :=
  [.branch true, .branch true, .branch true] ++
  eccLoad4Leak ppt ++ [.branch true] ++
  eccLoad4Leak (ppt + 32#64) ++ [.branch true] ++
  (.call "p256_scalarmult" :: p256ScalarmultPubLeak ⟨pout, pscalar, ppt, pout + 64#64⟩)

def p256ScalarmultBytesPubLeak (pub : P256ScalarmultBytesPub) : LeakTrace :=
  p256ScalarmultBytesBodyLeak pub.pscalar pub.ppt pub.pout

/-- Reusable constant-time heap preservation + fixed public leakage contract. -/
def ctPres (P : Mem 64 → Prop) (l : LeakTrace) (m : Mem 64) (tr : LeakTrace)
    (Q : PostG LeakTrace []) : Prop :=
  ∃ R : Mem 64 → Prop, (P ⋆ R) m ∧ ∀ m', (P ⋆ R) m' → Q () m' (tr ++ l)

/-- Five-layout `ObsSem.ct` spec for binary 4-limb field ops (`disjoint ∨ out=pa ∨ out=pb ∨
out=pa=pb ∨ pa=pb`). -/
def feBinCtSpec : SpecG LeakTrace [i64, i64, i64] [] := fun args m tr Q _ =>
  let out := args.1; let pa := args.2.1; let pb := args.2.2.1
  let l := eccBinLeak out pa pb
  ctPres (feAny out ⋆ feAny pa ⋆ feAny pb) l m tr Q ∨
  (out = pa ∧ ctPres (feAny pa ⋆ feAny pb) l m tr Q) ∨
  (out = pb ∧ ctPres (feAny pa ⋆ feAny pb) l m tr Q) ∨
  (out = pa ∧ pb = pa ∧ ctPres (feAny pa) l m tr Q) ∨
  (pa = pb ∧ ctPres (feAny out ⋆ feAny pa) l m tr Q)

/-- Two-layout `ObsSem.ct` spec for unary 4-limb field ops (`disjoint ∨ out=a`). -/
def feUnCtSpec : SpecG LeakTrace [i64, i64] [] := fun args m tr Q _ =>
  let out := args.1; let pa := args.2.1
  let l := eccUnLeak out pa
  ctPres (feAny out ⋆ feAny pa) l m tr Q ∨ (out = pa ∧ ctPres (feAny pa) l m tr Q)

/-- Five-layout `ObsSem.ct` spec for `p256_selectznz` (`cond` is secret!). -/
def feSelCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] := fun args m tr Q _ =>
  let out := args.1; let pa := args.2.2.1; let pb := args.2.2.2.1
  let l := eccBinLeak out pa pb
  ctPres (feAny out ⋆ feAny pa ⋆ feAny pb) l m tr Q ∨
  (out = pa ∧ ctPres (feAny pa ⋆ feAny pb) l m tr Q) ∨
  (out = pb ∧ ctPres (feAny pa ⋆ feAny pb) l m tr Q) ∨
  (out = pa ∧ pb = pa ∧ ctPres (feAny pa) l m tr Q) ∨
  (pa = pb ∧ ctPres (feAny out ⋆ feAny pa) l m tr Q)

def feSqrNCtSpec : SpecG LeakTrace [i64, i64] [] := fun args m tr Q _ =>
  let px := args.1; let n := args.2.1
  1 ≤ n.toNat ∧ ctPres (feAny px) (feSqrNBodyLeak px n.toNat) m tr Q

def feInvCtSpec : SpecG LeakTrace [i64, i64, i64] [] := fun args m tr Q _ =>
  let out := args.1; let pa := args.2.1; let ws := args.2.2.1
  let l := feInvBodyLeak out pa ws
  ctPres (feAny out ⋆ feAny pa ⋆ wsMem 6 ws) l m tr Q ∨
  (out = pa ∧ ctPres (feAny pa ⋆ wsMem 6 ws) l m tr Q)

def pointNegCtSpec : SpecG LeakTrace [i64, i64] [] := fun args m tr Q _ =>
  let out := args.1; let pp := args.2.1
  let l := pointNegBodyLeak out pp
  ctPres (jacAny out ⋆ jacAny pp) l m tr Q ∨
  (out = pp ∧ ctPres (jacAny pp) l m tr Q)

def pointDoubleCtSpec : SpecG LeakTrace [i64, i64, i64] [] := fun args m tr Q _ =>
  let out := args.1; let pp := args.2.1; let ws := args.2.2.1
  let l := pointDoubleBodyLeak out pp ws
  ctPres (jacAny out ⋆ jacAny pp ⋆ wsMem 6 ws) l m tr Q ∨
  (out = pp ∧ ctPres (jacAny pp ⋆ wsMem 6 ws) l m tr Q)

def pointAddCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] := fun args m tr Q _ =>
  let out := args.1; let pp := args.2.1; let pq := args.2.2.1; let ws := args.2.2.2.1
  ctPres (jacAny out ⋆ jacAny pp ⋆ jacAny pq ⋆ wsMem 12 ws) (pointAddBodyLeak out pp pq ws) m tr Q

def scalarmultCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] := fun args m tr Q _ =>
  let out := args.1; let pscalar := args.2.1; let ppt := args.2.2.1; let ws := args.2.2.2.1
  ctPres (affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws)
    (p256ScalarmultPubLeak ⟨out, pscalar, ppt, ws⟩) m tr Q

def scalarmultBytesCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun args m tr Q _ =>
    let pscalar := args.1; let slen := args.2.1
    let ppt := args.2.2.1; let plen := args.2.2.2.1
    let pout := args.2.2.2.2.1; let olen := args.2.2.2.2.2.1
    slen = 32#64 ∧ plen = 64#64 ∧ olen = 768#64 ∧
    ∃ (x y : Nat) (R : Mem 64 → Prop),
      (feAny pscalar ⋆ affMem ppt x y ⋆ wsMem 24 pout ⋆ R) m ∧
      ∀ m', (feAny pscalar ⋆ affAny ppt ⋆ wsMem 24 pout ⋆ R) m' →
        Q (1#64, ()) m' (tr ++ p256ScalarmultBytesBodyLeak pscalar ppt pout)

end

/-- Declarative list-backed `WpEnvG LeakTrace` lookup replacing nested string `if`/`dite` chains. -/
private noncomputable def ctEnvOfEntries
    (entries : List (Σ as rs, Sym × SpecG LeakTrace as rs)) : WpEnvG LeakTrace where
  call f as rs :=
    entries.foldr (fun e rest =>
      if f = e.2.2.1 then
        if has : e.1 = as then
          if hrs : e.2.1 = rs then has ▸ hrs ▸ e.2.2.2 else rest
        else rest
      else rest) (fun _ _ _ _ _ => False)

/-- Declarative 13-entry DOIT contract table for `p256EccMod` (in module declaration order). -/
private noncomputable def p256EccCtEntries : List (Σ as rs, Sym × SpecG LeakTrace as rs) :=
  [ ⟨[i64, i64, i64], [], "p256_mul", feBinCtSpec⟩
  , ⟨[i64, i64], [], "p256_sqr", feUnCtSpec⟩
  , ⟨[i64, i64, i64], [], "p256_add", feBinCtSpec⟩
  , ⟨[i64, i64, i64], [], "p256_sub", feBinCtSpec⟩
  , ⟨[i64, i64], [], "p256_opp", feUnCtSpec⟩
  , ⟨[i64, i64, i64, i64], [], "p256_selectznz", feSelCtSpec⟩
  , ⟨[i64, i64], [], "p256_fe_sqr_n", feSqrNCtSpec⟩
  , ⟨[i64, i64, i64], [], "p256_fe_inv", feInvCtSpec⟩
  , ⟨[i64, i64], [], "p256_point_neg", pointNegCtSpec⟩
  , ⟨[i64, i64, i64], [], "p256_point_double", pointDoubleCtSpec⟩
  , ⟨[i64, i64, i64, i64], [], "p256_point_add", pointAddCtSpec⟩
  , ⟨[i64, i64, i64, i64], [], "p256_scalarmult", scalarmultCtSpec⟩
  , ⟨[i64, i64, i64, i64, i64, i64], [i64], "p256_scalarmult_bytes", scalarmultBytesCtSpec⟩ ]

/-- Complete 13-function DOIT constant-time procedure environment `WpEnvG LeakTrace` for
`p256EccMod` (every single function in `p256EccMod` has a non-vacuous, closed specification). -/
public noncomputable def p256EccCtEnv : WpEnvG LeakTrace :=
  ctEnvOfEntries p256EccCtEntries

public theorem p256EccCtEnv_base4 :
    p256EccCtEnv.call "p256_fe_sqr_n" [i64, i64] [] = feSqrNCtSpec ∧
    p256EccCtEnv.call "p256_fe_inv" [i64, i64, i64] [] = feInvCtSpec ∧
    p256EccCtEnv.call "p256_point_double" [i64, i64, i64] [] = pointDoubleCtSpec ∧
    p256EccCtEnv.call "p256_point_add" [i64, i64, i64, i64] [] = pointAddCtSpec :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 5. Static DOIT Audit, Closed `ModuleOkG ObsSem.ct`, & `Func.IsCT` Noninterference -/

/-- Construct `ModuleOkG S Γ M` from `M.checkAcyclic = true` plus per-function `Wf` and
`Func.wpGen S Γ` soundness. -/
public theorem moduleOkG_of_checkAcyclic {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {M : Module}
    (hcheck : M.checkAcyclic = true)
    (hwf : ∀ fn ∈ M.fns, fn.Wf)
    (hwp : ∀ fn ∈ M.fns, ∀ xs m w Q X,
      Γ.call fn.name fn.as fn.rs xs m w Q X → Func.wpGen S Γ fn.body xs m w Q X) :
    ModuleOkG S Γ M := by
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hcheck
  refine ⟨Module.namesNodup_of_checkNamesNodup hcheck.1, fun pre fn post hsplit => ?_⟩
  have hmem : fn ∈ M.fns := hsplit ▸ by simp
  refine ⟨hwf fn hmem, ?_, hwp fn hmem⟩
  simpa using Module.checkFnsCallsOk_ok M.exits (M.externs.map Extern.sig)
    [] M.fns pre fn post hcheck.2 hsplit

/-- Lookup any verified function's `Func.wpGen S Γ` soundness from `ModuleOkG S Γ M`. -/
public theorem ModuleOkG.wpGen_mem {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {M : Module}
    (hM : ModuleOkG S Γ M) {fn : Fn} (hfn : fn ∈ M.fns) :
    ∀ xs m w Q X, Γ.call fn.name fn.as fn.rs xs m w Q X → Func.wpGen S Γ fn.body xs m w Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hfn
  exact (hM.fnsOk pre fn post hsplit).2.2

/-- Static syntactic audit: all 13 functions in `p256EccMod` execute zero variable-latency
divisions/modulos or floating-point instructions. -/
public theorem p256EccMod_doitSafe : p256EccMod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

section CtSteps
variable {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
  {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}

private theorem eccLoad4K_ct {p : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hm : (feAny p ⋆ R) m)
    (hk : ∀ x0 x1 x2 x3, wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m (tr ++ eccLoad4Leak p)) :
    wpGen ObsSem.ct Γ Q X (load4K p k) m tr := by
  obtain ⟨xs, hxs, hm'⟩ := feAny_elim hm
  obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_bv_eq hxs
  exact Kit.load4K_ct hm' (hk x0 x1 x2 x3)

private theorem eccLoad4K_feMem_ct {p : BitVec 64} {v : Nat} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hm : (feMem p v ⋆ R) m)
    (hk : ∀ x0 x1 x2 x3, limbsVal [x0, x1, x2, x3] = v → v < p256 →
      wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m (tr ++ eccLoad4Leak p)) :
    wpGen ObsSem.ct Γ Q X (load4K p k) m tr := by
  obtain ⟨xs, hxs, hv, hlt, hm'⟩ := feMem_elim hm
  obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_bv_eq hxs
  exact Kit.load4K_ct hm' (hk x0 x1 x2 x3 hv hlt)

private theorem eccStore4K_ct {p x0 x1 x2 x3 : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (hm : (feAny p ⋆ R) m)
    (hk : ∀ m', (feAny p ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccStore4Leak p)) :
    wpGen ObsSem.ct Γ Q X (store4K p x0 x1 x2 x3 k) m tr := by
  obtain ⟨old, hold, hm'⟩ := feAny_elim hm
  exact Kit.store4K_ct hold hm' fun m' h => hk m' (feAny_intro rfl h)

private theorem ct_store_step {v a : Arg Val i64} {k : Expr Val (ContG LeakTrace) rs}
    (hok : storeOk m i64 a.val)
    (hk : wpGen ObsSem.ct Γ Q X k (storeMem m i64 a.val v.val) (tr ++ [.store i64 a.val])) :
    wpGen ObsSem.ct Γ Q X (.store (t := i64) v a k) m tr :=
  ⟨hok, hk⟩

private theorem ct_add_step (a b : BitVec 64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (a + b, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (.add i64) (.var a, .imm b, ())) k) m tr := ⟨rfl, hk⟩

private theorem ct_sub_step (a b : BitVec 64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (a - b, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (.sub i64) (.var a, .imm b, ())) k) m tr := ⟨rfl, hk⟩

private theorem ct_or_step (a b : Arg Val i64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (a.val ||| b.val, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (.or i64) (a, b, ())) k) m tr := ⟨rfl, hk⟩

private theorem ct_and_step (a b : Arg Val i64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (a.val &&& b.val, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (.and i64) (a, b, ())) k) m tr := ⟨rfl, hk⟩

private theorem ct_lshr_step (a b : Arg Val i64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k (v, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (.lshr i64) (a, b, ())) k) m tr := ⟨rfl, hk _⟩

private theorem ct_select_step (c : Arg Val .bool) (a b : Arg Val i64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (if c.val then a.val else b.val, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (.select i64) (c, a, b, ())) k) m tr := ⟨rfl, hk⟩

private theorem ct_eq_step (a b : Arg Val i64)
    (k : (Bool × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (decide (a.val = b.val), ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (OpCode.eq i64) (a, b, ())) k) m tr := by
  refine ⟨rfl, ?_⟩
  have hev : CmpOp.evalBits CmpOp.eq a.val b.val = decide (a.val = b.val) := by
    by_cases h : a.val = b.val <;> simp [CmpOp.evalBits, h]
  change wpGen ObsSem.ct Γ Q X (k (CmpOp.evalBits CmpOp.eq a.val b.val, ())) m tr
  rwa [hev]

private theorem ct_cnel_step (a b : BitVec 64)
    (k : (Bool × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (decide (a ≠ b), ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (OpCode.ne i64) (.var a, .imm b, ())) k) m tr := by
  refine ⟨rfl, ?_⟩
  have hev : CmpOp.evalBits CmpOp.ne a b = decide (a ≠ b) := by
    by_cases h : a = b <;> simp [CmpOp.evalBits, h]
  change wpGen ObsSem.ct Γ Q X (k (CmpOp.evalBits CmpOp.ne a b, ())) m tr
  rwa [hev]

private theorem ct_ceql_self_jnz (a : BitVec 64)
    (t e : Expr Val (ContG LeakTrace) rs)
    (ht : wpGen ObsSem.ct Γ Q X t m (tr ++ [.branch true])) :
    wpGen ObsSem.ct Γ Q X
      (.let_ (Op.mk (OpCode.eq i64) (.var a, .imm a, ())) fun (ok, ()) =>
        .jnz (.var ok) t e) m tr := by
  refine ct_eq_step (.var a) (.imm a) _ ?_
  simp only [Arg.val, decide_true]
  exact ⟨fun _ => ht, fun h => Bool.noConfusion h⟩

private theorem eccStoreConst4K_ct {p c0 c1 c2 c3 : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (hm : (feAny p ⋆ R) m)
    (hk : ∀ m', (feAny p ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccStore4Leak p)) :
    wpGen ObsSem.ct Γ Q X (storeConst4K p c0 c1 c2 c3 k) m tr := by
  obtain ⟨old, hold, hm'⟩ := feAny_elim hm; obtain ⟨o0, o1, o2, o3, rfl⟩ := list4_bv_eq hold
  obtain ⟨h0, hm'⟩ := store_array64 c0 (i := 0) (by simp) hm'
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at h0 hm'
  obtain ⟨h1, hm'⟩ := store_array64 c1 (i := 1) (by simp) hm'
  obtain ⟨h2, hm'⟩ := store_array64 c2 (i := 2) (by simp) hm'
  obtain ⟨h3, hm'⟩ := store_array64 c3 (i := 3) (by simp) hm'
  simp only [List.set, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
    show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl,
    show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] at h1 h2 h3 hm'
  unfold storeConst4K
  refine ct_store_step h0 <| ct_add_step p 8#64 _ <| ct_store_step h1 <|
    ct_add_step p 16#64 _ <| ct_store_step h2 <| ct_add_step p 24#64 _ <| ct_store_step h3 ?_
  have h := hk _ (feAny_intro rfl hm')
  dsimp only [eccStore4Leak, Kit.store4Leak] at h
  dsimp only [Arg.val]
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

private theorem eccCopy4K_ct {dst src : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (hm : (feAny dst ⋆ feAny src ⋆ R) m)
    (hk : ∀ m', (feAny dst ⋆ feAny src ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCopy4Leak dst src)) :
    wpGen ObsSem.ct Γ Q X (copy4K dst src k) m tr := by
  unfold copy4K
  refine eccLoad4K_ct (R := feAny dst ⋆ R) (by fperm hm) fun _ _ _ _ =>
    eccStore4K_ct (R := feAny src ⋆ R) (by fperm hm) fun m' hm' => ?_
  have h := hk m' (by fperm hm')
  dsimp only [eccCopy4Leak] at h
  simpa only [List.append_assoc] using h

private theorem eccCopy4K_alias_ct {p : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (hm : (feAny p ⋆ R) m)
    (hk : ∀ m', (feAny p ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCopy4Leak p p)) :
    wpGen ObsSem.ct Γ Q X (copy4K p p k) m tr := by
  unfold copy4K
  refine eccLoad4K_ct hm fun _ _ _ _ => eccStore4K_ct hm fun m' hm' => ?_
  have h := hk m' hm'
  dsimp only [eccCopy4Leak] at h
  simpa only [List.append_assoc] using h

private theorem eccIsZero4K_ct {p : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs} (hm : (feAny p ⋆ R) m)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k v) m (tr ++ eccLoad4Leak p)) :
    wpGen ObsSem.ct Γ Q X (isZero4K p k) m tr := by
  unfold isZero4K
  refine eccLoad4K_ct hm fun _ _ _ _ => ?_
  exact ct_or_step _ _ _ <| ct_or_step _ _ _ <| ct_or_step _ _ _ <|
    ct_eq_step _ _ _ <| ct_select_step _ _ _ _ (hk _)

private theorem ct_jnz_true (t e : Expr Val (ContG LeakTrace) rs)
    (ht : wpGen ObsSem.ct Γ Q X t m (tr ++ [.branch true])) :
    wpGen ObsSem.ct Γ Q X (.jnz (.var true) t e) m tr :=
  ⟨fun _ => ht, fun h => Bool.noConfusion h⟩

private theorem ct_subb_step (a b : Arg Val i64) (c : Arg Val .bool)
    (k : Tup Val [i64, .bool] → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ (d : BitVec 64) (bo : Bool),
      d.toNat + b.val.toNat + c.val.toNat = a.val.toNat + bo.toNat * 2 ^ 64 →
      wpGen ObsSem.ct Γ Q X (k (d, bo, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (.subb 64) (a, b, c, ())) k) m tr :=
  ⟨rfl, hk _ _ (subb_toNat _ _ _)⟩

private theorem eccLtP256K_true_ct {x0 x1 x2 x3 : BitVec 64}
    (hlt : limbsVal [x0, x1, x2, x3] < p256)
    {k : Bool → Expr Val (ContG LeakTrace) rs}
    (hk : wpGen ObsSem.ct Γ Q X (k true) m tr) :
    wpGen ObsSem.ct Γ Q X (ltP256EccK x0 x1 x2 x3 k) m tr := by
  unfold ltP256EccK
  refine ct_subb_step _ _ _ _ fun d0 w0 h0 => ?_
  refine ct_subb_step _ _ _ _ fun d1 w1 h1 => ?_
  refine ct_subb_step _ _ _ _ fun d2 w2 h2 => ?_
  refine ct_subb_step _ _ _ _ fun d3 w3 h3 => ?_
  simp only [Arg.val, Bool.toNat_false, Nat.add_zero] at h0 h1 h2 h3
  have hw3 : w3 = true := (ltP256Ecc_borrow_iff h0 h1 h2 h3).mpr hlt
  rwa [hw3]

private theorem ct_offsetK_step (base off : BitVec 64)
    (k : BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (base + off)) m tr) :
    wpGen ObsSem.ct Γ Q X (offsetK base off k) m tr := by
  unfold offsetK
  by_cases h0 : (off == 0#64) = true
  · have heq : off = 0#64 := beq_iff_eq.mp h0; rw [ite_eq_left h0]; simpa [heq] using hk
  · rw [ite_eq_right h0]; exact ct_add_step base off (fun (p, ()) => k p) hk

private theorem eccIsZero8K_ct {p : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs} (hm : (affAny p ⋆ R) m)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k v) m (tr ++ eccLoad4Leak p ++ eccLoad4Leak (p + 32#64))) :
    wpGen ObsSem.ct Γ Q X (isZero8K p k) m tr := by
  unfold isZero8K
  refine eccLoad4K_ct (R := feAny (p + 32#64) ⋆ R) (by fperm [affAny] hm) fun _ _ _ _ => ?_
  refine ct_offsetK_step p 32#64 _ <|
    eccLoad4K_ct (R := feAny p ⋆ R) (by fperm [affAny] hm) fun _ _ _ _ => ?_
  exact ct_or_step _ _ _ <| ct_or_step _ _ _ <| ct_or_step _ _ _ <|
    ct_or_step _ _ _ <| ct_or_step _ _ _ <| ct_or_step _ _ _ <|
    ct_or_step _ _ _ <| ct_eq_step _ _ _ <| ct_select_step _ _ _ _ (hk _)

private theorem eccExtractBit4K_ct (k0 k1 k2 k3 bitIdx : BitVec 64)
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ b, wpGen ObsSem.ct Γ Q X (k b) m tr) :
    wpGen ObsSem.ct Γ Q X (extractBit4K k0 k1 k2 k3 bitIdx k) m tr := by
  unfold extractBit4K
  refine ct_lshr_step _ _ _ fun _ => ct_and_step _ _ _ ?_
  refine ct_eq_step _ _ _ <| ct_eq_step _ _ _ <| ct_eq_step _ _ _ ?_
  refine ct_select_step _ _ _ _ <| ct_select_step _ _ _ _ <| ct_select_step _ _ _ _ ?_
  exact ct_lshr_step _ _ _ fun _ => ct_and_step _ _ _ (hk _)

private theorem wpGen_ct_loop_break {brkTs lpTs : List Ty}
    {outerBodies : Tup (ContG LeakTrace) [brkTs] → Blocks Val (ContG LeakTrace) rs [brkTs]}
    {innerBodies : Tup (ContG LeakTrace) [brkTs] → Tup (ContG LeakTrace) [lpTs] →
      Blocks Val (ContG LeakTrace) rs [lpTs]}
    {innerEntry : Tup (ContG LeakTrace) [brkTs] → Tup (ContG LeakTrace) [lpTs] →
      Expr Val (ContG LeakTrace) rs}
    (BrkPost : Tup Val brkTs → Mem 64 → LeakTrace → Prop)
    (Inv : Nat → Tup Val lpTs → Mem 64 → LeakTrace → Prop)
    (hafter : ∀ (B : ContG LeakTrace brkTs) xs m w, BrkPost xs m w →
      wpGen ObsSem.ct Γ Q X (Blocks.get (outerBodies (B, ())) .here xs) m w)
    (hbody : ∀ (B : ContG LeakTrace brkTs) (L : ContG LeakTrace lpTs) n xs m w,
      (∀ r m' w', BrkPost r m' w' → B r m' w') →
      (∀ n' ys m' w', n' < n → Inv n' ys m' w' → L ys m' w') →
      Inv n xs m w →
      wpGen ObsSem.ct Γ Q X (Blocks.get (innerBodies (B, ()) (L, ())) .here xs) m w)
    (hentry : ∀ (B : ContG LeakTrace brkTs) (L : ContG LeakTrace lpTs),
      (∀ r m' w', BrkPost r m' w' → B r m' w') →
      (∀ n xs m' w', Inv n xs m' w' → L xs m' w') →
      wpGen ObsSem.ct Γ Q X (innerEntry (B, ()) (L, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.group (sig := [brkTs]) outerBodies
      (fun oJs => .group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs))) m tr := by
  simp only [wpGen]
  intro oJs ho; rcases oJs with ⟨B, ⟨⟩⟩
  cases hbo : outerBodies (B, ()) with
  | cons ob obs =>
    rw [hbo] at ho
    have hB : ∀ xs m' w', BrkPost xs m' w' → B xs m' w' := fun xs m' w' hp =>
      ho.1 xs m' w' (by simpa [hbo] using hafter B xs m' w' hp)
    intro iJs hi; rcases iJs with ⟨L, ⟨⟩⟩
    cases hbi : innerBodies (B, ()) (L, ()) with
    | cons ib ibs =>
      rw [hbi] at hi
      have hL : ∀ n xs m' w', Inv n xs m' w' → L xs m' w' := by
        intro n; induction n using Nat.strongRecOn with
        | _ n ih =>
          intro xs m' w' hinv
          exact hi.1 xs m' w' (by
            simpa [hbi] using hbody B L n xs m' w' hB
              (fun n' ys m'' w'' h => ih n' h ys m'' w'') hinv)
      exact hentry B L hB hL

private theorem ct_void_call {as : List Ty} {l : LeakTrace} {f : Sym} {args : Tup (Arg Val) as}
    {P : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hc : Γ.call f as [] (vals args) m (tr ++ [.call f])
      (fun _ m' tr' => P m' ∧ tr' = tr ++ (.call f :: l)) (fun _ _ _ _ _ => False))
    (hk : ∀ m', P m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ (.call f :: l))) :
    wpGen ObsSem.ct Γ Q X (.call (bs := []) f args fun _ => k) m tr :=
  ⟨fun _ m' tr' => P m' ∧ tr' = tr ++ (.call f :: l), fun _ _ _ _ _ => False, hc,
    fun _ m' _ ⟨hm', htr⟩ => htr ▸ hk m' hm', fun _ _ _ _ _ hx => nomatch hx⟩

public class MemSplit (P H : Mem 64 → Prop) (R : outParam (Mem 64 → Prop)) : Prop where
  fwd : ∀ m, H m → (P ⋆ R) m
  bwd : ∀ m, (P ⋆ R) m → H m

public instance (priority := high) instMemSplitHead (P R : Mem 64 → Prop) :
    MemSplit P (P ⋆ R) R where
  fwd _ h := h
  bwd _ h := h

public instance (priority := high) instMemSplitTail (P A : Mem 64 → Prop) :
    MemSplit P (A ⋆ P) A where
  fwd _ h := by fperm h
  bwd _ h := by fperm h

public instance (priority := low) instMemSplitSelf (P : Mem 64 → Prop) :
    MemSplit P P emp where
  fwd _ h := by rw [sep_emp]; exact h
  bwd _ h := by rw [sep_emp] at h; exact h

public instance (priority := mid) instMemSplitRight (P A B R : Mem 64 → Prop)
    [h : MemSplit P B R] : MemSplit P (A ⋆ B) (A ⋆ R) where
  fwd _ hm := by fperm (sep_mono_r h.fwd hm)
  bwd _ hm := sep_mono_r h.bwd (by fperm hm)

public instance (priority := low) instMemSplitLeft (P A B R : Mem 64 → Prop)
    [h : MemSplit P A R] : MemSplit P (A ⋆ B) (R ⋆ B) where
  fwd _ hm := by fperm (sep_mono h.fwd hm)
  bwd _ hm := sep_mono h.bwd (by fperm hm)

public theorem split1_fwd {A H R : Mem 64 → Prop} [s : MemSplit A H R] {m : Mem 64}
    (hm : H m) : (A ⋆ R) m := s.fwd m hm

public theorem split1_bwd_of {A H R : Mem 64 → Prop} [s : MemSplit A H R] {m m' : Mem 64}
    (_ : H m) (hm' : (A ⋆ R) m') : H m' := s.bwd m' hm'

public theorem split2_fwd {A B H R₁ R₂ : Mem 64 → Prop}
    [s1 : MemSplit A H R₁] [s2 : MemSplit B R₁ R₂] {m : Mem 64}
    (hm : H m) : (A ⋆ B ⋆ R₂) m := by
  rw [sep_assoc]; exact sep_mono_r s2.fwd (s1.fwd m hm)

public theorem split2_bwd_of {A B H R₁ R₂ : Mem 64 → Prop}
    [s1 : MemSplit A H R₁] [s2 : MemSplit B R₁ R₂] {m m' : Mem 64}
    (_ : H m) (hm' : (A ⋆ B ⋆ R₂) m') : H m' := by
  rw [sep_assoc] at hm'; exact s1.bwd m' (sep_mono_r s2.bwd hm')

public theorem split3_fwd {A B C H R₁ R₂ R₃ : Mem 64 → Prop}
    [s1 : MemSplit A H R₁] [s2 : MemSplit B R₁ R₂] [s3 : MemSplit C R₂ R₃] {m : Mem 64}
    (hm : H m) : (A ⋆ B ⋆ C ⋆ R₃) m := by
  rw [sep_assoc, sep_assoc]
  exact sep_mono_r (fun m' h' => sep_mono_r s3.fwd (s2.fwd m' h')) (s1.fwd m hm)

public theorem split3_bwd_of {A B C H R₁ R₂ R₃ : Mem 64 → Prop}
    [s1 : MemSplit A H R₁] [s2 : MemSplit B R₁ R₂] [s3 : MemSplit C R₂ R₃] {m m' : Mem 64}
    (_ : H m) (hm' : (A ⋆ B ⋆ C ⋆ R₃) m') : H m' := by
  rw [sep_assoc, sep_assoc] at hm'
  exact s1.bwd m' (sep_mono_r (fun m'' h'' => s2.bwd m'' (sep_mono_r s3.bwd h'')) hm')

public theorem split4_fwd {A B C D H R₁ R₂ R₃ R₄ : Mem 64 → Prop}
    [s1 : MemSplit A H R₁] [s2 : MemSplit B R₁ R₂]
    [s3 : MemSplit C R₂ R₃] [s4 : MemSplit D R₃ R₄] {m : Mem 64}
    (hm : H m) : (A ⋆ B ⋆ C ⋆ D ⋆ R₄) m := by
  rw [sep_assoc, sep_assoc, sep_assoc]
  exact sep_mono_r (fun m₁ h₁ => sep_mono_r (fun m₂ h₂ =>
    sep_mono_r s4.fwd (s3.fwd m₂ h₂)) (s2.fwd m₁ h₁)) (s1.fwd m hm)

public theorem split4_bwd_of {A B C D H R₁ R₂ R₃ R₄ : Mem 64 → Prop}
    [s1 : MemSplit A H R₁] [s2 : MemSplit B R₁ R₂]
    [s3 : MemSplit C R₂ R₃] [s4 : MemSplit D R₃ R₄] {m m' : Mem 64}
    (_ : H m) (hm' : (A ⋆ B ⋆ C ⋆ D ⋆ R₄) m') : H m' := by
  rw [sep_assoc, sep_assoc, sep_assoc] at hm'
  exact s1.bwd m' (sep_mono_r (fun m₁ h₁ => s2.bwd m₁ (sep_mono_r (fun m₂ h₂ =>
    s3.bwd m₂ (sep_mono_r s4.bwd h₂)) h₁)) hm')

private theorem ctStoreConst4K {p c0 c1 c2 c3 : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny p) H R] {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccStore4Leak p)) :
    wpGen ObsSem.ct Γ Q X (storeConst4K p c0 c1 c2 c3 k) m tr :=
  eccStoreConst4K_ct (split1_fwd hm) fun m' hm' => hk m' (split1_bwd_of hm hm')

private theorem ctCopy4K {dst src : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny dst) H R₁] [MemSplit (feAny src) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCopy4Leak dst src)) :
    wpGen ObsSem.ct Γ Q X (copy4K dst src k) m tr :=
  eccCopy4K_ct (split2_fwd hm) fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ctCopy4K_alias {p : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny p) H R] {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCopy4Leak p p)) :
    wpGen ObsSem.ct Γ Q X (copy4K p p k) m tr :=
  eccCopy4K_alias_ct (split1_fwd hm) fun m' hm' => hk m' (split1_bwd_of hm hm')

private theorem ctBinDisj {f : Sym} {out pa pb : BitVec 64} {H R₁ R₂ R₃ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂] [MemSplit (feAny pb) R₂ R₃]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ eccCall3Leak f out pa pb))
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      p256EccCtEnv.call f [i64, i64, i64] [] args m tr Q X := by exact fun _ _ _ _ _ h => h) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid3K f out pa pb k) m tr :=
  let h0 : (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R₃) m := split3_fwd hm
  ct_void_call (hf _ m _ _ _ (Or.inl ⟨R₃, h0, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' (hm' : (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R₃) m') => hk m' (split3_bwd_of hm hm')

private theorem ctBinAliasA {f : Sym} {pa pb : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny pa) H R₁] [MemSplit (feAny pb) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ eccCall3Leak f pa pa pb))
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      p256EccCtEnv.call f [i64, i64, i64] [] args m tr Q X := by exact fun _ _ _ _ _ h => h) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid3K f pa pa pb k) m tr :=
  let h0 : (feAny pa ⋆ feAny pb ⋆ R₂) m := split2_fwd hm
  ct_void_call (hf _ m _ _ _ (Or.inr <| Or.inl ⟨rfl, R₂, h0,
    fun _ h => ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' (hm' : (feAny pa ⋆ feAny pb ⋆ R₂) m') => hk m' (split2_bwd_of hm hm')

private theorem ctBinAliasB {f : Sym} {pa pb : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny pa) H R₁] [MemSplit (feAny pb) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ eccCall3Leak f pb pa pb))
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      p256EccCtEnv.call f [i64, i64, i64] [] args m tr Q X := by exact fun _ _ _ _ _ h => h) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid3K f pb pa pb k) m tr :=
  let h0 : (feAny pa ⋆ feAny pb ⋆ R₂) m := split2_fwd hm
  ct_void_call (hf _ m _ _ _ (Or.inr <| Or.inr <| Or.inl ⟨rfl, R₂, h0,
    fun _ h => ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' (hm' : (feAny pa ⋆ feAny pb ⋆ R₂) m') => hk m' (split2_bwd_of hm hm')

private theorem ctBinAliasAB {f : Sym} {pa : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny pa) H R]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ eccCall3Leak f pa pa pa))
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      p256EccCtEnv.call f [i64, i64, i64] [] args m tr Q X := by exact fun _ _ _ _ _ h => h) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid3K f pa pa pa k) m tr :=
  let h0 : (feAny pa ⋆ R) m := split1_fwd hm
  ct_void_call (hf _ m _ _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, R, h0,
    fun _ h => ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' (hm' : (feAny pa ⋆ R) m') => hk m' (split1_bwd_of hm hm')

private theorem ctBinSameIn {f : Sym} {out pa : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ eccCall3Leak f out pa pa))
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      p256EccCtEnv.call f [i64, i64, i64] [] args m tr Q X := by exact fun _ _ _ _ _ h => h) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid3K f out pa pa k) m tr :=
  let h0 : (feAny out ⋆ feAny pa ⋆ R₂) m := split2_fwd hm
  ct_void_call (hf _ m _ _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, R₂, h0,
    fun _ h => ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' (hm' : (feAny out ⋆ feAny pa ⋆ R₂) m') => hk m' (split2_bwd_of hm hm')

private theorem ctUnDisj {f : Sym} {out pa : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ eccCall2Leak f out pa))
    (hf : ∀ args m tr Q X, feUnCtSpec args m tr Q X →
      p256EccCtEnv.call f [i64, i64] [] args m tr Q X := by exact fun _ _ _ _ _ h => h) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid2K f out pa k) m tr :=
  let h0 : (feAny out ⋆ feAny pa ⋆ R₂) m := split2_fwd hm
  ct_void_call (hf _ m _ _ _ (Or.inl ⟨R₂, h0, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' (hm' : (feAny out ⋆ feAny pa ⋆ R₂) m') => hk m' (split2_bwd_of hm hm')

private theorem ctUnAlias {f : Sym} {pa : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny pa) H R]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ eccCall2Leak f pa pa))
    (hf : ∀ args m tr Q X, feUnCtSpec args m tr Q X →
      p256EccCtEnv.call f [i64, i64] [] args m tr Q X := by exact fun _ _ _ _ _ h => h) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid2K f pa pa k) m tr :=
  let h0 : (feAny pa ⋆ R) m := split1_fwd hm
  ct_void_call (hf _ m _ _ _ (Or.inr ⟨rfl, R, h0,
    fun _ h => ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' (hm' : (feAny pa ⋆ R) m') => hk m' (split1_bwd_of hm hm')

private theorem callCtSelDisj
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p256_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {out cond pa pb : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R) m)
    (hk : ∀ m', (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCallSelLeak out pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid4K "p256_selectznz" out cond pa pb k) m tr :=
  ct_void_call (hSel _ m _ _ _ (Or.inl ⟨R, hm, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩)) hk

private theorem callCtSelAliasA
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p256_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {cond pa pb : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (feAny pa ⋆ feAny pb ⋆ R) m)
    (hk : ∀ m', (feAny pa ⋆ feAny pb ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCallSelLeak pa pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid4K "p256_selectznz" pa cond pa pb k) m tr :=
  ct_void_call (hSel _ m _ _ _ (Or.inr <| Or.inl ⟨rfl, R, hm, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩)) hk

private theorem pointSelectK_ct_disj
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p256_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {out cond pa pb : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (jacAny out ⋆ jacAny pa ⋆ jacAny pb ⋆ R) m)
    (hk : ∀ m', (jacAny out ⋆ jacAny pa ⋆ jacAny pb ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccPointSelLeak out pa pb)) :
    wpGen ObsSem.ct Γ Q X (pointSelectK out cond pa pb k) m tr := by
  unfold pointSelectK
  rw [jacAny_eq out, jacAny_eq pa, jacAny_eq pb] at hm
  refine callCtSelDisj hSel (split3_fwd hm) fun _ hm' => ?_
  have hm := split3_bwd_of hm hm'
  refine ct_offsetK_step out 32#64 _ <| ct_offsetK_step pa 32#64 _ <| ct_offsetK_step pb 32#64 _ ?_
  refine callCtSelDisj hSel (split3_fwd hm) fun _ hm' => ?_
  have hm := split3_bwd_of hm hm'
  refine ct_offsetK_step out 64#64 _ <| ct_offsetK_step pa 64#64 _ <| ct_offsetK_step pb 64#64 _ ?_
  refine callCtSelDisj hSel (split3_fwd hm) fun m' hm' => ?_
  have h := hk m' (by rw [jacAny_eq out, jacAny_eq pa, jacAny_eq pb]; exact split3_bwd_of hm hm')
  dsimp only [eccPointSelLeak] at h
  simpa only [List.append_assoc] using h

private theorem pointSelectK_ct_aliasA
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p256_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {cond pa pb : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (jacAny pa ⋆ jacAny pb ⋆ R) m)
    (hk : ∀ m', (jacAny pa ⋆ jacAny pb ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccPointSelLeak pa pa pb)) :
    wpGen ObsSem.ct Γ Q X (pointSelectK pa cond pa pb k) m tr := by
  unfold pointSelectK
  rw [jacAny_eq pa, jacAny_eq pb] at hm
  refine callCtSelAliasA hSel (split2_fwd hm) fun _ hm' => ?_
  have hm := split2_bwd_of hm hm'
  refine ct_offsetK_step pa 32#64 _ <| ct_offsetK_step pa 32#64 _ <| ct_offsetK_step pb 32#64 _ ?_
  refine callCtSelAliasA hSel (split2_fwd hm) fun _ hm' => ?_
  have hm := split2_bwd_of hm hm'
  refine ct_offsetK_step pa 64#64 _ <| ct_offsetK_step pa 64#64 _ <| ct_offsetK_step pb 64#64 _ ?_
  refine callCtSelAliasA hSel (split2_fwd hm) fun m' hm' => ?_
  have h := hk m' (by rw [jacAny_eq pa, jacAny_eq pb]; exact split2_bwd_of hm hm')
  dsimp only [eccPointSelLeak] at h
  simpa only [List.append_assoc] using h

private theorem ctFeSqrN {px n : BitVec 64} {H R : Mem 64 → Prop} [MemSplit (feAny px) H R]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ feSqrNCallLeak px n.toNat))
    (hn : 1 ≤ n.toNat := by decide) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid2ImmK "p256_fe_sqr_n" px n k) m tr :=
  let h0 : (feAny px ⋆ R) m := split1_fwd hm
  ct_void_call (Γ := p256EccCtEnv) (P := feAny px ⋆ R)
    ⟨hn, R, h0, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩
    fun m' (hm' : (feAny px ⋆ R) m') => hk m' (split1_bwd_of hm hm')

end CtSteps

/-- `ObsSem.ct` contract for `p256_fe_sqr_n(px, n)` (`n` public, limbs secret). -/
public theorem p256FeSqrN_ct_ok :
    ∀ args m tr Q X, feSqrNCtSpec args m tr Q X →
      p256FeSqrN.wpGen ObsSem.ct p256EccCtEnv args m tr Q X := by
  rintro ⟨px, n, ⟨⟩⟩ m tr Q X ⟨hn, R, hm, hk⟩
  dsimp only [Func.wpGen, p256FeSqrN]
  refine wpGen_ct_loop_break
    (BrkPost := fun _ m' tr' => (feAny px ⋆ R) m' ∧ tr' = tr ++ feSqrNBodyLeak px n.toNat)
    (Inv := fun r (cnt, ()) m' tr' =>
      r = cnt.toNat ∧ 1 ≤ cnt.toNat ∧ (feAny px ⋆ R) m' ∧
      tr' ++ feSqrNBodyLeak px cnt.toNat = tr ++ feSqrNBodyLeak px n.toNat)
    ?_ ?_ ?_
  · rintro _ ⟨⟩ m' tr' ⟨hm', rfl⟩; exact hk m' hm'
  · rintro B L _ ⟨cnt, ⟨⟩⟩ m' tr' hB hL ⟨rfl, hcnt, hm', htr⟩
    dsimp only [Blocks.get]
    refine ctUnAlias hm' fun m1 hm1 => ?_
    refine ct_sub_step cnt 1#64 _ <| ct_cnel_step (cnt - 1#64) 0#64 _ ⟨fun hne => ?_, fun hze => ?_⟩
    · have ⟨hpos, hge2⟩ := bv_sub1_pos hcnt (of_decide_eq_true hne)
      have hstep : feSqrNBodyLeak px cnt.toNat =
          eccCall2Leak "p256_sqr" px px ++ [.branch true] ++ feSqrNBodyLeak px (cnt.toNat - 1) := by
        obtain ⟨k, hkEq⟩ : ∃ k, cnt.toNat = k + 2 := ⟨cnt.toNat - 2, (Nat.sub_add_cancel hge2).symm⟩
        rw [hkEq]; rfl
      rw [hne]
      exact hL (cnt - 1#64).toNat (cnt - 1#64, ()) m1 _
        (bv_sub1_toNat hcnt ▸ Nat.sub_lt hcnt (by decide))
        ⟨rfl, hpos, hm1, by rw [bv_sub1_toNat hcnt, ← htr, hstep]; simp only [List.append_assoc]⟩
    · have hcnt1 := bv_sub1_eq_one hcnt
        (Classical.not_not.mp (of_decide_eq_false (by simpa using hze)))
      have hstep : feSqrNBodyLeak px cnt.toNat =
          eccCall2Leak "p256_sqr" px px ++ [.branch false] := by
        rw [hcnt1]; rfl
      rw [hze]; exact hB () m1 _ ⟨hm1, by rw [← htr, hstep]; simp only [List.append_assoc]⟩
  · intro _ L _ hL
    exact hL n.toNat (n, ()) m tr ⟨rfl, hn, hm, rfl⟩

/-- Shared 31-step CT core for `p256_fe_inv(out, pa, ws)` up to the final multiply. -/
private theorem p256FeInv_ct_gen {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} {out pa ws : BitVec 64} {R : Mem 64 → Prop}
    (hm : (feAny pa ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (feAny pa ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p256EccCtEnv Q X (callVoid3K "p256_mul" out (ws + 160#64) pa (.ret ())) m'
        (tr ++ feInvCoreLeak pa ws)) :
    p256FeInv.wpGen ObsSem.ct p256EccCtEnv (out, pa, ws, ()) m tr Q X := by
  rw [wsMem_6_eq] at hm
  dsimp only [Func.wpGen, p256FeInv]
  refine ct_offsetK_step ws 0#64 _ <| ct_offsetK_step ws 32#64 _ <| ct_offsetK_step ws 64#64 _ <|
    ct_offsetK_step ws 96#64 _ <| ct_offsetK_step ws 128#64 _ <| ct_offsetK_step ws 160#64 _ ?_
  rw [BitVec.add_zero]
  refine ctUnDisj hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctCopy4K hm fun _ hm => ctFeSqrN hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctCopy4K hm fun _ hm => ctFeSqrN hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctCopy4K hm fun _ hm => ctFeSqrN hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctCopy4K hm fun _ hm => ctFeSqrN hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctCopy4K hm fun _ hm => ctFeSqrN hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctFeSqrN hm fun _ hm =>
    ctFeSqrN hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctFeSqrN hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctFeSqrN hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctFeSqrN hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctFeSqrN hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctFeSqrN hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctFeSqrN hm fun _ hm => ?_
  refine Eq.ndrec (motive := fun t => wpGen ObsSem.ct p256EccCtEnv Q X _ _ t)
    (hk _ (by rw [wsMem_6_eq]; exact hm)) ?_
  dsimp only [feInvCoreLeak]
  simp only [List.append_assoc,
    show (2#64 : BitVec 64).toNat = 2 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl,
    show (8#64 : BitVec 64).toNat = 8 from rfl, show (16#64 : BitVec 64).toNat = 16 from rfl,
    show (32#64 : BitVec 64).toNat = 32 from rfl, show (96#64 : BitVec 64).toNat = 96 from rfl]

/-- `ObsSem.ct` contract for `p256_fe_inv(out, pa, ws)`. -/
public theorem p256FeInv_ct_ok :
    ∀ args m tr Q X, feInvCtSpec args m tr Q X →
      p256FeInv.wpGen ObsSem.ct p256EccCtEnv args m tr Q X := by
  rintro ⟨out, pa, ws, ⟨⟩⟩ m tr Q X h
  dsimp only [feInvCtSpec] at h
  rcases h with ⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩
  · refine p256FeInv_ct_gen (R := feAny out ⋆ R) (by fperm hm) fun _ hm => ?_
    rw [wsMem_6_eq] at hm
    refine ctBinDisj hm fun _ hm => ?_
    dsimp only [wpGen]
    refine Eq.ndrec (motive := fun t => Q () _ t)
      (hk _ (by rw [wsMem_6_eq]; fperm hm)) ?_
    dsimp only [feInvBodyLeak]; simp only [List.append_assoc]
  · refine p256FeInv_ct_gen hm fun _ hm => ?_
    rw [wsMem_6_eq] at hm
    refine ctBinAliasB hm fun _ hm => ?_
    dsimp only [wpGen]
    refine Eq.ndrec (motive := fun t => Q () _ t)
      (hk _ (by rw [wsMem_6_eq]; exact hm)) ?_
    dsimp only [feInvBodyLeak]; simp only [List.append_assoc]

/-- Two-layout `ObsSem.ct` contract (`disjoint ∨ out = pp`) for `p256_point_neg(out, pp)`. -/
public theorem p256PointNeg_ct_ok :
    ∀ args m tr Q X, pointNegCtSpec args m tr Q X →
      p256PointNeg.wpGen ObsSem.ct p256EccCtEnv args m tr Q X := by
  rintro ⟨out, pp, ⟨⟩⟩ m tr Q X h
  dsimp only [pointNegCtSpec] at h
  rcases h with ⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩
  · dsimp only [Func.wpGen, p256PointNeg]
    rw [jacAny_eq out, jacAny_eq pp] at hm
    refine ctCopy4K hm fun _ hm => ?_
    refine ct_offsetK_step out 32#64 _ <| ct_offsetK_step pp 32#64 _ ?_
    refine ctUnDisj hm fun _ hm => ?_
    refine ct_offsetK_step out 64#64 _ <| ct_offsetK_step pp 64#64 _ ?_
    refine ctCopy4K hm fun _ hm => ?_
    dsimp only [wpGen]
    refine Eq.ndrec (motive := fun t => Q () _ t)
      (hk _ (by rw [jacAny_eq out, jacAny_eq pp]; exact hm)) ?_
    dsimp only [pointNegBodyLeak]; simp only [List.append_assoc]
  · dsimp only [Func.wpGen, p256PointNeg]
    rw [jacAny_eq out] at hm
    refine ctCopy4K_alias hm fun _ hm => ?_
    refine ct_offsetK_step out 32#64 _ <| ct_offsetK_step out 32#64 _ ?_
    refine ctUnAlias hm fun _ hm => ?_
    refine ct_offsetK_step out 64#64 _ <| ct_offsetK_step out 64#64 _ ?_
    refine ctCopy4K_alias hm fun _ hm => ?_
    dsimp only [wpGen]
    refine Eq.ndrec (motive := fun t => Q () _ t)
      (hk _ (by rw [jacAny_eq out]; exact hm)) ?_
    dsimp only [pointNegBodyLeak]; simp only [List.append_assoc]

/-- SmoothCT `Func.IsCT` contract for `p256_point_neg(out, pp)` across both disjoint and in-place
(`out = pp`) pointer layouts. -/
public theorem p256PointNeg_isCT :
    Func.IsCT (Pub := P256PointNegPub) (Sec := P256PointNegSec)
      p256EccCtEnv p256PointNeg
      (fun pub _ => (pub.out, pub.pp, ()))
      (fun _ sec => sec.m)
      p256PointNegValid
      p256PointNegPubLeak := by
  rintro ⟨out, pp⟩ ⟨R, m⟩ tr₀ h
  dsimp only [p256PointNegValid] at h
  rcases h with hm | ⟨rfl, hm⟩
  · refine p256PointNeg_ct_ok (out, pp, ()) m tr₀ _ _ ?_
    dsimp only [pointNegCtSpec]; exact Or.inl ⟨R, by fperm hm, fun _ _ => rfl⟩
  · refine p256PointNeg_ct_ok (out, out, ()) m tr₀ _ _ ?_
    dsimp only [pointNegCtSpec]; exact Or.inr ⟨rfl, R, hm, fun _ _ => rfl⟩

/-- Two-run DOIT constant-time noninterference for `p256_point_neg(out, pp)`. -/
public theorem p256PointNeg_ct_noninterference
    (pub : P256PointNegPub) (s₁ s₂ : P256PointNegSec)
    (h₁ : p256PointNegValid pub s₁) (h₂ : p256PointNegValid pub s₂) :
    ∃ L : LeakTrace,
      p256PointNeg.wpGen ObsSem.ct p256EccCtEnv (pub.out, pub.pp, ())
        s₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p256PointNeg.wpGen ObsSem.ct p256EccCtEnv (pub.out, pub.pp, ())
        s₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference p256PointNeg_isCT h₁ h₂

/-- Shared 24-step CT core for `p256_point_double(out, pp, ws)` up to the final 3 copies. -/
private theorem p256PointDouble_ct_gen {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} {out pp ws : BitVec 64} {R : Mem 64 → Prop}
    (hm : (jacAny pp ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacAny pp ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p256EccCtEnv Q X
        (copy4K out (ws + 64#64) <| offsetK out 32#64 fun outY =>
          copy4K outY (ws + 128#64) <| offsetK out 64#64 fun outZ =>
            copy4K outZ (ws + 160#64) (.ret ())) m'
        (tr ++ pointDoubleCoreLeak pp ws)) :
    p256PointDouble.wpGen ObsSem.ct p256EccCtEnv (out, pp, ws, ()) m tr Q X := by
  rw [jacAny_eq pp, wsMem_6_eq] at hm
  dsimp only [Func.wpGen, p256PointDouble]
  refine ct_offsetK_step pp 0#64 _ <| ct_offsetK_step pp 32#64 _ <| ct_offsetK_step pp 64#64 _ <|
    ct_offsetK_step ws 0#64 _ <| ct_offsetK_step ws 32#64 _ <| ct_offsetK_step ws 64#64 _ <|
    ct_offsetK_step ws 96#64 _ <| ct_offsetK_step ws 128#64 _ <| ct_offsetK_step ws 160#64 _ ?_
  rw [BitVec.add_zero, BitVec.add_zero]
  refine ctUnDisj hm fun _ hm => ctUnDisj hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctBinDisj hm fun _ hm => ctBinDisj hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctBinSameIn hm fun _ hm => ctBinAliasA hm fun _ hm => ctBinSameIn hm fun _ hm =>
    ctBinAliasAB hm fun _ hm => ctBinSameIn hm fun _ hm => ctUnDisj hm fun _ hm =>
    ctBinAliasA hm fun _ hm => ctBinDisj hm fun _ hm => ctUnAlias hm fun _ hm =>
    ctBinAliasA hm fun _ hm => ctBinAliasA hm fun _ hm => ctUnDisj hm fun _ hm =>
    ctBinAliasAB hm fun _ hm => ctBinAliasAB hm fun _ hm => ctBinAliasAB hm fun _ hm =>
    ctBinAliasA hm fun _ hm => ctBinAliasB hm fun _ hm => ctBinAliasA hm fun _ hm => ?_
  refine Eq.ndrec (motive := fun t => wpGen ObsSem.ct p256EccCtEnv Q X _ _ t)
    (hk _ (by rw [jacAny_eq pp, wsMem_6_eq]; exact hm)) ?_
  dsimp only [pointDoubleCoreLeak]; simp only [List.append_assoc]

private theorem p256PointDouble_copyOut_ct {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} {out pp ws : BitVec 64} {R : Mem 64 → Prop}
    (hm : (jacAny out ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacAny out ⋆ wsMem 6 ws ⋆ R) m' → Q () m' (tr ++ pointDoubleBodyLeak out pp ws)) :
    wpGen ObsSem.ct p256EccCtEnv Q X
      (copy4K out (ws + 64#64) <| offsetK out 32#64 fun outY =>
        copy4K outY (ws + 128#64) <| offsetK out 64#64 fun outZ =>
          copy4K outZ (ws + 160#64) (.ret ())) m
      (tr ++ pointDoubleCoreLeak pp ws) := by
  rw [jacAny_eq out, wsMem_6_eq] at hm
  refine ctCopy4K hm fun _ hm => ?_
  refine ct_offsetK_step out 32#64 _ ?_; refine ctCopy4K hm fun _ hm => ?_
  refine ct_offsetK_step out 64#64 _ ?_; refine ctCopy4K hm fun _ hm => ?_
  dsimp only [wpGen]
  refine Eq.ndrec (motive := fun t => Q () _ t)
    (hk _ (by rw [jacAny_eq out, wsMem_6_eq]; exact hm)) ?_
  dsimp only [pointDoubleBodyLeak]; simp only [List.append_assoc]

/-- `ObsSem.ct` contract for `p256_point_double(out, pp, ws)` (disjoint and `out = pp`). -/
public theorem p256PointDouble_ct_ok :
    ∀ args m tr Q X, pointDoubleCtSpec args m tr Q X →
      p256PointDouble.wpGen ObsSem.ct p256EccCtEnv args m tr Q X := by
  rintro ⟨out, pp, ws, ⟨⟩⟩ m tr Q X h
  dsimp only [pointDoubleCtSpec] at h
  rcases h with ⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩
  · exact p256PointDouble_ct_gen (R := jacAny out ⋆ R) (by fperm hm) fun _ hm =>
      p256PointDouble_copyOut_ct (R := jacAny pp ⋆ R) (by fperm hm) fun m' hm' =>
        hk m' (by fperm hm')
  · exact p256PointDouble_ct_gen hm fun _ hm => p256PointDouble_copyOut_ct hm hk

section CtEccCalls
variable {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
  {m : Mem 64} {tr : LeakTrace} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}

private theorem callCtPointDoubleDisj {out pp ws : BitVec 64}
    (hm : (jacAny out ⋆ jacAny pp ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacAny out ⋆ jacAny pp ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ pointDoubleCallLeak out pp ws)) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid3K "p256_point_double" out pp ws k) m tr :=
  ct_void_call (Or.inl ⟨R, hm, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩) hk

private theorem callCtPointDoubleAlias {pp ws : BitVec 64}
    (hm : (jacAny pp ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacAny pp ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ pointDoubleCallLeak pp pp ws)) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid3K "p256_point_double" pp pp ws k) m tr :=
  ct_void_call (Or.inr ⟨rfl, R, hm, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩) hk

private theorem callCtPointAddDisj {out pp pq ws : BitVec 64}
    (hm : (jacAny out ⋆ jacAny pp ⋆ jacAny pq ⋆ wsMem 12 ws ⋆ R) m)
    (hk : ∀ m', (jacAny out ⋆ jacAny pp ⋆ jacAny pq ⋆ wsMem 12 ws ⋆ R) m' →
      wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ pointAddCallLeak out pp pq ws)) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid4K "p256_point_add" out pp pq ws k) m tr :=
  ct_void_call ⟨R, hm, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩ hk

private theorem callCtFeInvDisj {out pa ws : BitVec 64}
    (hm : (feAny out ⋆ feAny pa ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (feAny out ⋆ feAny pa ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ feInvCallLeak out pa ws)) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid3K "p256_fe_inv" out pa ws k) m tr :=
  ct_void_call (Or.inl ⟨R, hm, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩) hk

private theorem callCtScalarmult {out pscalar ppt ws : BitVec 64}
    (hm : ((affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws) ⋆ R) m)
    (hk : ∀ m', ((affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws) ⋆ R) m' →
      wpGen ObsSem.ct p256EccCtEnv Q X k m'
        (tr ++ (.call "p256_scalarmult" :: p256ScalarmultPubLeak ⟨out, pscalar, ppt, ws⟩))) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid4K "p256_scalarmult" out pscalar ppt ws k) m tr :=
  ct_void_call ⟨R, hm, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩ hk

end CtEccCalls

private theorem p256PointAdd_core_ct {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} {out pp pq ws : BitVec 64} {R : Mem 64 → Prop}
    (hm : (jacAny pp ⋆ jacAny pq ⋆ wsMem 6 ws ⋆ jacAny (ws + 192#64) ⋆ R) m)
    (hk : ∀ c1 c2 c3 m',
      (jacAny pp ⋆ jacAny pq ⋆ wsMem 6 ws ⋆ jacAny (ws + 192#64) ⋆ R) m' →
      wpGen ObsSem.ct p256EccCtEnv Q X
        (pointSelectK (ws + 192#64) c1 (ws + 192#64) (ws + 288#64) <|
          pointSelectK (ws + 192#64) c2 (ws + 192#64) pp <|
          pointSelectK out c3 (ws + 192#64) pq (.ret ())) m'
        (tr ++
          eccCall2Leak "p256_sqr" ws (pp + 64#64) ++
          eccCall2Leak "p256_sqr" (ws + 32#64) (pq + 64#64) ++
          eccCall3Leak "p256_mul" (ws + 64#64) pp (ws + 32#64) ++
          eccCall3Leak "p256_mul" (ws + 96#64) pq ws ++
          eccCall3Leak "p256_mul" (ws + 32#64) (ws + 32#64) (pq + 64#64) ++
          eccCall3Leak "p256_mul" (ws + 128#64) (pp + 32#64) (ws + 32#64) ++
          eccCall3Leak "p256_mul" ws ws (pp + 64#64) ++
          eccCall3Leak "p256_mul" (ws + 160#64) (pq + 32#64) ws ++
          eccCall3Leak "p256_sub" ws (ws + 96#64) (ws + 64#64) ++
          eccCall3Leak "p256_sub" (ws + 32#64) (ws + 160#64) (ws + 128#64) ++
          eccLoad4Leak ws ++ eccLoad4Leak (ws + 32#64) ++
          eccLoad4Leak (pq + 64#64) ++ eccLoad4Leak (pp + 64#64) ++
          eccCall2Leak "p256_sqr" (ws + 96#64) ws ++
          eccCall3Leak "p256_mul" (ws + 160#64) ws (ws + 96#64) ++
          eccCall3Leak "p256_mul" (ws + 64#64) (ws + 64#64) (ws + 96#64) ++
          eccCall2Leak "p256_sqr" (ws + 96#64) (ws + 32#64) ++
          eccCall3Leak "p256_sub" (ws + 192#64) (ws + 96#64) (ws + 160#64) ++
          eccCall3Leak "p256_sub" (ws + 192#64) (ws + 192#64) (ws + 64#64) ++
          eccCall3Leak "p256_sub" (ws + 192#64) (ws + 192#64) (ws + 64#64) ++
          eccCall3Leak "p256_sub" (ws + 64#64) (ws + 64#64) (ws + 192#64) ++
          eccCall3Leak "p256_mul" (ws + 64#64) (ws + 32#64) (ws + 64#64) ++
          eccCall3Leak "p256_mul" (ws + 128#64) (ws + 128#64) (ws + 160#64) ++
          eccCall3Leak "p256_sub" (ws + 224#64) (ws + 64#64) (ws + 128#64) ++
          eccCall3Leak "p256_mul" (ws + 256#64) (pp + 64#64) (pq + 64#64) ++
          eccCall3Leak "p256_mul" (ws + 256#64) (ws + 256#64) ws)) :
    wpGen ObsSem.ct p256EccCtEnv Q X
      (offsetK pp 0#64 fun x1 => offsetK pp 32#64 fun y1 => offsetK pp 64#64 fun z1 =>
       offsetK pq 0#64 fun x2 => offsetK pq 32#64 fun y2 => offsetK pq 64#64 fun z2 =>
       offsetK ws 0#64 fun s0 => offsetK ws 32#64 fun s1 => offsetK ws 64#64 fun s2 =>
       offsetK ws 96#64 fun s3 => offsetK ws 128#64 fun s4 => offsetK ws 160#64 fun s5 =>
       offsetK ws 192#64 fun s6 => offsetK ws 224#64 fun s7 => offsetK ws 256#64 fun s8 =>
       callVoid2K "p256_sqr" s0 z1 <| callVoid2K "p256_sqr" s1 z2 <|
       callVoid3K "p256_mul" s2 x1 s1 <| callVoid3K "p256_mul" s3 x2 s0 <|
       callVoid3K "p256_mul" s1 s1 z2 <| callVoid3K "p256_mul" s4 y1 s1 <|
       callVoid3K "p256_mul" s0 s0 z1 <| callVoid3K "p256_mul" s5 y2 s0 <|
       callVoid3K "p256_sub" s0 s3 s2 <| callVoid3K "p256_sub" s1 s5 s4 <|
       isZero4K s0 fun hz => isZero4K s1 fun hr =>
       .let_ (Op.mk (.and i64) (.var hz, .var hr, ())) fun (hrz, ()) =>
       isZero4K z2 fun hz2 => isZero4K z1 fun hz1 =>
       callVoid2K "p256_sqr" s3 s0 <| callVoid3K "p256_mul" s5 s0 s3 <|
       callVoid3K "p256_mul" s2 s2 s3 <| callVoid2K "p256_sqr" s3 s1 <|
       callVoid3K "p256_sub" s6 s3 s5 <| callVoid3K "p256_sub" s6 s6 s2 <|
       callVoid3K "p256_sub" s6 s6 s2 <| callVoid3K "p256_sub" s2 s2 s6 <|
       callVoid3K "p256_mul" s2 s1 s2 <| callVoid3K "p256_mul" s4 s4 s5 <|
       callVoid3K "p256_sub" s7 s2 s4 <| callVoid3K "p256_mul" s8 z1 z2 <|
       callVoid3K "p256_mul" s8 s8 s0 <|
       pointSelectK s6 hrz s6 (ws + 288#64) <| pointSelectK s6 hz2 s6 pp <|
       pointSelectK out hz1 s6 pq (.ret ())) m tr := by
  rw [jacAny_eq pp, jacAny_eq pq, wsMem_6_eq, jacAny_eq (ws + 192#64)] at hm
  have h224 : (ws + 192#64) + 32#64 = ws + 224#64 := by rw [BitVec.add_assoc]; rfl
  have h256 : (ws + 192#64) + 64#64 = ws + 256#64 := by rw [BitVec.add_assoc]; rfl
  rw [h224, h256] at hm
  refine ct_offsetK_step pp 0#64 _ <| ct_offsetK_step pp 32#64 _ <| ct_offsetK_step pp 64#64 _ <|
    ct_offsetK_step pq 0#64 _ <| ct_offsetK_step pq 32#64 _ <| ct_offsetK_step pq 64#64 _ <|
    ct_offsetK_step ws 0#64 _ <| ct_offsetK_step ws 32#64 _ <| ct_offsetK_step ws 64#64 _ <|
    ct_offsetK_step ws 96#64 _ <| ct_offsetK_step ws 128#64 _ <| ct_offsetK_step ws 160#64 _ <|
    ct_offsetK_step ws 192#64 _ <| ct_offsetK_step ws 224#64 _ <| ct_offsetK_step ws 256#64 _ ?_
  rw [BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  refine ctUnDisj hm fun _ hm => ctUnDisj hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctBinDisj hm fun _ hm => ctBinAliasA hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctBinAliasA hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctBinDisj hm fun _ hm => ctBinDisj hm fun _ hm => ?_
  refine eccIsZero4K_ct (split1_fwd hm) fun _ => eccIsZero4K_ct (split1_fwd hm) fun _ =>
    ct_and_step _ _ _ <| eccIsZero4K_ct (split1_fwd hm) fun _ =>
    eccIsZero4K_ct (split1_fwd hm) fun _ => ?_
  refine ctUnDisj hm fun _ hm => ctBinDisj hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctUnDisj hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctBinAliasA hm fun _ hm => ctBinAliasA hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctBinAliasB hm fun _ hm => ctBinAliasA hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctBinDisj hm fun _ hm => ctBinAliasA hm fun _ hm => ?_
  refine Eq.ndrec (motive := fun t => wpGen ObsSem.ct p256EccCtEnv Q X _ _ t)
    (hk _ _ _ _ (by
      rw [jacAny_eq pp, jacAny_eq pq, wsMem_6_eq, jacAny_eq (ws + 192#64), h224, h256]
      exact hm)) ?_
  simp only [List.append_assoc]

/-- `ObsSem.ct` contract for `p256_point_add(out, pp, pq, ws)`. -/
public theorem p256PointAdd_ct_ok :
    ∀ args m tr Q X, pointAddCtSpec args m tr Q X →
      p256PointAdd.wpGen ObsSem.ct p256EccCtEnv args m tr Q X := by
  rintro ⟨out, pp, pq, ws, ⟨⟩⟩ m tr Q X ⟨R, hm, hk⟩
  dsimp only [Func.wpGen, p256PointAdd]
  refine ct_offsetK_step ws 288#64 _ ?_
  rw [wsMem_12_eq] at hm
  refine callCtPointDoubleDisj (split3_fwd hm) fun _ hm' => ?_
  have hm := split3_bwd_of hm hm'
  refine p256PointAdd_core_ct (split4_fwd hm) fun _ _ _ _ hm' => ?_
  have hm := split4_bwd_of hm hm'
  refine pointSelectK_ct_aliasA (fun _ _ _ _ _ h => h) (split2_fwd hm) fun _ hm' => ?_
  have hm := split2_bwd_of hm hm'
  refine pointSelectK_ct_aliasA (fun _ _ _ _ _ h => h) (split2_fwd hm) fun _ hm' => ?_
  have hm := split2_bwd_of hm hm'
  refine pointSelectK_ct_disj (fun _ _ _ _ _ h => h) (split3_fwd hm) fun m' hm' => ?_
  have hm := split3_bwd_of hm hm'
  dsimp only [wpGen]
  refine Eq.ndrec (motive := fun t => Q () m' t)
    (hk m' (by rw [wsMem_12_eq]; exact hm)) ?_
  dsimp only [pointAddBodyLeak]; simp only [List.append_assoc]

/-- Compositional `ObsSem.ct` contract (`scalarmultCtSpec`) for `p256_scalarmult`. -/
public theorem p256Scalarmult_ct_ok :
    ∀ args m tr Q X, scalarmultCtSpec args m tr Q X →
      p256Scalarmult.wpGen ObsSem.ct p256EccCtEnv args m tr Q X := by
  rintro ⟨out, pscalar, ppt, ws, ⟨⟩⟩ m tr₀ Q X h
  dsimp only [scalarmultCtSpec] at h
  rcases h with ⟨R, hm, hk⟩
  rw [wsMem_22_eq, wsMem_12_eq, wsMem_6_eq, affAny_eq ppt,
    jacAny_eq (ws + 384#64), jacAny_eq (ws + 480#64)] at hm
  dsimp only [Func.wpGen, p256Scalarmult]
  refine eccLoad4K_ct (split1_fwd hm) fun k0 k1 k2 k3 =>
    ct_add_step ws 384#64 _ <| ct_add_step ws 480#64 _ <|
    ct_add_step ws 576#64 _ <| ct_add_step ws 672#64 _ ?_
  refine ctStoreConst4K hm fun _ hm => ctBinDisj hm fun _ hm => ?_
  refine ct_add_step (ws + 384#64) 32#64 _ <| ct_add_step ppt 32#64 _ ?_
  refine ctBinDisj hm fun _ hm => ?_
  refine eccIsZero8K_ct (by rw [affAny_eq ppt]; exact split2_fwd hm) fun _ => ?_
  refine ctStoreConst4K hm fun _ hm => ctStoreConst4K hm fun _ hm => ?_
  refine ct_add_step (ws + 384#64) 64#64 _ ?_
  refine callCtSelDisj (fun _ _ _ _ _ h => h) (split3_fwd hm) fun _ hm' => ?_
  have hm := split3_bwd_of hm hm'
  refine ctStoreConst4K hm fun _ hm => ?_
  refine ct_add_step (ws + 480#64) 32#64 _ ?_; refine ctStoreConst4K hm fun _ hm => ?_
  refine ct_add_step (ws + 480#64) 64#64 _ ?_; refine ctStoreConst4K hm fun _ hm => ?_
  let FrameCt : Mem 64 → Prop := feAny (ws + 672#64) ⋆ feAny pscalar ⋆ affAny out ⋆ affAny ppt ⋆ R
  let trPre := tr₀ ++ eccLoad4Leak pscalar ++ eccStore4Leak (ws + 672#64) ++
    eccCall3Leak "p256_mul" (ws + 384#64) ppt (ws + 672#64) ++
    eccCall3Leak "p256_mul" (ws + 384#64 + 32#64) (ppt + 32#64) (ws + 672#64) ++
    eccLoad4Leak ppt ++ eccLoad4Leak (ppt + 32#64) ++ eccStore4Leak (ws + 672#64) ++
    eccStore4Leak ws ++ eccCallSelLeak (ws + 384#64 + 64#64) (ws + 672#64) ws ++
    eccStore4Leak (ws + 480#64) ++ eccStore4Leak (ws + 480#64 + 32#64) ++
    eccStore4Leak (ws + 480#64 + 64#64)
  refine wpGen_ct_loop_break
    (BrkPost := fun _ m' tr' =>
      (jacAny (ws + 480#64) ⋆ jacAny (ws + 384#64) ⋆ jacAny (ws + 576#64) ⋆
        wsMem 12 ws ⋆ FrameCt) m' ∧ tr' = trPre ++ scalarmultLoopLeak ws 256)
    (Inv := fun r (rem, ()) m' tr' =>
      r = rem.toNat ∧ 1 ≤ rem.toNat ∧ rem.toNat ≤ 256 ∧
      (jacAny (ws + 480#64) ⋆ jacAny (ws + 384#64) ⋆ jacAny (ws + 576#64) ⋆
        wsMem 12 ws ⋆ FrameCt) m' ∧
      tr' ++ scalarmultLoopLeak ws rem.toNat = trPre ++ scalarmultLoopLeak ws 256)
    ?_ ?_ ?_
  · rintro _ ⟨⟩ mEpi _ ⟨hm, rfl⟩
    dsimp only [Blocks.get]
    rw [wsMem_12_split6, jacAny_eq (ws + 480#64), jacAny_eq (ws + 576#64)] at hm
    dsimp only [FrameCt] at hm
    rw [affAny_eq out] at hm
    refine callCtFeInvDisj (split3_fwd hm) fun _ hm' => ?_
    have hm := split3_bwd_of hm hm'
    refine ct_add_step (ws + 576#64) 32#64 _ <| ct_add_step (ws + 576#64) 64#64 _ ?_
    refine ctUnDisj hm fun _ hm => ctBinDisj hm fun _ hm =>
      ctBinAliasB hm fun _ hm => ctBinAliasB hm fun _ hm =>
      ctStoreConst4K hm fun _ hm => ctBinDisj hm fun _ hm => ?_
    refine ct_add_step out 32#64 _ ?_; refine ctBinDisj hm fun _ hm => ?_
    dsimp only [wpGen]
    rw [← affAny_eq out, ← jacAny_eq (ws + 576#64),
      ← jacAny_eq (ws + 480#64), ← wsMem_12_split6] at hm
    refine Eq.ndrec (motive := fun t => Q () _ t) (hk _ (by
      rw [wsMem_22_eq]; fperm hm)) ?_
    dsimp only [p256ScalarmultPubLeak, trPre]; simp only [List.append_assoc]
  · rintro B L _ ⟨rem, ⟨⟩⟩ mCur trCur hB hL ⟨rfl, hrem1, hrem256, hmCur, htr⟩
    dsimp only [Blocks.get]
    refine ct_sub_step rem 1#64 _ <| eccExtractBit4K_ct k0 k1 k2 k3 (rem - 1#64) fun bit => ?_
    rw [wsMem_12_split6] at hmCur
    refine callCtPointDoubleAlias (split2_fwd hmCur) fun m1 hm1' => ?_
    have hm1 := split2_bwd_of hmCur hm1'
    rw [← wsMem_12_split6] at hm1
    refine callCtPointAddDisj (split4_fwd hm1) fun m2 hm2' => ?_
    have hm2 := split4_bwd_of hm1 hm2'
    refine pointSelectK_ct_aliasA (fun _ _ _ _ _ h => h) (split2_fwd hm2) fun m3 hm3' => ?_
    have hm3 := split2_bwd_of hm2 hm3'
    refine ct_cnel_step (rem - 1#64) 0#64 _ ⟨fun hne => ?_, fun hze => ?_⟩
    · have ⟨hpos, hge2⟩ := bv_sub1_pos hrem1 (of_decide_eq_true (by simpa using hne))
      have hcnt1 := bv_sub1_toNat hrem1
      have hstep : scalarmultLoopLeak ws rem.toNat =
          pointDoubleCallLeak (ws + 480#64) (ws + 480#64) ws ++
          pointAddCallLeak (ws + 576#64) (ws + 480#64) (ws + 384#64) ws ++
          eccPointSelLeak (ws + 480#64) (ws + 480#64) (ws + 576#64) ++ [.branch true] ++
          scalarmultLoopLeak ws (rem.toNat - 1) := by
        obtain ⟨k, hkEq⟩ : ∃ k, rem.toNat = k + 2 := ⟨rem.toNat - 2, (Nat.sub_add_cancel hge2).symm⟩
        rw [hkEq]; rfl
      rw [hne]
      exact hL (rem - 1#64).toNat (rem - 1#64, ()) m3 _
        (hcnt1 ▸ Nat.sub_lt hrem1 (by decide))
        ⟨rfl, hpos, hcnt1 ▸ Nat.le_trans (Nat.sub_le _ _) hrem256, hm3,
          by rw [hcnt1, ← htr, hstep]; simp only [List.append_assoc]⟩
    · have hcnt1 := bv_sub1_eq_one hrem1
        (Classical.not_not.mp (of_decide_eq_false (by simpa using hze)))
      have hstep : scalarmultLoopLeak ws rem.toNat =
          pointDoubleCallLeak (ws + 480#64) (ws + 480#64) ws ++
          pointAddCallLeak (ws + 576#64) (ws + 480#64) (ws + 384#64) ws ++
          eccPointSelLeak (ws + 480#64) (ws + 480#64) (ws + 576#64) ++ [.branch false] := by
        rw [hcnt1]; rfl
      rw [hze]
      exact hB () m3 _ ⟨hm3, by rw [← htr, hstep]; simp only [List.append_assoc]⟩
  · intro _ L _ hL
    rw [← jacAny_eq (ws + 480#64), ← jacAny_eq (ws + 384#64), ← affAny_eq ppt,
      ← wsMem_6_eq, ← wsMem_12_eq, ← wsMem_22_eq] at hm
    refine hL 256 (256#64, ()) _ _ ⟨rfl, by decide, by decide, ?_,
      by dsimp only [trPre]; simp [List.append_assoc]⟩
    dsimp only [FrameCt]; rw [wsMem_22_eq] at hm; fperm hm

/-- Full DOIT constant-time contract (`Func.IsCT`) for `p256_scalarmult(out, pscalar, ppt, ws)`:
proves the entire 256-iteration scalar multiplication + Fermat inversion trace depends **only**
on the 4 public buffer addresses `(out, pscalar, ppt, ws)` and never on the secret scalar or
secret curve point! -/
public theorem p256Scalarmult_isCT :
    Func.IsCT (Pub := P256ScalarmultPub) (Sec := P256ScalarmultSec)
      p256EccCtEnv p256Scalarmult
      (fun pub _ => (pub.out, pub.pscalar, pub.ppt, pub.ws, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.ks.length = 4 ∧
        (affAny pub.out ⋆ array64 pub.pscalar sec.ks ⋆ affAny pub.ppt ⋆
          wsMem 22 pub.ws ⋆ sec.R) sec.m)
      p256ScalarmultPubLeak := by
  rintro ⟨out, pscalar, ppt, ws⟩ ⟨ks, R, m⟩ tr₀ ⟨hks, hm⟩
  have hm1 : (feAny pscalar ⋆ (affAny out ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R)) m :=
    feAny_intro hks (by fperm hm)
  refine p256Scalarmult_ct_ok (out, pscalar, ppt, ws, ()) m tr₀ _ _ ?_
  dsimp only [scalarmultCtSpec]
  exact ⟨R, by fperm hm1, fun _ _ => rfl⟩

/-- Two-run DOIT constant-time noninterference (`Func.ct_noninterference`) for `p256_scalarmult`:
any two runs with identical public buffer pointers `(out, pscalar, ppt, ws)` and arbitrary secret
scalars and curve points produce the exact same observable leakage trace `L`. -/
public theorem p256Scalarmult_ct_noninterference
    (pub : P256ScalarmultPub) (s₁ s₂ : P256ScalarmultSec)
    (h₁ : s₁.ks.length = 4 ∧
      (affAny pub.out ⋆ array64 pub.pscalar s₁.ks ⋆ affAny pub.ppt ⋆
        wsMem 22 pub.ws ⋆ s₁.R) s₁.m)
    (h₂ : s₂.ks.length = 4 ∧
      (affAny pub.out ⋆ array64 pub.pscalar s₂.ks ⋆ affAny pub.ppt ⋆
        wsMem 22 pub.ws ⋆ s₂.R) s₂.m) :
    ∃ L : LeakTrace,
      p256Scalarmult.wpGen ObsSem.ct p256EccCtEnv (pub.out, pub.pscalar, pub.ppt, pub.ws, ())
        s₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p256Scalarmult.wpGen ObsSem.ct p256EccCtEnv (pub.out, pub.pscalar, pub.ppt, pub.ws, ())
        s₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference p256Scalarmult_isCT h₁ h₂

private theorem wsMem_24_split22 (p : BitVec 64) :
    wsMem 24 p = (affAny p ⋆ wsMem 22 (p + 64#64)) := by
  rw [wsMem_add 2 22 p]
  simp only [wsMem, affAny, sep_emp, sep_assoc]

/-- Compositional `ObsSem.ct` contract (`scalarmultBytesCtSpec`) for `p256_scalarmult_bytes`. -/
public theorem p256ScalarmultBytes_ct_ok :
    ∀ args m tr Q X, scalarmultBytesCtSpec args m tr Q X →
      p256ScalarmultBytes.wpGen ObsSem.ct p256EccCtEnv args m tr Q X := by
  rintro ⟨pscalar, slen, ppt, plen, pout, olen, ⟨⟩⟩ m tr Q X h
  dsimp only [scalarmultBytesCtSpec] at h
  rcases h with ⟨rfl, rfl, rfl, x, y, R, hm, hk⟩
  dsimp only [Func.wpGen, p256ScalarmultBytes]
  refine ct_ceql_self_jnz 32#64 _ _ <| ct_ceql_self_jnz 64#64 _ _ <| ct_ceql_self_jnz 768#64 _ _ ?_
  have hmX : (feMem ppt x ⋆ (feMem (ppt + 32#64) y ⋆ feAny pscalar ⋆ wsMem 24 pout ⋆ R)) m := by
    rw [affMem_eq ppt] at hm; fperm hm
  refine eccLoad4K_feMem_ct hmX fun x0 x1 x2 x3 hvx hltx => ?_
  refine eccLtP256K_true_ct (hvx.symm ▸ hltx) <| ct_jnz_true _ _ <| ct_add_step ppt 32#64 _ ?_
  have hmY : (feMem (ppt + 32#64) y ⋆ (feMem ppt x ⋆ feAny pscalar ⋆ wsMem 24 pout ⋆ R)) m := by
    fperm hmX
  refine eccLoad4K_feMem_ct hmY fun y0 y1 y2 y3 hvy hlty => ?_
  refine eccLtP256K_true_ct (hvy.symm ▸ hlty) <| ct_jnz_true _ _ <| ct_add_step pout 64#64 _ ?_
  have hmSM : ((affAny pout ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 (pout + 64#64)) ⋆ R) m := by
    rw [affMem_eq ppt, wsMem_24_split22] at hm
    rw [affAny_eq ppt]
    have h1 := sep_mono (P' := feAny ppt) (fun _ h => feMem_to_feAny h)
      (split1_fwd (A := feMem ppt x) hm)
    have h2 := sep_mono (P' := feAny (ppt + 32#64)) (fun _ h => feMem_to_feAny h)
      (split1_fwd (A := feMem (ppt + 32#64) y) h1)
    fperm h2
  refine callCtScalarmult hmSM fun m' hm' => ?_
  dsimp only [wpGen, vals, Arg.val]
  have hmPost : (feAny pscalar ⋆ affAny ppt ⋆ wsMem 24 pout ⋆ R) m' := by
    rw [wsMem_24_split22]; fperm hm'
  refine Eq.ndrec (motive := fun t => Q (1#64, ()) m' t) (hk m' hmPost) ?_
  dsimp only [p256ScalarmultBytesBodyLeak]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem scalarmultBytesValid_to_ctMem {pub : P256ScalarmultBytesPub}
    {sec : P256ScalarmultBytesSec} (hv : p256ScalarmultBytesValid pub sec) :
    (feAny pub.pscalar ⋆
      affMem pub.ppt (littleEndian (sec.ptBs.take 32)) (littleEndian (sec.ptBs.drop 32)) ⋆
      wsMem 24 pub.pout ⋆ sec.R) sec.m := by
  rcases hv with ⟨hs32, hp64, ho768, hxLt, hyLt, hm⟩
  have h1 : (feAny pub.pscalar ⋆ (Eq (sec.ptBs.At pub.ppt) ⋆
      Eq (sec.out0.At pub.pout) ⋆ sec.R)) sec.m :=
    sep_mono_left (fun _ => eq_At_to_feAny hs32) (by fperm hm)
  have h2 : (wsMem 24 pub.pout ⋆ (feAny pub.pscalar ⋆
      Eq (sec.ptBs.At pub.ppt) ⋆ sec.R)) sec.m :=
    sep_mono_left (P := Eq (sec.out0.At pub.pout))
      (fun _ => eq_At_to_wsMem 24 pub.pout sec.out0 ho768 (by decide)) (by fperm h1)
  have hptSplit := eq_At_64_split (p := pub.ppt) hp64
  have hxVal := limbsVal_decodeLimbs64_32 (bs := sec.ptBs.take 32)
    (List.length_take_of_le (hp64.symm ▸ by decide))
  have hyVal := limbsVal_decodeLimbs64_32 (bs := sec.ptBs.drop 32)
    (by rw [List.length_drop, hp64])
  have h3 : ((array64 pub.ppt (decodeLimbs64 4 (sec.ptBs.take 32)) ⋆
      array64 (pub.ppt + 32#64) (decodeLimbs64 4 (sec.ptBs.drop 32))) ⋆
      (feAny pub.pscalar ⋆ wsMem 24 pub.pout ⋆ sec.R)) sec.m := by
    rw [hptSplit] at h2; fperm h2
  have h4 := sep_mono_left
    (P' := affMem pub.ppt (littleEndian (sec.ptBs.take 32)) (littleEndian (sec.ptBs.drop 32)))
    (fun _ => Std.ExtHashMap.sep_mono
      (P' := feMem pub.ppt (littleEndian (sec.ptBs.take 32)))
      (Q' := feMem (pub.ppt + 32#64) (littleEndian (sec.ptBs.drop 32)))
      (fun _ hx => ⟨_, decodeLimbs64_length 4 _, hxVal, hxLt, hx⟩)
      (fun _ hy => ⟨_, decodeLimbs64_length 4 _, hyVal, hyLt, hy⟩)) h3
  fperm h4

/-- SmoothCT `Func.IsCT` contract for the exported 6-arg wrapper `p256_scalarmult_bytes`:
on all valid-length (`32, 64, 768`) canonical curve-point (`x, y < p256`) calls, the observable
leakage trace depends strictly on the public buffer pointers `(pscalar, ppt, pout)`. -/
public theorem p256ScalarmultBytes_isCT :
    Func.IsCT (Pub := P256ScalarmultBytesPub) (Sec := P256ScalarmultBytesSec)
      p256EccCtEnv p256ScalarmultBytes
      (fun pub _ => (pub.pscalar, 32#64, pub.ppt, 64#64, pub.pout, 768#64, ()))
      (fun _ sec => sec.m)
      p256ScalarmultBytesValid
      p256ScalarmultBytesPubLeak := by
  rintro pub sec tr₀ hv
  exact p256ScalarmultBytes_ct_ok _ sec.m tr₀ _ _
    ⟨rfl, rfl, rfl, _, _, sec.R, scalarmultBytesValid_to_ctMem hv, fun _ _ => rfl⟩

/-- Two-run DOIT constant-time noninterference for `p256_scalarmult_bytes` across arbitrary secret
scalars and secret canonical curve points. -/
public theorem p256ScalarmultBytes_ct_noninterference
    (pub : P256ScalarmultBytesPub) (s₁ s₂ : P256ScalarmultBytesSec)
    (h₁ : p256ScalarmultBytesValid pub s₁) (h₂ : p256ScalarmultBytesValid pub s₂) :
    ∃ L : LeakTrace,
      p256ScalarmultBytes.wpGen ObsSem.ct p256EccCtEnv
        (pub.pscalar, 32#64, pub.ppt, 64#64, pub.pout, 768#64, ())
        s₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p256ScalarmultBytes.wpGen ObsSem.ct p256EccCtEnv
        (pub.pscalar, 32#64, pub.ppt, 64#64, pub.pout, 768#64, ())
        s₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference p256ScalarmultBytes_isCT h₁ h₂

/-- Conjoined functional correctness + DOIT constant-time theorem for `p256_scalarmult_bytes`
via `Func.wp_and_ct_conj` (`ObsSem.plain.prod ObsSem.ct`). -/
public theorem p256ScalarmultBytes_functional_and_ct
    (pub : P256ScalarmultBytesPub) (sec : P256ScalarmultBytesSec)
    (hv : p256ScalarmultBytesValid pub sec) :
    p256ScalarmultBytes.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv p256EccEnv).Prod p256EccCtEnv)
      (pub.pscalar, 32#64, pub.ppt, 64#64, pub.pout, 768#64, ())
      sec.m ((), [])
      (fun (rc, ()) m' w =>
        rc = 1#64 ∧
        (∃ outBs : List UInt8, outBs.length = 768 ∧
          outBs.take 64 = p256ScalarMulBytes sec.sBs sec.ptBs ∧
          (Eq (outBs.At pub.pout) ⋆ Eq (sec.sBs.At pub.pscalar) ⋆
            Eq (sec.ptBs.At pub.ppt) ⋆ sec.R) m') ∧
        w.2 = p256ScalarmultBytesPubLeak pub)
      (fun _ _ _ _ _ => False) := by
  have ⟨hs32, hp64, ho768, hxLt, hyLt, hm⟩ := hv
  have hsLe : sec.sBs.length ≤ maxNativeArenaBytes := by
    rw [hs32]; unfold maxNativeArenaBytes; decide
  have hpLe : sec.ptBs.length ≤ maxNativeArenaBytes := by
    rw [hp64]; unfold maxNativeArenaBytes; decide
  have hoLe : sec.out0.length ≤ maxNativeArenaBytes := by
    rw [ho768]; unfold maxNativeArenaBytes; decide
  have hwp := p256ScalarmultBytes_correct p256EccEnv (fun _ _ _ _ h => h)
    (pub.pscalar, 32#64, pub.ppt, 64#64, pub.pout, 768#64, ()) sec.m
    (fun (rc, ()) m' =>
      rc = 1#64 ∧ ∃ outBs : List UInt8, outBs.length = 768 ∧
        outBs.take 64 = p256ScalarMulBytes sec.sBs sec.ptBs ∧
        (Eq (outBs.At pub.pout) ⋆ Eq (sec.sBs.At pub.pscalar) ⋆
          Eq (sec.ptBs.At pub.ppt) ⋆ sec.R) m')
    (fun _ _ _ _ => False)
    ⟨sec.sBs, sec.ptBs, sec.out0, sec.R, hsLe, hpLe, hoLe, hm,
      by rw [hs32], by rw [hp64], by rw [ho768],
      fun rc outBs m' houtLen _ hiff hval _ hm' => by
        have hrc : rc = 1#64 := hiff.mpr ⟨hs32, hp64, ho768, hxLt, hyLt⟩
        exact ⟨hrc, outBs, houtLen.trans ho768, hval hrc, hm'⟩⟩
  have hct := p256ScalarmultBytes_isCT pub sec [] hv
  have hcomb := Func.wp_and_ct_conj p256ScalarmultBytes_wf hwp (by simpa using hct)
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) p256ScalarmultBytes_wf
    (fun (rc, ()) m' w ⟨⟨hrc, hout⟩, htr⟩ => ⟨hrc, hout, htr⟩)
    (fun _ _ _ _ _ ⟨hf, _⟩ => False.elim hf) hcomb

private theorem ctEnvOfEntries_only_sigs
    (entries : List (Σ as rs, Sym × SpecG LeakTrace as rs))
    (f : Sym) (as rs : List Ty) {xs m tr Q X}
    (h : (ctEnvOfEntries entries).call f as rs xs m tr Q X) :
    (f, as, rs) ∈ entries.map (fun e => (e.2.2.1, e.1, e.2.1)) := by
  induction entries with
  | nil => exact False.elim h
  | cons e rest ih =>
    rcases e with ⟨as₀, rs₀, name, spec⟩
    dsimp only [ctEnvOfEntries, List.foldr] at h
    by_cases hf : f = name
    · subst hf; rw [ite_eq_left rfl] at h
      by_cases has : as₀ = as
      · subst has; rw [dite_eq_left rfl] at h
        by_cases hrs : rs₀ = rs
        · subst hrs; exact List.Mem.head _
        · rw [dite_eq_right hrs] at h; exact List.Mem.tail _ (ih h)
      · rw [dite_eq_right has] at h; exact List.Mem.tail _ (ih h)
    · rw [ite_eq_right hf] at h; exact List.Mem.tail _ (ih h)

/-- Every specification in `p256EccCtEnv` belongs to one of the 13 declared functions of
`p256EccMod` (`0` unproved external or undeclared environment assumptions). -/
public theorem p256EccCtEnv_only_mod_sigs :
    ∀ f as rs xs m tr Q X, p256EccCtEnv.call f as rs xs m tr Q X →
      (f, as, rs) ∈ p256EccMod.sigs :=
  fun f as rs _ _ _ _ _ hc => ctEnvOfEntries_only_sigs p256EccCtEntries f as rs hc

private theorem moduleOkG_of_moduleOk {W : Type} {S : ObsSem W} {Γ₀ : Env} {Γ : WpEnvG W}
    {M : Module} (hM : ModuleOk Γ₀ M)
    (hwp : ∀ fn ∈ M.fns, ∀ xs m w Q X,
      Γ.call fn.name fn.as fn.rs xs m w Q X → Func.wpGen S Γ fn.body xs m w Q X) :
    ModuleOkG S Γ M where
  nodup := hM.nodup
  fnsOk pre fn post hsplit :=
    have hok := hM.fnsOk pre fn post hsplit
    ⟨hok.1, hok.2.1, hwp fn (hsplit ▸ List.mem_append_right _ (List.Mem.head _))⟩

/-- Closed 13-function `ModuleOkG ObsSem.ct p256EccCtEnv p256EccMod` certificate:
discharges every function in `p256EccMod` (`p256_mul` through `p256_scalarmult_bytes`) in
topological call order with zero unclosed `p256EccCtEnv` hypotheses (`<= std3`). -/
public theorem p256EccMod_ct_ok : ModuleOkG ObsSem.ct p256EccCtEnv p256EccMod :=
  moduleOkG_of_moduleOk p256EccMod_ok (by
    simp only [p256EccMod, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨p256Mul_ct_ok p256EccCtEnv, p256Sqr_ct_ok p256EccCtEnv, p256Add_ct_ok p256EccCtEnv,
      p256Sub_ct_ok p256EccCtEnv, p256Opp_ct_ok p256EccCtEnv, p256Selectznz_ct_ok p256EccCtEnv,
      p256FeSqrN_ct_ok, p256FeInv_ct_ok, p256PointNeg_ct_ok, p256PointDouble_ct_ok,
      p256PointAdd_ct_ok, p256Scalarmult_ct_ok, p256ScalarmultBytes_ct_ok⟩)

end LeanQbe.T.Examples.FiatCrypto.P256Ecc
