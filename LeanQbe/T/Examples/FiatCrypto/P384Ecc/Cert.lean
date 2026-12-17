module

public import LeanQbe.T.Examples.FiatCrypto.P384Ecc.Proofs
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# NIST P-384 ECC Portable `QbeUnit`, Closed `ModuleOkG ObsSem.ct`, `NativeProc`, & Dual-Arch Cert

Arch-free (`0` `Amd64`/`Arm64` imports, `<= std3`, `0` `sorry`) packaging of the verified
13-function constant-time NIST P-384 ECC module `p384EccMod`:
1. **`p384EccUnit` & `p384EccInterpReal`**: verified `QbeUnit` and `InterpRealization`.
2. **`p384ScalarmultProc` (`p384Scalarmult_callSpec`)**: arch-free `NativeProc` for
   `p384_scalarmult_bytes` reading `(scalar48, point96)` with an 1152-byte scratch buffer and
   reading back the 96-byte canonical affine output `#[(0, 96)]`.
3. **Arch-parametric `Realization sem p384EccUnit` lifts & `DualArchP384EccCert`**:
   closed `CodeImage.Spec`, non-vacuity, totality, exact determinism, and byte-for-byte
   cross-architecture agreement (`obsX = obsA`) between x86-64 and AArch64 `byteSem`.
4. **Closed DOIT constant-time module soundness (`p384EccMod_ct_ok : ModuleOkG ObsSem.ct
   p384EccCtEnv p384EccMod`)**: discharges all 13/13 functions in `p384EccMod` using pure 1-step
   structural `Nat.rec` (`0` `._unsafe_rec`, all guarded by `#assert_std3`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.FiatCrypto.P384Ecc

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat
open LeanQbe.T.Examples.FiatCrypto.P384Curve448
open scoped LeanQbe.T.FC

/-! ## 1. Verified `QbeUnit` & `InterpRealization` -/

@[expose] public section

/-- Verified 13-function QBE unit for constant-time NIST P-384 ECC. -/
def p384EccUnit : QbeUnit :=
  ⟨p384EccMod, p384EccEnv, p384EccMod_ok⟩

/-- Certified interpreter realization of `p384EccUnit`. -/
@[interp_realization] def p384EccInterpReal : InterpRealization p384EccUnit :=
  InterpRealization.ofUnit p384EccUnit rfl

/-! ## 2. Arch-Free `NativeProc` & `QbeCallSpec` (`p384ScalarmultProc`) -/

/-- 6-argument C ABI `(pscalar, slen, ppt, plen, pout, olen) -> rc` with one 1152-byte zeroed
scratch buffer (`96` B affine output + `1056` B workspace) and 96-byte output readback. -/
def p384ScalarmultAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
    #[1152] #[(0, 96)]

/-- Decidable length-only arena domain (`slen + plen + 1152 ≤ 2^40`). -/
def p384ScalarmultDom : NativeDom :=
  nativeArenaDom p384ScalarmultAbi maxNativeArenaBytes

/-- Exact NIST P-384 functional postcondition for `p384_scalarmult_bytes`. -/
def p384ScalarmultPost : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 96 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ((h : 1 < ins.size) →
    (obs.rc = 1#64 ↔
      ins[0].length = 48 ∧ ins[1].length = 96 ∧
      littleEndian (ins[1].take 48) < p384 ∧ littleEndian (ins[1].drop 48) < p384)) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 48 ∧ ins[1].length = 96 ∧
    littleEndian (ins[1].take 48) < p384 ∧ littleEndian (ins[1].drop 48) < p384 ∧
    obs.outs = #[p384ScalarMulBytes ins[0] ins[1]]) ∧
  (obs.rc = 0#64 → obs.outs = #[List.replicate 96 0])

/-- Arch-free dual-architecture certificate pairing an x86-64 `byteSem` realization and an
AArch64 `byteSem` realization of `p384EccUnit`. -/
structure DualArchP384EccCert (x64Sem arm64Sem : NativeSem) where
  hx64Arch : x64Sem.arch = .x86_64
  harm64Arch : arm64Sem.arch = .aarch64
  x64Real : Realization x64Sem p384EccUnit
  arm64Real : Realization arm64Sem p384EccUnit
  hx64Bytes : "p384_scalarmult_bytes" ∈ x64Real.exports
  harm64Bytes : "p384_scalarmult_bytes" ∈ arm64Real.exports

end

public theorem p384EccMod_externs : p384EccMod.externs = [] := rfl

public theorem p384ScalarmultFn_mem : p384ScalarmultFn ∈ p384EccMod.fns := by
  dsimp only [p384EccMod]
  repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

public theorem p384ScalarmultBytesFn_mem : p384ScalarmultBytesFn ∈ p384EccMod.fns := by
  dsimp only [p384EccMod]
  repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

private theorem len01_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem p384Ecc_arena_unpack {ins : NativeInputs}
    (hdom : p384ScalarmultDom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[1152])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 p1 b1 inRest p2 b2,
      inBufs = (p0, b0) :: (p1, b1) :: inRest ∧
      scrBufs = [(p2, b2)] ∧
      b0.length ≤ maxNativeArenaBytes ∧ b1.length ≤ maxNativeArenaBytes ∧
      (∃ h : 1 < ins.size, b0 = ins[0] ∧ b1 = ins[1]) ∧
      b2 = List.replicate 1152 0 ∧
      (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m := by
  have hdom' : p384ScalarmultAbi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        p384ScalarmultAbi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + 1152 ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    dsimp only [p384ScalarmultAbi, NativeAbi.ofArgs] at hx
    simpa only [List.toList_toArray, List.sum_cons, List.sum_nil, Nat.add_zero] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, p384ScalarmultAbi, NativeAbi.ofArgs] at hwfAbi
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
      have hb2 : b2 = List.replicate 1152 0 := hscrEq 0 (by simp)
      have htl : 2 ≤ ins.toList.length := by simpa using hinsLen
      have h0tl : 0 < ins.toList.length := Nat.lt_of_lt_of_le (by decide) htl
      have h1tl : 1 < ins.toList.length := htl
      have hpair : (ins.toList[0]'h0tl).length + (ins.toList[1]'h1tl).length ≤
          (ins.toList.map List.length).sum :=
        len01_le_sum (xs := ins.toList) htl
      have hsumLe : (ins.toList.map List.length).sum ≤ maxNativeArenaBytes :=
        Nat.le_trans (Nat.le_add_right _ 1152) hsum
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

private theorem arenaReadsOuts_prefix96 {m' : Mem 64} {p2 : BitVec 64} {b2 outBs : List UInt8}
    {R : Mem 64 → Prop} (hlen : outBs.length = 1152) (hm' : (Eq (outBs.At p2) ⋆ R) m') :
    ArenaReadsOuts m' [(p2, b2)] #[(0, 96)] #[outBs.take 96] := by
  have h1 : (outBs.take 96).length = 96 := List.length_take_of_le (hlen.symm ▸ by decide)
  have h2 : (outBs.drop 96).length = 1056 := by rw [List.length_drop, hlen]
  have hsplit : Eq (outBs.At p2) =
      (Eq ((outBs.take 96).At p2) ⋆ Eq ((outBs.drop 96).At (p2 + 96#64))) := by
    conv => lhs; rw [← List.take_append_drop 96 outBs]
    rw [Mem.At_append_sep (outBs.take 96) (outBs.drop 96) p2 (by rw [h1, h2]; decide), h1]
  rw [hsplit] at hm'
  have hmPref : (Eq ((outBs.take 96).At p2) ⋆ (Eq ((outBs.drop 96).At (p2 + 96#64)) ⋆ R)) m' :=
    by fperm hm'
  have hr : ArenaReadsOuts m' [(p2, b2)] #[(0, (outBs.take 96).length)] #[outBs.take 96] :=
    ArenaReadsOuts.singleton (by
      simpa [List.getD] using loadBytes_sep_At (by rw [h1]; decide) hmPref)
  rwa [h1] at hr

private theorem p384Scalarmult_callSpec_aux :
    QbeCallSpec p384EccUnit "p384_scalarmult_bytes"
      p384ScalarmultAbi p384ScalarmultDom p384ScalarmultPost := by
  refine ⟨p384ScalarmultBytesFn.body, p384ScalarmultBytesFn_mem, rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨hinsLen, hb0, hb1⟩, hb2, hm'⟩ :=
    p384Ecc_arena_unpack hdom hin hscr hm
  have hb2Len : b2.length = 1152 := by rw [hb2, List.length_replicate]
  have hlen2 : b2.length ≤ maxNativeArenaBytes := by
    rw [hb2Len]; unfold maxNativeArenaBytes; decide
  refine p384ScalarmultBytes_correct p384EccEnv (fun _ _ _ _ h => h) _ m _ _
    ⟨b0, b1, b2, arenaMem inRest, hlen0, hlen1, hlen2, hm', rfl, rfl, rfl,
      fun rc outBs m' houtLen h01 hiff hval hzero hmOut => ?_⟩
  have hout1152 : outBs.length = 1152 := houtLen.trans hb2Len
  have htake96 : (outBs.take 96).length = 96 := List.length_take_of_le (hout1152.symm ▸ by decide)
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 96)] #[outBs.take 96] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hmOut' :
        (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' := by fperm hmOut
    exact arenaReadsOuts_prefix96 hout1152 hmOut'
  refine ⟨#[outBs.take 96], hro,
    rfl, htake96, h01,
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
      have : (List.replicate 1152 (0 : UInt8)).take 96 = List.replicate 96 0 := by
        rw [List.take_replicate]; rfl
      rw [this]⟩

/-- Arch-free `QbeCallSpec` contract for `p384_scalarmult_bytes`. -/
public theorem p384Scalarmult_callSpec :
    QbeCallSpec p384EccUnit "p384_scalarmult_bytes"
      p384ScalarmultAbi p384ScalarmultDom p384ScalarmultPost :=
  p384Scalarmult_callSpec_aux

@[expose] public section

/-- Arch-free verified `NativeProc` for NIST P-384 `p384_scalarmult_bytes`. -/
def p384ScalarmultProc : NativeProc where
  unit := p384EccUnit
  fn := "p384_scalarmult_bytes"
  abi := p384ScalarmultAbi
  dom := p384ScalarmultDom
  post := p384ScalarmultPost
  spec := p384Scalarmult_callSpec

end

private theorem p384ScalarmultDom_of_len_le_aux {s pt : List UInt8}
    (h : s.length + pt.length + 1152 ≤ maxNativeArenaBytes) :
    p384ScalarmultDom #[s, pt] = true := by
  dsimp only [p384ScalarmultDom, nativeArenaDom, NativeAbi.guardDom]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨show p384ScalarmultAbi.wellFormed 2 = true by decide, ?_⟩
  dsimp only [p384ScalarmultAbi, NativeAbi.ofArgs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact h

public theorem p384ScalarmultDom_of_len_le {s pt : List UInt8}
    (h : s.length + pt.length + 1152 ≤ maxNativeArenaBytes) :
    p384ScalarmultDom #[s, pt] = true :=
  p384ScalarmultDom_of_len_le_aux h

public theorem p384ScalarmultDom_of_len48_96 {s pt : List UInt8}
    (hs : s.length = 48) (hpt : pt.length = 96) :
    p384ScalarmultDom #[s, pt] = true :=
  p384ScalarmultDom_of_len_le (by rw [hs, hpt]; unfold maxNativeArenaBytes; decide)

/-! ## 3. Arch-Parametric Realization Lifts & `DualArchP384EccCert` Cross-Arch Agreement -/

public theorem p384Ecc_spec_of_realization {sem : NativeSem}
    (R : Realization sem p384EccUnit) (hmem : "p384_scalarmult_bytes" ∈ R.exports) :
    R.image.Spec sem p384ScalarmultDom "p384_scalarmult_bytes"
      p384ScalarmultAbi p384ScalarmultPost :=
  R.lift hmem p384Scalarmult_callSpec

public theorem p384Ecc_consistent_of_realization {sem : NativeSem}
    (R : Realization sem p384EccUnit) (hmem : "p384_scalarmult_bytes" ∈ R.exports)
    {s pt : List UInt8} (hs : s.length = 48) (hpt : pt.length = 96) :
    ¬ QbeCallSpec p384EccUnit "p384_scalarmult_bytes"
        p384ScalarmultAbi p384ScalarmultDom (fun _ _ => False) :=
  R.consistent (P := p384ScalarmultProc) (ins := #[s, pt]) hmem
    (p384ScalarmultDom_of_len48_96 hs hpt)

public theorem p384Ecc_returns_eq_spec {sem : NativeSem}
    (R : Realization sem p384EccUnit) (hmem : "p384_scalarmult_bytes" ∈ R.exports)
    {s pt : List UInt8} {obs : NativeObs}
    (hs : s.length = 48) (hpt : pt.length = 96)
    (hx : littleEndian (pt.take 48) < p384) (hy : littleEndian (pt.drop 48) < p384)
    (hr : R.image.Returns sem "p384_scalarmult_bytes" p384ScalarmultAbi #[s, pt] obs) :
    obs.rc = 1#64 ∧ obs.outs = #[p384ScalarMulBytes s pt] := by
  have hret : p384ScalarmultProc.Returns #[s, pt] obs :=
    R.returns (P := p384ScalarmultProc) hmem (p384ScalarmultDom_of_len48_96 hs hpt) hr
  obtain ⟨_, _, _, hiff, hval, _⟩ := NativeProc.post_of_returns hret
  have hsz : 1 < (#[s, pt] : NativeInputs).size := by simp
  have hrc : obs.rc = 1#64 := (hiff hsz).mpr ⟨hs, hpt, hx, hy⟩
  exact ⟨hrc, (hval hrc hsz).2.2.2.2⟩

public theorem p384Ecc_exists_returns_of_realization {sem : NativeSem}
    (R : Realization sem p384EccUnit) (hmem : "p384_scalarmult_bytes" ∈ R.exports)
    (s pt : List UInt8) (hs : s.length = 48) (hpt : pt.length = 96)
    (hx : littleEndian (pt.take 48) < p384) (hy : littleEndian (pt.drop 48) < p384) :
    ∃ obs, R.image.Returns sem "p384_scalarmult_bytes" p384ScalarmultAbi #[s, pt] obs ∧
      p384ScalarmultProc.Returns #[s, pt] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[p384ScalarMulBytes s pt] := by
  obtain ⟨obs, hret, hpRet, _⟩ :=
    R.exists_returns (P := p384ScalarmultProc) (ins := #[s, pt]) hmem
      (p384ScalarmultDom_of_len48_96 hs hpt)
  obtain ⟨hrc, houts⟩ := p384Ecc_returns_eq_spec R hmem hs hpt hx hy hret
  exact ⟨obs, hret, hpRet, hrc, houts⟩

public theorem DualArchP384EccCert.dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384EccCert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p384ScalarmultDom "p384_scalarmult_bytes"
      p384ScalarmultAbi p384ScalarmultPost ∧
    c.arm64Real.image.Spec arm64Sem p384ScalarmultDom "p384_scalarmult_bytes"
      p384ScalarmultAbi p384ScalarmultPost :=
  ⟨p384Ecc_spec_of_realization c.x64Real c.hx64Bytes,
   p384Ecc_spec_of_realization c.arm64Real c.harm64Bytes⟩

public theorem DualArchP384EccCert.cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384EccCert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p384ScalarmultDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p384_scalarmult_bytes" p384ScalarmultAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p384_scalarmult_bytes" p384ScalarmultAbi ins obsA) :
    obsX = obsA ∧ p384ScalarmultPost ins obsX := by
  have hpX := CodeImage.post_of_returns c.dual_spec.1 hdom hrX
  have hpA := CodeImage.post_of_returns c.dual_spec.2 hdom hrA
  have hins2 : 1 < ins.size := by
    have hwf := p384Scalarmult_callSpec.abi_wellFormed_of_dom hdom
    simp [NativeAbi.wellFormed, p384ScalarmultAbi, NativeAbi.ofArgs] at hwf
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

/-! ## 4. Generalized `ModuleOkG`, Public Leakage Traces, & Closed 13-Fn `p384EccCtEnv` -/

@[expose] public section

/-- Generalized `ModuleOk` over an arbitrary observable semantics `S : ObsSem W` and
specification environment `Γ : WpEnvG W`. -/
structure ModuleOkG {W : Type} (S : ObsSem W) (Γ : WpEnvG W) (M : Module) : Prop where
  nodup : M.namesNodup
  fnsOk : ∀ pre fn post, M.fns = pre ++ fn :: post →
    fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
      ∀ xs m w Q X, Γ.call fn.name fn.as fn.rs xs m w Q X →
        Func.wpGen S Γ fn.body xs m w Q X

structure P384PointNegPub where
  out : BitVec 64
  pp : BitVec 64

structure P384PointNegSec where
  R : Mem 64 → Prop
  m : Mem 64

def p384PointNegValid (pub : P384PointNegPub) (sec : P384PointNegSec) : Prop :=
  (jacAny pub.out ⋆ jacAny pub.pp ⋆ sec.R) sec.m ∨
  (pub.out = pub.pp ∧ (jacAny pub.pp ⋆ sec.R) sec.m)

structure P384ScalarmultPub where
  out : BitVec 64
  pscalar : BitVec 64
  ppt : BitVec 64
  ws : BitVec 64

structure P384ScalarmultSec where
  ks : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

structure P384ScalarmultBytesPub where
  pscalar : BitVec 64
  ppt : BitVec 64
  pout : BitVec 64

structure P384ScalarmultBytesSec where
  sBs : List UInt8
  ptBs : List UInt8
  out0 : List UInt8
  R : Mem 64 → Prop
  m : Mem 64

def p384ScalarmultBytesValid (pub : P384ScalarmultBytesPub)
    (sec : P384ScalarmultBytesSec) : Prop :=
  sec.sBs.length = 48 ∧ sec.ptBs.length = 96 ∧ sec.out0.length = 1152 ∧
  littleEndian (sec.ptBs.take 48) < p384 ∧ littleEndian (sec.ptBs.drop 48) < p384 ∧
  (Eq (sec.sBs.At pub.pscalar) ⋆ Eq (sec.ptBs.At pub.ppt) ⋆
    Eq (sec.out0.At pub.pout) ⋆ sec.R) sec.m

def eccLoad6Leak (p : BitVec 64) : LeakTrace :=
  [.load i64 p, .load i64 (p + 8#64), .load i64 (p + 16#64),
   .load i64 (p + 24#64), .load i64 (p + 32#64), .load i64 (p + 40#64)]
def eccStore6Leak (p : BitVec 64) : LeakTrace :=
  [.store i64 p, .store i64 (p + 8#64), .store i64 (p + 16#64),
   .store i64 (p + 24#64), .store i64 (p + 32#64), .store i64 (p + 40#64)]
def eccCopy6Leak (dst src : BitVec 64) : LeakTrace := eccLoad6Leak src ++ eccStore6Leak dst
def eccBinLeak (out pa pb : BitVec 64) : LeakTrace :=
  eccLoad6Leak pa ++ eccLoad6Leak pb ++ eccStore6Leak out
def eccUnLeak (out pa : BitVec 64) : LeakTrace := eccLoad6Leak pa ++ eccStore6Leak out
def eccCall2Leak (f : Sym) (out pa : BitVec 64) : LeakTrace := .call f :: eccUnLeak out pa
def eccCall3Leak (f : Sym) (out pa pb : BitVec 64) : LeakTrace := .call f :: eccBinLeak out pa pb
def p384SqrBodyLeak (out pa : BitVec 64) : LeakTrace :=
  eccCopy6Leak out pa ++ eccCall3Leak "p384_mul" out out out
def eccCallSqrLeak (out pa : BitVec 64) : LeakTrace := .call "p384_sqr" :: p384SqrBodyLeak out pa
def eccCallSelLeak (out pa pb : BitVec 64) : LeakTrace :=
  .call "p384_selectznz" :: eccBinLeak out pa pb
def eccPointSelLeak (out pa pb : BitVec 64) : LeakTrace :=
  eccCallSelLeak out pa pb ++ eccCallSelLeak (out + 48#64) (pa + 48#64) (pb + 48#64) ++
  eccCallSelLeak (out + 96#64) (pa + 96#64) (pb + 96#64)

/-- 1-step `Nat.rec` leakage trace for `p384_fe_sqr_n` (ZERO `._unsafe_rec`!). -/
def feSqrNBodyLeak (px : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | k + 1 =>
    match k with
    | 0 => eccCall3Leak "p384_mul" px px px ++ [.branch false]
    | _ => eccCall3Leak "p384_mul" px px px ++ [.branch true] ++ feSqrNBodyLeak px k

def feSqrNCallLeak (px : BitVec 64) (n : Nat) : LeakTrace :=
  .call "p384_fe_sqr_n" :: feSqrNBodyLeak px n

def feInvCoreLeak (pa ws : BitVec 64) : LeakTrace :=
  let s0 := ws; let s1 := ws + 48#64; let s2 := ws + 96#64
  let s3 := ws + 144#64; let s4 := ws + 192#64; let r := ws + 240#64
  eccCallSqrLeak r pa ++ eccCall3Leak "p384_mul" s0 r pa ++
  eccCallSqrLeak r s0 ++ eccCall3Leak "p384_mul" s1 r pa ++
  eccCopy6Leak r s1 ++ feSqrNCallLeak r 3 ++ eccCall3Leak "p384_mul" s2 r s1 ++
  eccCopy6Leak r s2 ++ feSqrNCallLeak r 6 ++ eccCall3Leak "p384_mul" s3 r s2 ++
  eccCopy6Leak r s3 ++ feSqrNCallLeak r 3 ++ eccCall3Leak "p384_mul" s2 r s1 ++
  eccCopy6Leak r s2 ++ feSqrNCallLeak r 15 ++ eccCall3Leak "p384_mul" s4 r s2 ++
  eccCopy6Leak r s4 ++ feSqrNCallLeak r 30 ++ eccCall3Leak "p384_mul" s1 r s4 ++
  eccCopy6Leak r s1 ++ feSqrNCallLeak r 60 ++ eccCall3Leak "p384_mul" s3 r s1 ++
  eccCopy6Leak r s3 ++ feSqrNCallLeak r 120 ++ eccCall3Leak "p384_mul" r r s3 ++
  feSqrNCallLeak r 15 ++ eccCall3Leak "p384_mul" r r s2 ++
  feSqrNCallLeak r 31 ++ eccCall3Leak "p384_mul" r r s4 ++
  feSqrNCallLeak r 2 ++ eccCall3Leak "p384_mul" r r s0 ++
  feSqrNCallLeak r 94 ++ eccCall3Leak "p384_mul" r r s4 ++
  feSqrNCallLeak r 2

def feInvBodyLeak (out pa ws : BitVec 64) : LeakTrace :=
  feInvCoreLeak pa ws ++ eccCall3Leak "p384_mul" out (ws + 240#64) pa

def feInvCallLeak (out pa ws : BitVec 64) : LeakTrace :=
  .call "p384_fe_inv" :: feInvBodyLeak out pa ws

def pointNegBodyLeak (out pp : BitVec 64) : LeakTrace :=
  eccCopy6Leak out pp ++ eccCall2Leak "p384_opp" (out + 48#64) (pp + 48#64) ++
  eccCopy6Leak (out + 96#64) (pp + 96#64)

def pointDoubleCoreLeak (pp ws : BitVec 64) : LeakTrace :=
  let x1 := pp; let y1 := pp + 48#64; let z1 := pp + 96#64
  let s0 := ws; let s1 := ws + 48#64; let s2 := ws + 96#64
  let s3 := ws + 144#64; let s4 := ws + 192#64; let s5 := ws + 240#64
  eccCallSqrLeak s0 z1 ++ eccCallSqrLeak s1 y1 ++
  eccCall3Leak "p384_mul" s2 x1 s1 ++ eccCall3Leak "p384_sub" s3 x1 s0 ++
  eccCall3Leak "p384_add" s4 x1 s0 ++ eccCall3Leak "p384_mul" s5 s3 s4 ++
  eccCall3Leak "p384_add" s3 s5 s5 ++ eccCall3Leak "p384_add" s3 s3 s5 ++
  eccCall3Leak "p384_add" s4 s2 s2 ++ eccCall3Leak "p384_add" s4 s4 s4 ++
  eccCall3Leak "p384_add" s5 s4 s4 ++ eccCallSqrLeak s2 s3 ++
  eccCall3Leak "p384_sub" s2 s2 s5 ++ eccCall3Leak "p384_add" s5 y1 z1 ++
  eccCallSqrLeak s5 s5 ++ eccCall3Leak "p384_sub" s5 s5 s1 ++
  eccCall3Leak "p384_sub" s5 s5 s0 ++ eccCallSqrLeak s0 s1 ++
  eccCall3Leak "p384_add" s0 s0 s0 ++ eccCall3Leak "p384_add" s0 s0 s0 ++
  eccCall3Leak "p384_add" s0 s0 s0 ++ eccCall3Leak "p384_sub" s4 s4 s2 ++
  eccCall3Leak "p384_mul" s4 s3 s4 ++ eccCall3Leak "p384_sub" s4 s4 s0

def pointDoubleBodyLeak (out pp ws : BitVec 64) : LeakTrace :=
  pointDoubleCoreLeak pp ws ++
  eccCopy6Leak out (ws + 96#64) ++ eccCopy6Leak (out + 48#64) (ws + 192#64) ++
  eccCopy6Leak (out + 96#64) (ws + 240#64)

def pointDoubleCallLeak (out pp ws : BitVec 64) : LeakTrace :=
  .call "p384_point_double" :: pointDoubleBodyLeak out pp ws

def pointAddBodyLeak (out pp pq ws : BitVec 64) : LeakTrace :=
  let dblOut := ws + 432#64; let x1 := pp; let y1 := pp + 48#64; let z1 := pp + 96#64
  let x2 := pq; let y2 := pq + 48#64; let z2 := pq + 96#64
  let s0 := ws; let s1 := ws + 48#64; let s2 := ws + 96#64; let s3 := ws + 144#64
  let s4 := ws + 192#64; let s5 := ws + 240#64
  let s6 := ws + 288#64; let s7 := ws + 336#64; let s8 := ws + 384#64
  pointDoubleCallLeak dblOut pp ws ++
  eccCallSqrLeak s0 z1 ++ eccCallSqrLeak s1 z2 ++
  eccCall3Leak "p384_mul" s2 x1 s1 ++ eccCall3Leak "p384_mul" s3 x2 s0 ++
  eccCall3Leak "p384_mul" s1 s1 z2 ++ eccCall3Leak "p384_mul" s4 y1 s1 ++
  eccCall3Leak "p384_mul" s0 s0 z1 ++ eccCall3Leak "p384_mul" s5 y2 s0 ++
  eccCall3Leak "p384_sub" s0 s3 s2 ++ eccCall3Leak "p384_sub" s1 s5 s4 ++
  eccLoad6Leak s0 ++ eccLoad6Leak s1 ++ eccLoad6Leak z2 ++ eccLoad6Leak z1 ++
  eccCallSqrLeak s3 s0 ++ eccCall3Leak "p384_mul" s5 s0 s3 ++
  eccCall3Leak "p384_mul" s2 s2 s3 ++ eccCallSqrLeak s3 s1 ++
  eccCall3Leak "p384_sub" s6 s3 s5 ++ eccCall3Leak "p384_sub" s6 s6 s2 ++
  eccCall3Leak "p384_sub" s6 s6 s2 ++ eccCall3Leak "p384_sub" s2 s2 s6 ++
  eccCall3Leak "p384_mul" s2 s1 s2 ++ eccCall3Leak "p384_mul" s4 s4 s5 ++
  eccCall3Leak "p384_sub" s7 s2 s4 ++ eccCall3Leak "p384_mul" s8 z1 z2 ++
  eccCall3Leak "p384_mul" s8 s8 s0 ++
  eccPointSelLeak s6 s6 dblOut ++ eccPointSelLeak s6 s6 pp ++ eccPointSelLeak out s6 pq

def pointAddCallLeak (out pp pq ws : BitVec 64) : LeakTrace :=
  .call "p384_point_add" :: pointAddBodyLeak out pp pq ws

/-- 1-step `Nat.rec` leakage trace for the 384-iteration scalar loop (ZERO `._unsafe_rec`!). -/
def scalarmultLoopLeak (ws : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | k + 1 =>
    match k with
    | 0 =>
      pointDoubleCallLeak (ws + 720#64) (ws + 720#64) ws ++
      pointAddCallLeak (ws + 864#64) (ws + 720#64) (ws + 576#64) ws ++
      eccPointSelLeak (ws + 720#64) (ws + 720#64) (ws + 864#64) ++ [.branch false]
    | _ =>
      pointDoubleCallLeak (ws + 720#64) (ws + 720#64) ws ++
      pointAddCallLeak (ws + 864#64) (ws + 720#64) (ws + 576#64) ws ++
      eccPointSelLeak (ws + 720#64) (ws + 720#64) (ws + 864#64) ++ [.branch true] ++
      scalarmultLoopLeak ws k

def p384PointNegPubLeak (pub : P384PointNegPub) : LeakTrace :=
  pointNegBodyLeak pub.out pub.pp

def p384ScalarmultPubLeak (pub : P384ScalarmultPub) : LeakTrace :=
  let out := pub.out; let pscalar := pub.pscalar; let ppt := pub.ppt; let ws := pub.ws
  let pP := ws + 576#64; let pAcc := ws + 720#64; let pTmp := ws + 864#64; let pCst := ws + 1008#64
  eccLoad6Leak pscalar ++ eccStore6Leak pCst ++
  eccCall3Leak "p384_mul" pP ppt pCst ++
  eccCall3Leak "p384_mul" (pP + 48#64) (ppt + 48#64) pCst ++
  eccLoad6Leak ppt ++ eccLoad6Leak (ppt + 48#64) ++ eccStore6Leak pCst ++ eccStore6Leak ws ++
  eccCallSelLeak (pP + 96#64) pCst ws ++
  eccStore6Leak pAcc ++ eccStore6Leak (pAcc + 48#64) ++ eccStore6Leak (pAcc + 96#64) ++
  scalarmultLoopLeak ws 384 ++ feInvCallLeak pTmp (pAcc + 96#64) ws ++
  eccCallSqrLeak (pTmp + 48#64) pTmp ++
  eccCall3Leak "p384_mul" (pTmp + 96#64) (pTmp + 48#64) pTmp ++
  eccCall3Leak "p384_mul" (pTmp + 48#64) pAcc (pTmp + 48#64) ++
  eccCall3Leak "p384_mul" (pTmp + 96#64) (pAcc + 48#64) (pTmp + 96#64) ++
  eccStore6Leak pCst ++ eccCall3Leak "p384_mul" out (pTmp + 48#64) pCst ++
  eccCall3Leak "p384_mul" (out + 48#64) (pTmp + 96#64) pCst

def p384ScalarmultBytesBodyLeak (pscalar ppt pout : BitVec 64) : LeakTrace :=
  [.branch true, .branch true, .branch true] ++
  eccLoad6Leak ppt ++ [.branch true] ++
  eccLoad6Leak (ppt + 48#64) ++ [.branch true] ++
  (.call "p384_scalarmult" :: p384ScalarmultPubLeak ⟨pout, pscalar, ppt, pout + 96#64⟩)

def p384ScalarmultBytesPubLeak (pub : P384ScalarmultBytesPub) : LeakTrace :=
  p384ScalarmultBytesBodyLeak pub.pscalar pub.ppt pub.pout

/-- Reusable constant-time heap preservation + fixed public leakage contract. -/
def ctPres (P : Mem 64 → Prop) (l : LeakTrace) (m : Mem 64) (tr : LeakTrace)
    (Q : PostG LeakTrace []) : Prop :=
  ∃ R : Mem 64 → Prop, (P ⋆ R) m ∧ ∀ m', (P ⋆ R) m' → Q () m' (tr ++ l)

/-- Parametric five-layout `ObsSem.ct` spec for 6-limb binary ops (`disjoint ∨ out=pa ∨ out=pb ∨
out=pa=pb ∨ pa=pb`). -/
def feBin6CtSpec (leak : BitVec 64 × BitVec 64 × BitVec 64 → LeakTrace) :
    SpecG LeakTrace [i64, i64, i64] [] := fun (out, pa, pb, ()) m tr Q _ =>
  let l := leak (out, pa, pb)
  ctPres (feAny out ⋆ feAny pa ⋆ feAny pb) l m tr Q ∨
  (out = pa ∧ ctPres (feAny pa ⋆ feAny pb) l m tr Q) ∨
  (out = pb ∧ ctPres (feAny pa ⋆ feAny pb) l m tr Q) ∨
  (out = pa ∧ pb = pa ∧ ctPres (feAny pa) l m tr Q) ∨
  (pa = pb ∧ ctPres (feAny out ⋆ feAny pa) l m tr Q)

/-- Parametric two-layout `ObsSem.ct` spec for 6-limb unary ops (`disjoint ∨ out=pa`). -/
def feUn6CtSpec (leak : BitVec 64 × BitVec 64 → LeakTrace) :
    SpecG LeakTrace [i64, i64] [] := fun (out, pa, ()) m tr Q _ =>
  let l := leak (out, pa)
  ctPres (feAny out ⋆ feAny pa) l m tr Q ∨ (out = pa ∧ ctPres (feAny pa) l m tr Q)

def feBinCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  feBin6CtSpec (fun p => eccBinLeak p.1 p.2.1 p.2.2)

def feSqrCtSpec : SpecG LeakTrace [i64, i64] [] :=
  feUn6CtSpec (fun p => p384SqrBodyLeak p.1 p.2)

def feOppCtSpec : SpecG LeakTrace [i64, i64] [] :=
  feUn6CtSpec (fun p => eccUnLeak p.1 p.2)

def feSelCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] := fun (out, _, pa, pb, ()) m tr Q X =>
  feBinCtSpec (out, pa, pb, ()) m tr Q X

def feSqrNCtSpec : SpecG LeakTrace [i64, i64] [] := fun (px, n, ()) m tr Q _ =>
  1 ≤ n.toNat ∧ ctPres (feAny px) (feSqrNBodyLeak px n.toNat) m tr Q

def feInvCtSpec : SpecG LeakTrace [i64, i64, i64] [] := fun (out, pa, ws, ()) m tr Q _ =>
  let l := feInvBodyLeak out pa ws
  ctPres (feAny out ⋆ feAny pa ⋆ wsMem 6 ws) l m tr Q ∨
  (out = pa ∧ ctPres (feAny pa ⋆ wsMem 6 ws) l m tr Q)

def pointNegCtSpec : SpecG LeakTrace [i64, i64] [] := fun (out, pp, ()) m tr Q _ =>
  let l := pointNegBodyLeak out pp
  ctPres (jacAny out ⋆ jacAny pp) l m tr Q ∨
  (out = pp ∧ ctPres (jacAny pp) l m tr Q)

def pointDoubleCtSpec : SpecG LeakTrace [i64, i64, i64] [] := fun (out, pp, ws, ()) m tr Q _ =>
  let l := pointDoubleBodyLeak out pp ws
  ctPres (jacAny out ⋆ jacAny pp ⋆ wsMem 6 ws) l m tr Q ∨
  (out = pp ∧ ctPres (jacAny pp ⋆ wsMem 6 ws) l m tr Q)

def pointAddCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] :=
  fun (out, pp, pq, ws, ()) m tr Q _ =>
  ctPres (jacAny out ⋆ jacAny pp ⋆ jacAny pq ⋆ wsMem 12 ws) (pointAddBodyLeak out pp pq ws) m tr Q

def scalarmultCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] :=
  fun (out, pscalar, ppt, ws, ()) m tr Q _ =>
    ctPres (affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws)
      (p384ScalarmultPubLeak ⟨out, pscalar, ppt, ws⟩) m tr Q

def scalarmultBytesCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, ppt, plen, pout, olen, ()) m tr Q _ =>
    slen = 48#64 ∧ plen = 96#64 ∧ olen = 1152#64 ∧
    ∃ (x y : Nat) (R : Mem 64 → Prop),
      (feAny pscalar ⋆ affMem ppt x y ⋆ wsMem 24 pout ⋆ R) m ∧
      ∀ m', (feAny pscalar ⋆ affAny ppt ⋆ wsMem 24 pout ⋆ R) m' →
        Q (1#64, ()) m' (tr ++ p384ScalarmultBytesBodyLeak pscalar ppt pout)

end

private noncomputable def ctEnvOfEntries
    (entries : List (Σ as rs, Sym × SpecG LeakTrace as rs)) : WpEnvG LeakTrace where
  call f as rs :=
    entries.foldr (fun e rest =>
      if f = e.2.2.1 then
        if has : e.1 = as then
          if hrs : e.2.1 = rs then has ▸ hrs ▸ e.2.2.2 else rest
        else rest
      else rest) (fun _ _ _ _ _ => False)

private noncomputable def p384EccCtEntries : List (Σ as rs, Sym × SpecG LeakTrace as rs) :=
  [ ⟨[i64, i64, i64], [], "p384_mul", feBinCtSpec⟩
  , ⟨[i64, i64], [], "p384_sqr", feSqrCtSpec⟩
  , ⟨[i64, i64, i64], [], "p384_add", feBinCtSpec⟩
  , ⟨[i64, i64, i64], [], "p384_sub", feBinCtSpec⟩
  , ⟨[i64, i64], [], "p384_opp", feOppCtSpec⟩
  , ⟨[i64, i64, i64, i64], [], "p384_selectznz", feSelCtSpec⟩
  , ⟨[i64, i64], [], "p384_fe_sqr_n", feSqrNCtSpec⟩
  , ⟨[i64, i64, i64], [], "p384_fe_inv", feInvCtSpec⟩
  , ⟨[i64, i64], [], "p384_point_neg", pointNegCtSpec⟩
  , ⟨[i64, i64, i64], [], "p384_point_double", pointDoubleCtSpec⟩
  , ⟨[i64, i64, i64, i64], [], "p384_point_add", pointAddCtSpec⟩
  , ⟨[i64, i64, i64, i64], [], "p384_scalarmult", scalarmultCtSpec⟩
  , ⟨[i64, i64, i64, i64, i64, i64], [i64], "p384_scalarmult_bytes", scalarmultBytesCtSpec⟩ ]

/-- Complete 13-function DOIT constant-time procedure environment `WpEnvG LeakTrace` for
`p384EccMod`. -/
public noncomputable def p384EccCtEnv : WpEnvG LeakTrace :=
  ctEnvOfEntries p384EccCtEntries

public theorem p384EccCtEnv_base4 :
    p384EccCtEnv.call "p384_fe_sqr_n" [i64, i64] [] = feSqrNCtSpec ∧
    p384EccCtEnv.call "p384_fe_inv" [i64, i64, i64] [] = feInvCtSpec ∧
    p384EccCtEnv.call "p384_point_double" [i64, i64, i64] [] = pointDoubleCtSpec ∧
    p384EccCtEnv.call "p384_point_add" [i64, i64, i64, i64] [] = pointAddCtSpec :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 5. Static DOIT Audit, 6-Limb CT Primitives, & Closed `ModuleOkG ObsSem.ct` -/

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

public theorem ModuleOkG.wpGen_mem {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {M : Module}
    (hM : ModuleOkG S Γ M) {fn : Fn} (hfn : fn ∈ M.fns) :
    ∀ xs m w Q X, Γ.call fn.name fn.as fn.rs xs m w Q X → Func.wpGen S Γ fn.body xs m w Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hfn
  exact (hM.fnsOk pre fn post hsplit).2.2

public theorem p384EccMod_doitSafe : p384EccMod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

private theorem bv64_add_8mul_succ' (p : BitVec 64) (off : Nat) :
    p + BitVec.ofNat 64 (8 * off) + 8 = p + BitVec.ofNat 64 (8 * (off + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  grind

public theorem storeArgsFromK_ct_mem {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {p : BitVec 64} :
    ∀ (off : Nat) (old : List (BitVec 64)) (args : List (Arg Val i64))
      {R : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace} {k : Expr Val (ContG LeakTrace) rs},
      old.length = args.length →
      (array64 (p + BitVec.ofNat 64 (8 * off)) old ⋆ R) m →
      (∀ m', (array64 (p + BitVec.ofNat 64 (8 * off)) (args.map Arg.val) ⋆ R) m' →
        wpGen ObsSem.ct Γ Q X k m' (tr ++ storeArgsLeak p off args.length)) →
      wpGen ObsSem.ct Γ Q X (storeArgsFromK p off args k) m tr
  | _, [], [], _, _, _, _, _, hm, hk => by simpa [storeArgsFromK, storeArgsLeak] using hk _ hm
  | _, [], _ :: _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _, _ :: _, [], _, _, _, _, hlen, _, _ => by simp at hlen
  | off, x :: oldRest, a :: argRest, R, m, tr, k, hlen, hm, hk => by
    have hlen' : oldRest.length = argRest.length := by simp at hlen; omega
    rw [array64_cons, sep_assoc] at hm
    have hst := store_cell64 (v := a.val) hm
    have hok : storeOk m i64 (p + BitVec.ofNat 64 (8 * off)) := hst.1
    have hm1 : (array64 (p + BitVec.ofNat 64 (8 * (off + 1))) oldRest ⋆
        (cell64 (p + BitVec.ofNat 64 (8 * off)) a.val ⋆ R))
        (storeMem m i64 (p + BitVec.ofNat 64 (8 * off)) a.val) := by
      rw [← bv64_add_8mul_succ']; fperm hst.2
    unfold storeArgsFromK
    by_cases hoff : off = 0
    · subst hoff
      simp only [beq_self_eq_true, ↓reduceIte]
      have h0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
      rw [h0] at hok hm1
      refine ⟨hok, ?_⟩
      change wpGen ObsSem.ct Γ Q X (storeArgsFromK p 1 argRest k) _ (tr ++ [.store i64 p])
      refine storeArgsFromK_ct_mem 1 oldRest argRest hlen' hm1 fun m' hm' => ?_
      have hmJoin : (array64 (p + BitVec.ofNat 64 (8 * 0))
          ((a :: argRest).map Arg.val) ⋆ R) m' := by
        rw [List.map_cons, array64_cons, sep_assoc, bv64_add_8mul_succ', h0]
        fperm hm'
      simpa [storeArgsLeak, h0, List.append_assoc] using hk m' hmJoin
    · simp only [beq_iff_eq, hoff, ↓reduceIte]
      refine ⟨rfl, hok, ?_⟩
      change wpGen ObsSem.ct Γ Q X (storeArgsFromK p (off + 1) argRest k) _
        (tr ++ [.store i64 (p + BitVec.ofNat 64 (8 * off))])
      refine storeArgsFromK_ct_mem (off + 1) oldRest argRest hlen' hm1 fun m' hm' => ?_
      have hmJoin : (array64 (p + BitVec.ofNat 64 (8 * off))
          ((a :: argRest).map Arg.val) ⋆ R) m' := by
        rw [List.map_cons, array64_cons, sep_assoc, bv64_add_8mul_succ']
        fperm hm'
      simpa [storeArgsLeak, List.append_assoc] using hk m' hmJoin

public theorem loadNLeak_6_eq (p : BitVec 64) : loadNLeak p 0 6 = eccLoad6Leak p := by
  simp [loadNLeak, eccLoad6Leak]

public theorem storeArgsLeak_6_eq (p : BitVec 64) : storeArgsLeak p 0 6 = eccStore6Leak p := by
  simp [storeArgsLeak, eccStore6Leak]

public theorem load6K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} {p : BitVec 64}
    {x0 x1 x2 x3 x4 x5 : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val (ContG LeakTrace) rs}
    (hm : (array64 p [x0, x1, x2, x3, x4, x5] ⋆ R) m)
    (hk : wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3 x4 x5) m (tr ++ eccLoad6Leak p)) :
    wpGen ObsSem.ct Γ Q X (load6K p k) m tr := by
  unfold load6K
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, vals, Arg.val, lift2]
  refine ⟨x0, by simpa using loadVal_array64 (i := 0) (by simp) hm, rfl,
    x1, by simpa using loadVal_array64 (i := 1) (by simp) hm, rfl,
    x2, by simpa using loadVal_array64 (i := 2) (by simp) hm, rfl,
    x3, by simpa using loadVal_array64 (i := 3) (by simp) hm, rfl,
    x4, by simpa using loadVal_array64 (i := 4) (by simp) hm, rfl,
    x5, by simpa using loadVal_array64 (i := 5) (by simp) hm, ?_⟩
  change wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3 x4 x5) m _
  simpa [eccLoad6Leak, List.append_assoc] using hk

public theorem store6K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} {p : BitVec 64}
    {old : List (BitVec 64)} {x0 x1 x2 x3 x4 x5 : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs}
    (hlen : old.length = 6) (hm : (array64 p old ⋆ R) m)
    (hk : ∀ m', (array64 p [x0, x1, x2, x3, x4, x5] ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccStore6Leak p)) :
    wpGen ObsSem.ct Γ Q X (store6K p x0 x1 x2 x3 x4 x5 k) m tr := by
  obtain ⟨o0, o1, o2, o3, o4, o5, rfl⟩ := list6_bv_eq hlen
  unfold store6K
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, vals, lift2, Arg.val]
  obtain ⟨h0, hm⟩ := store_array64 x0 (i := 0) (by simp) hm
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at h0 hm
  obtain ⟨h1, hm⟩ := store_array64 x1 (i := 1) (by simp) hm
  obtain ⟨h2, hm⟩ := store_array64 x2 (i := 2) (by simp) hm
  obtain ⟨h3, hm⟩ := store_array64 x3 (i := 3) (by simp) hm
  obtain ⟨h4, hm⟩ := store_array64 x4 (i := 4) (by simp) hm
  obtain ⟨h5, hm⟩ := store_array64 x5 (i := 5) (by simp) hm
  simp only [List.set, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
    show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl,
    show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl,
    show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl,
    show BitVec.ofNat 64 (8 * 5) = 40#64 from rfl] at h1 h2 h3 h4 h5 hm
  refine ⟨h0, rfl, h1, rfl, h2, rfl, h3, rfl, h4, rfl, h5, ?_⟩
  change wpGen ObsSem.ct Γ Q X k _ _
  simpa [eccStore6Leak, List.append_assoc] using hk _ hm

public theorem feBin6Layouts_ct {leak : BitVec 64 × BitVec 64 × BitVec 64 → LeakTrace}
    {G : BitVec 64 → BitVec 64 → BitVec 64 → Prop}
    {out pa pb : BitVec 64} {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace}
    (hcore : ∀ (out' pa' pb' : BitVec 64) (as bs out0 : List (BitVec 64))
      (Ra Rb Rout : Mem 64 → Prop),
      as.length = 6 → bs.length = 6 → out0.length = 6 →
      (array64 pa' as ⋆ Ra) m → (array64 pb' bs ⋆ Rb) m → (array64 out' out0 ⋆ Rout) m →
      (∀ rs : List (BitVec 64), ∀ m', rs.length = 6 → (array64 out' rs ⋆ Rout) m' →
        Q () m' (tr ++ leak (out', pa', pb'))) →
      G out' pa' pb')
    (hspec : feBin6CtSpec leak (out, pa, pb, ()) m tr Q X) :
    G out pa pb := by
  rcases hspec with ⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩ |
    ⟨rfl, rfl, R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩
  · obtain ⟨out0, hout, hm1⟩ :=
      feAny_elim (by fperm hm : (feAny out ⋆ (feAny pa ⋆ feAny pb ⋆ R)) m)
    obtain ⟨as, has, hm2⟩ :=
      feAny_elim (by fperm hm1 : (feAny pa ⋆ (array64 out out0 ⋆ feAny pb ⋆ R)) m)
    obtain ⟨bs, hbs, hm3⟩ :=
      feAny_elim (by fperm hm2 : (feAny pb ⋆ (array64 out out0 ⋆ array64 pa as ⋆ R)) m)
    refine hcore out pa pb as bs out0
      (array64 pb bs ⋆ array64 out out0 ⋆ R)
      (array64 out out0 ⋆ array64 pa as ⋆ R)
      (array64 pa as ⋆ array64 pb bs ⋆ R)
      has hbs hout (by fperm hm3) hm3 (by fperm hm3) fun rs m' hrs hm' => hk m' ?_
    have h1 := feAny_intro hrs hm'
    have h2 := feAny_intro has (by fperm h1 : (array64 pa as ⋆ (feAny out ⋆ array64 pb bs ⋆ R)) m')
    have h3 := feAny_intro hbs (by fperm h2 : (array64 pb bs ⋆ (feAny out ⋆ feAny pa ⋆ R)) m')
    fperm h3
  · obtain ⟨as, has, hm1⟩ := feAny_elim (by fperm hm : (feAny out ⋆ (feAny pb ⋆ R)) m)
    obtain ⟨bs, hbs, hm2⟩ := feAny_elim (by fperm hm1 : (feAny pb ⋆ (array64 out as ⋆ R)) m)
    refine hcore out out pb as bs as (array64 pb bs ⋆ R) (array64 out as ⋆ R) (array64 pb bs ⋆ R)
      has hbs has (by fperm hm2) hm2 (by fperm hm2) fun rs m' hrs hm' => hk m' ?_
    have h1 := feAny_intro hrs hm'
    have h2 := feAny_intro hbs (by fperm h1 : (array64 pb bs ⋆ (feAny out ⋆ R)) m')
    fperm h2
  · obtain ⟨as, has, hm1⟩ := feAny_elim (by fperm hm : (feAny pa ⋆ (feAny out ⋆ R)) m)
    obtain ⟨bs, hbs, hm2⟩ := feAny_elim (by fperm hm1 : (feAny out ⋆ (array64 pa as ⋆ R)) m)
    refine hcore out pa out as bs bs (array64 out bs ⋆ R) (array64 pa as ⋆ R) (array64 pa as ⋆ R)
      has hbs hbs (by fperm hm2) hm2 hm2 fun rs m' hrs hm' => hk m' ?_
    have h1 := feAny_intro hrs hm'
    have h2 := feAny_intro has (by fperm h1 : (array64 pa as ⋆ (feAny out ⋆ R)) m')
    fperm h2
  · obtain ⟨as, has, hm1⟩ := feAny_elim hm
    exact hcore pb pb pb as as as R R R has has has hm1 hm1 hm1
      fun rs m' hrs hm' => hk m' (feAny_intro hrs hm')
  · obtain ⟨out0, hout, hm1⟩ := feAny_elim (by fperm hm : (feAny out ⋆ (feAny pa ⋆ R)) m)
    obtain ⟨as, has, hm2⟩ := feAny_elim (by fperm hm1 : (feAny pa ⋆ (array64 out out0 ⋆ R)) m)
    refine hcore out pa pa as as out0 (array64 out out0 ⋆ R) (array64 out out0 ⋆ R)
      (array64 pa as ⋆ R) has has hout hm2 hm2 (by fperm hm2) fun rs m' hrs hm' => hk m' ?_
    have h1 := feAny_intro hrs hm'
    have h2 := feAny_intro has (by fperm h1 : (array64 pa as ⋆ (feAny out ⋆ R)) m')
    fperm h2

public theorem feUn6Layouts_ct {leak : BitVec 64 × BitVec 64 → LeakTrace}
    {G : BitVec 64 → BitVec 64 → Prop}
    {out pa : BitVec 64} {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace}
    (hcore : ∀ (out' pa' : BitVec 64) (as out0 : List (BitVec 64)) (Ra Rout : Mem 64 → Prop),
      as.length = 6 → out0.length = 6 →
      (array64 pa' as ⋆ Ra) m → (array64 out' out0 ⋆ Rout) m →
      (∀ rs : List (BitVec 64), ∀ m', rs.length = 6 → (array64 out' rs ⋆ Rout) m' →
        Q () m' (tr ++ leak (out', pa'))) →
      G out' pa')
    (hspec : feUn6CtSpec leak (out, pa, ()) m tr Q X) :
    G out pa := by
  rcases hspec with ⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩
  · obtain ⟨out0, hout, hm1⟩ := feAny_elim (by fperm hm : (feAny out ⋆ (feAny pa ⋆ R)) m)
    obtain ⟨as, has, hm2⟩ := feAny_elim (by fperm hm1 : (feAny pa ⋆ (array64 out out0 ⋆ R)) m)
    refine hcore out pa as out0 (array64 out out0 ⋆ R) (array64 pa as ⋆ R)
      has hout hm2 (by fperm hm2) fun rs m' hrs hm' => hk m' ?_
    have h1 := feAny_intro hrs hm'
    have h2 := feAny_intro has (by fperm h1 : (array64 pa as ⋆ (feAny out ⋆ R)) m')
    fperm h2
  · obtain ⟨as, has, hm1⟩ := feAny_elim hm
    exact hcore out out as as R R has has hm1 hm1
      fun rs m' hrs hm' => hk m' (feAny_intro hrs hm')

/-! ### 5-Layout Leaf CT Proofs (`mul`, `add`, `sub`, `opp`, `selectznz`, `sqr`) -/

private theorem p384WbwLoopK_ct' {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (b : List (Arg Val i64)) (hb : b.length = 6) :
    ∀ (as acc : List (Arg Val i64)) (k : List (Arg Val i64) → Expr Val (ContG LeakTrace) rs),
      acc.length = 7 →
      (∀ out, out.length = 7 → wpGen ObsSem.ct Γ Q X (k out) m tr) →
      wpGen ObsSem.ct Γ Q X (p384WbwLoopK acc b as k) m tr
  | [], acc, k, hacc, hk => hk acc hacc
  | ai :: rest, acc, k, hacc, hk => by
    unfold p384WbwLoopK p384WbwStep7K p384AddMulLimbK p384MontStep7K p384Quot64K
    refine productScanRawK_len_ct _ _ _ _ _ _ fun lo6 h' c' o' hlo6 => ?_
    refine addcOptK_ct _ _ _ _ fun t1 k1 => ?_
    refine addcOptK_ct _ _ _ _ fun v6 k2 => ?_
    dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat, Bool.not_false]
    refine ⟨rfl, rfl, rfl, rfl, rfl, productScanRawK_len_ct _ _ _ _ _ _ fun mlo _ _ _ hmlo => ?_⟩
    refine addcOptK_ct _ _ _ _ fun _ _ => ?_
    refine addcOptK_ct _ _ _ _ fun _ _ => ?_
    dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat, Bool.not_false]
    have hmlo6 : mlo.length = 6 := by simpa [p384Limbs6BV] using hmlo
    refine ⟨rfl, rfl, rfl, rfl, p384WbwLoopK_ct' b hb rest _ k (by simp [hmlo6]) hk⟩

private theorem map_arg_var_val : ∀ xs : List (BitVec 64),
    (xs.map (Arg.var (V := Val) (t := i64))).map Arg.val = xs
  | [] => rfl
  | x :: r => congrArg (x :: ·) (map_arg_var_val r)

private theorem p384Bin_ct_of_core (Γ : WpEnvG LeakTrace)
    (coreK : ∀ {V L rs}, List (Arg V i64) → List (Arg V i64) →
      (List (V i64) → Expr V L rs) → Expr V L rs)
    (hcore : ∀ {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64}
      {tr : LeakTrace} (as bs : List (BitVec 64)), as.length = 6 → bs.length = 6 →
      ∀ (k : List (BitVec 64) → Expr Val (ContG LeakTrace) rs),
        (∀ zs, zs.length = 6 → wpGen ObsSem.ct Γ Q X (k zs) m tr) →
        wpGen ObsSem.ct Γ Q X (coreK (as.map Arg.var) (bs.map Arg.var) k) m tr) :
    ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      Func.wpGen (as := [i64, i64, i64]) (rs := []) ObsSem.ct Γ
        (fun {_ _} (out, pa, pb, ()) =>
          loadNK 6 pa fun as => loadNK 6 pb fun bs =>
            coreK (as.map Arg.var) (bs.map Arg.var) fun zs => storeNK out zs (.ret ()))
        args m tr Q X := by
  rintro ⟨out, pa, pb, ⟨⟩⟩ m tr Q X hspec
  let fn : Func [i64, i64, i64] [] := fun {_ _} (out, pa, pb, ()) =>
    loadNK 6 pa fun as => loadNK 6 pb fun bs =>
      coreK (as.map Arg.var) (bs.map Arg.var) fun zs => storeNK out zs (.ret ())
  refine feBin6Layouts_ct (G := fun o a b => fn.wpGen ObsSem.ct Γ (o, a, b, ()) m tr Q X)
    (fun o a b as bs out0 _ _ _ has hbs hout hma hmb hmo hk => ?_) hspec
  dsimp only [Func.wpGen, fn, loadNK, storeNK]
  refine loadNKFrom_ct 0 6 as has (by simpa using hma) <|
    loadNKFrom_ct 0 6 bs hbs (by simpa using hmb) ?_
  refine hcore as bs has hbs _ fun zs hzs => ?_
  refine storeArgsFromK_ct_mem 0 out0 (zs.map Arg.var) (by simp [hout, hzs]) (by simpa using hmo)
    fun m' hm' => ?_
  rw [show o + BitVec.ofNat 64 (8 * 0) = o by simp, map_arg_var_val] at hm'
  have hk' := hk zs m' hzs hm'
  dsimp only [wpGen, eccBinLeak] at hk' ⊢
  rw [loadNLeak_6_eq, loadNLeak_6_eq, List.length_map, hzs, storeArgsLeak_6_eq]
  simpa only [List.append_assoc] using hk'

public theorem p384Mul_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      p384Mul.wpGen ObsSem.ct Γ args m tr Q X :=
  p384Bin_ct_of_core Γ p384MulCoreK fun as bs _ hbs _ hk => by
    unfold p384MulCoreK
    refine p384WbwLoopK_ct' (bs.map Arg.var) (by simp [hbs]) (as.map Arg.var) _ _ rfl
      fun acc7 hacc7 => condSubK_len_ct 6 acc7 p384Limbs7BV (by omega) _ hk

public theorem p384Add_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      p384Add.wpGen ObsSem.ct Γ args m tr Q X :=
  p384Bin_ct_of_core Γ p384AddCoreK fun as _ has _ _ hk => by
    unfold p384AddCoreK
    refine addK_len_ct _ _ _ fun s6 c hs6 => ?_
    dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
    exact ⟨rfl, condSubK_len_ct 6 _ _ (by simp [hs6, has]) _ hk⟩

public theorem p384Sub_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      p384Sub.wpGen ObsSem.ct Γ args m tr Q X :=
  p384Bin_ct_of_core Γ p384SubCoreK fun as _ has _ _ hk => by
    unfold p384SubCoreK
    refine subBorrowK_len_ct _ _ _ _ fun d6 bw hd6 => ?_
    refine addK_len_ct _ _ _ fun s6 _ hs6 => ?_
    refine selectNK_len_ct bw s6 d6 _ (by omega) fun zs hzs => hk zs (by simp [hzs, hs6, hd6, has])

public theorem p384Opp_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, feOppCtSpec args m tr Q X →
      p384Opp.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨out, pa, ⟨⟩⟩ m tr Q X hspec
  refine feUn6Layouts_ct (G := fun o a => p384Opp.wpGen ObsSem.ct Γ (o, a, ()) m tr Q X)
    (fun o a as out0 _ _ has hout hma hmo hk => ?_) hspec
  dsimp only [Func.wpGen, p384Opp, loadNK, storeNK, p384SubCoreK]
  refine loadNKFrom_ct 0 6 as has (by simpa using hma) ?_
  refine subBorrowK_len_ct _ _ _ _ fun d6 bw hd6 => ?_
  refine addK_len_ct _ _ _ fun s6 _ hs6 => ?_
  refine selectNK_len_ct bw s6 d6 _ (by omega) fun zs hzs => ?_
  have hzs6 : zs.length = 6 := by simp [hzs, hs6, hd6]
  refine storeArgsFromK_ct_mem 0 out0 (zs.map Arg.var) (by simp [hout, hzs6]) (by simpa using hmo)
    fun m' hm' => ?_
  rw [show o + BitVec.ofNat 64 (8 * 0) = o by simp, map_arg_var_val] at hm'
  have hk' := hk zs m' hzs6 hm'
  dsimp only [wpGen, eccUnLeak] at hk' ⊢
  rw [loadNLeak_6_eq, List.length_map, hzs6, storeArgsLeak_6_eq]
  simpa only [List.append_assoc] using hk'

public theorem p384Selectznz_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      p384Selectznz.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨out, cond, pa, pb, ⟨⟩⟩ m tr Q X hspec
  dsimp only [feSelCtSpec, feBinCtSpec] at hspec
  refine feBin6Layouts_ct (X := X)
    (G := fun o a b => p384Selectznz.wpGen ObsSem.ct Γ (o, cond, a, b, ()) m tr Q X)
    (fun o a b as bs out0 _ _ _ has hbs hout hma hmb hmo hk => ?_) hspec
  dsimp only [Func.wpGen, p384Selectznz, loadNK, storeNK]
  refine loadNKFrom_ct 0 6 as has (by simpa using hma) <|
    loadNKFrom_ct 0 6 bs hbs (by simpa using hmb) ?_
  refine ⟨rfl, selectNK_len_ct _ _ _ _ (by simp [has, hbs]) fun zs hzs => ?_⟩
  have hzs6 : zs.length = 6 := by simp [hzs, hbs]
  refine storeArgsFromK_ct_mem 0 out0 (zs.map Arg.var) (by simp [hout, hzs6]) (by simpa using hmo)
    fun m' hm' => ?_
  rw [show o + BitVec.ofNat 64 (8 * 0) = o by simp, map_arg_var_val] at hm'
  have hk' := hk zs m' hzs6 hm'
  dsimp only [wpGen, eccBinLeak] at hk' ⊢
  rw [loadNLeak_6_eq, loadNLeak_6_eq, List.length_map, hzs6, storeArgsLeak_6_eq]
  simpa only [List.append_assoc] using hk'

public theorem p384Sqr_ct_ok (Γ : WpEnvG LeakTrace)
    (hMul : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      Γ.call "p384_mul" [i64, i64, i64] [] args m tr Q X) :
    ∀ args m tr Q X, feSqrCtSpec args m tr Q X →
      p384Sqr.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨out, pa, ⟨⟩⟩ m tr Q X hspec
  refine feUn6Layouts_ct (G := fun o a => p384Sqr.wpGen ObsSem.ct Γ (o, a, ()) m tr Q X)
    (fun o a as out0 Ra Rout has hout hma hmo hk => ?_) hspec
  obtain ⟨a0, a1, a2, a3, a4, a5, rfl⟩ := list6_bv_eq has
  dsimp only [Func.wpGen, p384Sqr, copy6K]
  refine load6K_ct hma <| store6K_ct hout hmo fun m1 hm1 => ?_
  refine ⟨fun _ m' tr' => (feAny o ⋆ Rout) m' ∧
      tr' = (tr ++ eccLoad6Leak a ++ eccStore6Leak o) ++ eccCall3Leak "p384_mul" o o o,
    fun _ _ _ _ _ => False, ?_,
    fun _ m' _ ⟨hm', htr⟩ => ?_, fun _ _ _ _ _ hx => nomatch hx⟩
  · exact hMul (o, o, o, ()) m1 _ _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, Rout,
      feAny_intro rfl hm1, fun _ h =>
        ⟨h, by dsimp only [vals, Arg.val, eccCall3Leak]
               rw [List.append_assoc, List.singleton_append]⟩⟩)
  · obtain ⟨rs, hrs, hm2⟩ := feAny_elim hm'
    have hk' := hk rs m' hrs hm2
    rw [htr]; dsimp only [wpGen, p384SqrBodyLeak, eccCopy6Leak] at hk' ⊢
    simpa only [List.append_assoc] using hk'

/-! ### `MemSplit` & Composite CT Stepping Helpers -/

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

section CtSteps
variable {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
  {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}

private theorem eccLoad6K_ct {p : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val (ContG LeakTrace) rs}
    (hm : (feAny p ⋆ R) m)
    (hk : ∀ x0 x1 x2 x3 x4 x5,
      wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3 x4 x5) m (tr ++ eccLoad6Leak p)) :
    wpGen ObsSem.ct Γ Q X (load6K p k) m tr := by
  obtain ⟨xs, hxs, hm'⟩ := feAny_elim hm
  obtain ⟨x0, x1, x2, x3, x4, x5, rfl⟩ := list6_bv_eq hxs
  exact load6K_ct hm' (hk x0 x1 x2 x3 x4 x5)

private theorem eccLoad6K_feMem_ct {p : BitVec 64} {v : Nat} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val (ContG LeakTrace) rs}
    (hm : (feMem p v ⋆ R) m)
    (hk : ∀ x0 x1 x2 x3 x4 x5, limbsVal [x0, x1, x2, x3, x4, x5] = v → v < p384 →
      wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3 x4 x5) m (tr ++ eccLoad6Leak p)) :
    wpGen ObsSem.ct Γ Q X (load6K p k) m tr := by
  obtain ⟨xs, hxs, hv, hlt, hm'⟩ := feMem_elim hm
  obtain ⟨x0, x1, x2, x3, x4, x5, rfl⟩ := list6_bv_eq hxs
  exact load6K_ct hm' (hk x0 x1 x2 x3 x4 x5 hv hlt)

private theorem eccStore6K_ct {p x0 x1 x2 x3 x4 x5 : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (hm : (feAny p ⋆ R) m)
    (hk : ∀ m', (feAny p ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccStore6Leak p)) :
    wpGen ObsSem.ct Γ Q X (store6K p x0 x1 x2 x3 x4 x5 k) m tr := by
  obtain ⟨old, hold, hm'⟩ := feAny_elim hm
  exact store6K_ct hold hm' fun m' h => hk m' (feAny_intro rfl h)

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

private theorem eccStoreConst6K_ct {p c0 c1 c2 c3 c4 c5 : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (hm : (feAny p ⋆ R) m)
    (hk : ∀ m', (feAny p ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccStore6Leak p)) :
    wpGen ObsSem.ct Γ Q X (storeConst6K p c0 c1 c2 c3 c4 c5 k) m tr := by
  obtain ⟨old, hold, hm'⟩ := feAny_elim hm
  unfold storeConst6K storeArgsK
  refine storeArgsFromK_ct_mem 0 old [.imm c0, .imm c1, .imm c2, .imm c3, .imm c4, .imm c5]
    (by simp [hold]) (by simpa using hm') fun m' hm' => ?_
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at hm'
  have h := hk m' (feAny_intro rfl hm')
  simpa [storeArgsLeak_6_eq] using h

private theorem eccCopy6K_ct {dst src : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (hm : (feAny dst ⋆ feAny src ⋆ R) m)
    (hk : ∀ m', (feAny dst ⋆ feAny src ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCopy6Leak dst src)) :
    wpGen ObsSem.ct Γ Q X (copy6K dst src k) m tr := by
  unfold copy6K
  refine eccLoad6K_ct (R := feAny dst ⋆ R) (by fperm hm) fun _ _ _ _ _ _ =>
    eccStore6K_ct (R := feAny src ⋆ R) (by fperm hm) fun m' hm' => ?_
  have h := hk m' (by fperm hm')
  dsimp only [eccCopy6Leak] at h
  simpa only [List.append_assoc] using h

private theorem eccCopy6K_alias_ct {p : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (hm : (feAny p ⋆ R) m)
    (hk : ∀ m', (feAny p ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCopy6Leak p p)) :
    wpGen ObsSem.ct Γ Q X (copy6K p p k) m tr := by
  unfold copy6K
  refine eccLoad6K_ct hm fun _ _ _ _ _ _ => eccStore6K_ct hm fun m' hm' => ?_
  have h := hk m' hm'
  dsimp only [eccCopy6Leak] at h
  simpa only [List.append_assoc] using h

private theorem eccIsZero6K_ct {p : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs} (hm : (feAny p ⋆ R) m)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k v) m (tr ++ eccLoad6Leak p)) :
    wpGen ObsSem.ct Γ Q X (isZero6K p k) m tr := by
  unfold isZero6K
  refine eccLoad6K_ct hm fun _ _ _ _ _ _ => ?_
  exact ct_or_step _ _ _ <| ct_or_step _ _ _ <| ct_or_step _ _ _ <|
    ct_or_step _ _ _ <| ct_or_step _ _ _ <| ct_eq_step _ _ _ <| ct_select_step _ _ _ _ (hk _)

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

private theorem eccLtP384K_true_ct {x0 x1 x2 x3 x4 x5 : BitVec 64}
    (hlt : limbsVal [x0, x1, x2, x3, x4, x5] < p384)
    {k : Bool → Expr Val (ContG LeakTrace) rs}
    (hk : wpGen ObsSem.ct Γ Q X (k true) m tr) :
    wpGen ObsSem.ct Γ Q X (ltP384EccK x0 x1 x2 x3 x4 x5 k) m tr := by
  unfold ltP384EccK ltLimbs6K
  refine ct_subb_step _ _ _ _ fun _ _ h0 => ct_subb_step _ _ _ _ fun _ _ h1 =>
    ct_subb_step _ _ _ _ fun _ _ h2 => ct_subb_step _ _ _ _ fun _ _ h3 =>
    ct_subb_step _ _ _ _ fun _ _ h4 => ct_subb_step _ _ _ _ fun _ w5 h5 => ?_
  simp only [Arg.val, Bool.toNat_false, Nat.add_zero] at h0 h1 h2 h3 h4 h5
  have hw5 : w5 = true := (ltP384Ecc_borrow_iff h0 h1 h2 h3 h4 h5).mpr hlt
  rwa [hw5]

private theorem ct_offsetK_step (base off : BitVec 64)
    (k : BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (base + off)) m tr) :
    wpGen ObsSem.ct Γ Q X (offsetK base off k) m tr := by
  unfold offsetK
  by_cases h0 : (off == 0#64) = true
  · have heq : off = 0#64 := beq_iff_eq.mp h0; rw [ite_eq_left h0]; simpa [heq] using hk
  · rw [ite_eq_right h0]; exact ct_add_step base off (fun (p, ()) => k p) hk

private theorem eccIsZero12K_ct {p : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs} (hm : (affAny p ⋆ R) m)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k v) m (tr ++ eccLoad6Leak p ++ eccLoad6Leak (p + 48#64))) :
    wpGen ObsSem.ct Γ Q X (isZero12K p k) m tr := by
  unfold isZero12K
  refine eccLoad6K_ct (R := feAny (p + 48#64) ⋆ R) (by fperm [affAny] hm) fun _ _ _ _ _ _ => ?_
  refine ct_offsetK_step p 48#64 _ <|
    eccLoad6K_ct (R := feAny p ⋆ R) (by fperm [affAny] hm) fun _ _ _ _ _ _ => ?_
  exact ct_or_step _ _ _ <| ct_or_step _ _ _ <| ct_or_step _ _ _ <|
    ct_or_step _ _ _ <| ct_or_step _ _ _ <| ct_or_step _ _ _ <|
    ct_or_step _ _ _ <| ct_or_step _ _ _ <| ct_or_step _ _ _ <|
    ct_or_step _ _ _ <| ct_or_step _ _ _ <| ct_eq_step _ _ _ <| ct_select_step _ _ _ _ (hk _)

private theorem eccExtractBit6K_ct (k0 k1 k2 k3 k4 k5 bitIdx : BitVec 64)
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ b, wpGen ObsSem.ct Γ Q X (k b) m tr) :
    wpGen ObsSem.ct Γ Q X (extractBit6K k0 k1 k2 k3 k4 k5 bitIdx k) m tr := by
  unfold extractBit6K
  refine ct_lshr_step _ _ _ fun _ => ct_and_step _ _ _ ?_
  refine ct_eq_step _ _ _ <| ct_eq_step _ _ _ <| ct_eq_step _ _ _ <|
    ct_eq_step _ _ _ <| ct_eq_step _ _ _ ?_
  refine ct_select_step _ _ _ _ <| ct_select_step _ _ _ _ <| ct_select_step _ _ _ _ <|
    ct_select_step _ _ _ _ <| ct_select_step _ _ _ _ ?_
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

private theorem ctStoreConst6K {p c0 c1 c2 c3 c4 c5 : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny p) H R] {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccStore6Leak p)) :
    wpGen ObsSem.ct Γ Q X (storeConst6K p c0 c1 c2 c3 c4 c5 k) m tr :=
  eccStoreConst6K_ct (split1_fwd hm) fun m' hm' => hk m' (split1_bwd_of hm hm')

private theorem ctCopy6K {dst src : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny dst) H R₁] [MemSplit (feAny src) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCopy6Leak dst src)) :
    wpGen ObsSem.ct Γ Q X (copy6K dst src k) m tr :=
  eccCopy6K_ct (split2_fwd hm) fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ctCopy6K_alias {p : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny p) H R] {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCopy6Leak p p)) :
    wpGen ObsSem.ct Γ Q X (copy6K p p k) m tr :=
  eccCopy6K_alias_ct (split1_fwd hm) fun m' hm' => hk m' (split1_bwd_of hm hm')

private theorem ctBinDisj {f : Sym} {out pa pb : BitVec 64} {H R₁ R₂ R₃ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂] [MemSplit (feAny pb) R₂ R₃]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p384EccCtEnv Q X k m' (tr ++ eccCall3Leak f out pa pb))
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      p384EccCtEnv.call f [i64, i64, i64] [] args m tr Q X := by exact fun _ _ _ _ _ h => h) :
    wpGen ObsSem.ct p384EccCtEnv Q X (callVoid3K f out pa pb k) m tr :=
  let h0 : (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R₃) m := split3_fwd hm
  ct_void_call (hf _ m _ _ _ (Or.inl ⟨R₃, h0, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' (hm' : (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R₃) m') => hk m' (split3_bwd_of hm hm')

private theorem ctBinAliasA {f : Sym} {pa pb : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny pa) H R₁] [MemSplit (feAny pb) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p384EccCtEnv Q X k m' (tr ++ eccCall3Leak f pa pa pb))
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      p384EccCtEnv.call f [i64, i64, i64] [] args m tr Q X := by exact fun _ _ _ _ _ h => h) :
    wpGen ObsSem.ct p384EccCtEnv Q X (callVoid3K f pa pa pb k) m tr :=
  let h0 : (feAny pa ⋆ feAny pb ⋆ R₂) m := split2_fwd hm
  ct_void_call (hf _ m _ _ _ (Or.inr <| Or.inl ⟨rfl, R₂, h0,
    fun _ h => ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' (hm' : (feAny pa ⋆ feAny pb ⋆ R₂) m') => hk m' (split2_bwd_of hm hm')

private theorem ctBinAliasB {f : Sym} {pa pb : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny pa) H R₁] [MemSplit (feAny pb) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p384EccCtEnv Q X k m' (tr ++ eccCall3Leak f pb pa pb))
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      p384EccCtEnv.call f [i64, i64, i64] [] args m tr Q X := by exact fun _ _ _ _ _ h => h) :
    wpGen ObsSem.ct p384EccCtEnv Q X (callVoid3K f pb pa pb k) m tr :=
  let h0 : (feAny pa ⋆ feAny pb ⋆ R₂) m := split2_fwd hm
  ct_void_call (hf _ m _ _ _ (Or.inr <| Or.inr <| Or.inl ⟨rfl, R₂, h0,
    fun _ h => ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' (hm' : (feAny pa ⋆ feAny pb ⋆ R₂) m') => hk m' (split2_bwd_of hm hm')

private theorem ctBinAliasAB {f : Sym} {pa : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny pa) H R]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p384EccCtEnv Q X k m' (tr ++ eccCall3Leak f pa pa pa))
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      p384EccCtEnv.call f [i64, i64, i64] [] args m tr Q X := by exact fun _ _ _ _ _ h => h) :
    wpGen ObsSem.ct p384EccCtEnv Q X (callVoid3K f pa pa pa k) m tr :=
  let h0 : (feAny pa ⋆ R) m := split1_fwd hm
  ct_void_call (hf _ m _ _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, R, h0,
    fun _ h => ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' (hm' : (feAny pa ⋆ R) m') => hk m' (split1_bwd_of hm hm')

private theorem ctBinSameIn {f : Sym} {out pa : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p384EccCtEnv Q X k m' (tr ++ eccCall3Leak f out pa pa))
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      p384EccCtEnv.call f [i64, i64, i64] [] args m tr Q X := by exact fun _ _ _ _ _ h => h) :
    wpGen ObsSem.ct p384EccCtEnv Q X (callVoid3K f out pa pa k) m tr :=
  let h0 : (feAny out ⋆ feAny pa ⋆ R₂) m := split2_fwd hm
  ct_void_call (hf _ m _ _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, R₂, h0,
    fun _ h => ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' (hm' : (feAny out ⋆ feAny pa ⋆ R₂) m') => hk m' (split2_bwd_of hm hm')

private theorem ctSqrDisj {out pa : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p384EccCtEnv Q X k m' (tr ++ eccCallSqrLeak out pa)) :
    wpGen ObsSem.ct p384EccCtEnv Q X (callVoid2K "p384_sqr" out pa k) m tr :=
  let h0 : (feAny out ⋆ feAny pa ⋆ R₂) m := split2_fwd hm
  ct_void_call (Γ := p384EccCtEnv) (P := feAny out ⋆ feAny pa ⋆ R₂)
    (Or.inl ⟨R₂, h0, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩)
    fun m' (hm' : (feAny out ⋆ feAny pa ⋆ R₂) m') => hk m' (split2_bwd_of hm hm')

private theorem ctSqrAlias {pa : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny pa) H R]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p384EccCtEnv Q X k m' (tr ++ eccCallSqrLeak pa pa)) :
    wpGen ObsSem.ct p384EccCtEnv Q X (callVoid2K "p384_sqr" pa pa k) m tr :=
  let h0 : (feAny pa ⋆ R) m := split1_fwd hm
  ct_void_call (Γ := p384EccCtEnv) (P := feAny pa ⋆ R)
    (Or.inr ⟨rfl, R, h0, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩)
    fun m' (hm' : (feAny pa ⋆ R) m') => hk m' (split1_bwd_of hm hm')

private theorem ctOppDisj {out pa : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' →
      wpGen ObsSem.ct p384EccCtEnv Q X k m' (tr ++ eccCall2Leak "p384_opp" out pa)) :
    wpGen ObsSem.ct p384EccCtEnv Q X (callVoid2K "p384_opp" out pa k) m tr :=
  let h0 : (feAny out ⋆ feAny pa ⋆ R₂) m := split2_fwd hm
  ct_void_call (Γ := p384EccCtEnv) (P := feAny out ⋆ feAny pa ⋆ R₂)
    (Or.inl ⟨R₂, h0, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩)
    fun m' (hm' : (feAny out ⋆ feAny pa ⋆ R₂) m') => hk m' (split2_bwd_of hm hm')

private theorem ctOppAlias {pa : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny pa) H R]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' →
      wpGen ObsSem.ct p384EccCtEnv Q X k m' (tr ++ eccCall2Leak "p384_opp" pa pa)) :
    wpGen ObsSem.ct p384EccCtEnv Q X (callVoid2K "p384_opp" pa pa k) m tr :=
  let h0 : (feAny pa ⋆ R) m := split1_fwd hm
  ct_void_call (Γ := p384EccCtEnv) (P := feAny pa ⋆ R)
    (Or.inr ⟨rfl, R, h0, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩)
    fun m' (hm' : (feAny pa ⋆ R) m') => hk m' (split1_bwd_of hm hm')

private theorem callCtSelDisj
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p384_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {out cond pa pb : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R) m)
    (hk : ∀ m', (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCallSelLeak out pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid4K "p384_selectznz" out cond pa pb k) m tr :=
  ct_void_call (hSel _ m _ _ _ (Or.inl ⟨R, hm, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩)) hk

private theorem callCtSelAliasA
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p384_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {cond pa pb : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (feAny pa ⋆ feAny pb ⋆ R) m)
    (hk : ∀ m', (feAny pa ⋆ feAny pb ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCallSelLeak pa pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid4K "p384_selectznz" pa cond pa pb k) m tr :=
  ct_void_call (hSel _ m _ _ _ (Or.inr <| Or.inl ⟨rfl, R, hm, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩)) hk

private theorem pointSelectK_ct_disj
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p384_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {out cond pa pb : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (jacAny out ⋆ jacAny pa ⋆ jacAny pb ⋆ R) m)
    (hk : ∀ m', (jacAny out ⋆ jacAny pa ⋆ jacAny pb ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccPointSelLeak out pa pb)) :
    wpGen ObsSem.ct Γ Q X (pointSelectK out cond pa pb k) m tr := by
  unfold pointSelectK
  rw [jacAny_eq out, jacAny_eq pa, jacAny_eq pb] at hm
  refine callCtSelDisj hSel (split3_fwd hm) fun _ hm' => ?_
  have hm := split3_bwd_of hm hm'
  refine ct_offsetK_step out 48#64 _ <| ct_offsetK_step pa 48#64 _ <| ct_offsetK_step pb 48#64 _ ?_
  refine callCtSelDisj hSel (split3_fwd hm) fun _ hm' => ?_
  have hm := split3_bwd_of hm hm'
  refine ct_offsetK_step out 96#64 _ <| ct_offsetK_step pa 96#64 _ <| ct_offsetK_step pb 96#64 _ ?_
  refine callCtSelDisj hSel (split3_fwd hm) fun m' hm' => ?_
  have h := hk m' (by rw [jacAny_eq out, jacAny_eq pa, jacAny_eq pb]; exact split3_bwd_of hm hm')
  dsimp only [eccPointSelLeak] at h
  simpa only [List.append_assoc] using h

private theorem pointSelectK_ct_aliasA
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p384_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {cond pa pb : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (jacAny pa ⋆ jacAny pb ⋆ R) m)
    (hk : ∀ m', (jacAny pa ⋆ jacAny pb ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccPointSelLeak pa pa pb)) :
    wpGen ObsSem.ct Γ Q X (pointSelectK pa cond pa pb k) m tr := by
  unfold pointSelectK
  rw [jacAny_eq pa, jacAny_eq pb] at hm
  refine callCtSelAliasA hSel (split2_fwd hm) fun _ hm' => ?_
  have hm := split2_bwd_of hm hm'
  refine ct_offsetK_step pa 48#64 _ <| ct_offsetK_step pa 48#64 _ <| ct_offsetK_step pb 48#64 _ ?_
  refine callCtSelAliasA hSel (split2_fwd hm) fun _ hm' => ?_
  have hm := split2_bwd_of hm hm'
  refine ct_offsetK_step pa 96#64 _ <| ct_offsetK_step pa 96#64 _ <| ct_offsetK_step pb 96#64 _ ?_
  refine callCtSelAliasA hSel (split2_fwd hm) fun m' hm' => ?_
  have h := hk m' (by rw [jacAny_eq pa, jacAny_eq pb]; exact split2_bwd_of hm hm')
  dsimp only [eccPointSelLeak] at h
  simpa only [List.append_assoc] using h

private theorem ctFeSqrN {px n : BitVec 64} {H R : Mem 64 → Prop} [MemSplit (feAny px) H R]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p384EccCtEnv Q X k m' (tr ++ feSqrNCallLeak px n.toNat))
    (hn : 1 ≤ n.toNat := by decide) :
    wpGen ObsSem.ct p384EccCtEnv Q X (callVoid2ImmK "p384_fe_sqr_n" px n k) m tr :=
  let h0 : (feAny px ⋆ R) m := split1_fwd hm
  ct_void_call (Γ := p384EccCtEnv) (P := feAny px ⋆ R)
    ⟨hn, R, h0, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩
    fun m' (hm' : (feAny px ⋆ R) m') => hk m' (split1_bwd_of hm hm')

end CtSteps

/-- `ObsSem.ct` contract for `p384_fe_sqr_n(px, n)` (`n` public, limbs secret). -/
public theorem p384FeSqrN_ct_ok :
    ∀ args m tr Q X, feSqrNCtSpec args m tr Q X →
      p384FeSqrN.wpGen ObsSem.ct p384EccCtEnv args m tr Q X := by
  rintro ⟨px, n, ⟨⟩⟩ m tr Q X ⟨hn, R, hm, hk⟩
  dsimp only [Func.wpGen, p384FeSqrN]
  refine wpGen_ct_loop_break
    (BrkPost := fun _ m' tr' => (feAny px ⋆ R) m' ∧ tr' = tr ++ feSqrNBodyLeak px n.toNat)
    (Inv := fun r (cnt, ()) m' tr' =>
      r = cnt.toNat ∧ 1 ≤ cnt.toNat ∧ (feAny px ⋆ R) m' ∧
      tr' ++ feSqrNBodyLeak px cnt.toNat = tr ++ feSqrNBodyLeak px n.toNat)
    ?_ ?_ ?_
  · rintro _ ⟨⟩ m' tr' ⟨hm', rfl⟩; exact hk m' hm'
  · rintro B L _ ⟨cnt, ⟨⟩⟩ m' tr' hB hL ⟨rfl, hcnt, hm', htr⟩
    dsimp only [Blocks.get]
    refine ctBinAliasAB hm' fun m1 hm1 => ?_
    refine ct_sub_step cnt 1#64 _ <| ct_cnel_step (cnt - 1#64) 0#64 _ ⟨fun hne => ?_, fun hze => ?_⟩
    · have ⟨hpos, hge2⟩ := bv_sub1_pos hcnt (of_decide_eq_true hne)
      have hstep : feSqrNBodyLeak px cnt.toNat =
          eccCall3Leak "p384_mul" px px px ++ [.branch true] ++
          feSqrNBodyLeak px (cnt.toNat - 1) := by
        obtain ⟨k, hkEq⟩ : ∃ k, cnt.toNat = k + 2 := ⟨cnt.toNat - 2, (Nat.sub_add_cancel hge2).symm⟩
        rw [hkEq]; rfl
      rw [hne]
      exact hL (cnt - 1#64).toNat (cnt - 1#64, ()) m1 _
        (bv_sub1_toNat hcnt ▸ Nat.sub_lt hcnt (by decide))
        ⟨rfl, hpos, hm1, by rw [bv_sub1_toNat hcnt, ← htr, hstep]; simp only [List.append_assoc]⟩
    · have hcnt1 := bv_sub1_eq_one hcnt
        (Classical.not_not.mp (of_decide_eq_false (by simpa using hze)))
      have hstep : feSqrNBodyLeak px cnt.toNat =
          eccCall3Leak "p384_mul" px px px ++ [.branch false] := by
        rw [hcnt1]; rfl
      rw [hze]; exact hB () m1 _ ⟨hm1, by rw [← htr, hstep]; simp only [List.append_assoc]⟩
  · intro _ L _ hL
    exact hL n.toNat (n, ()) m tr ⟨rfl, hn, hm, rfl⟩

/-- Shared CT core for `p384_fe_inv(out, pa, ws)` up to the final multiply. -/
private theorem p384FeInv_ct_gen {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} {out pa ws : BitVec 64} {R : Mem 64 → Prop}
    (hm : (feAny pa ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (feAny pa ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p384EccCtEnv Q X (callVoid3K "p384_mul" out (ws + 240#64) pa (.ret ())) m'
        (tr ++ feInvCoreLeak pa ws)) :
    p384FeInv.wpGen ObsSem.ct p384EccCtEnv (out, pa, ws, ()) m tr Q X := by
  rw [wsMem_6_eq] at hm
  dsimp only [Func.wpGen, p384FeInv]
  refine ct_offsetK_step ws 0#64 _ <| ct_offsetK_step ws 48#64 _ <| ct_offsetK_step ws 96#64 _ <|
    ct_offsetK_step ws 144#64 _ <| ct_offsetK_step ws 192#64 _ <| ct_offsetK_step ws 240#64 _ ?_
  rw [BitVec.add_zero]
  refine ctSqrDisj hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctSqrDisj hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctCopy6K hm fun _ hm => ctFeSqrN hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctCopy6K hm fun _ hm => ctFeSqrN hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctCopy6K hm fun _ hm => ctFeSqrN hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctCopy6K hm fun _ hm => ctFeSqrN hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctCopy6K hm fun _ hm => ctFeSqrN hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctCopy6K hm fun _ hm => ctFeSqrN hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctCopy6K hm fun _ hm => ctFeSqrN hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctFeSqrN hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctFeSqrN hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctFeSqrN hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctFeSqrN hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctFeSqrN hm fun _ hm => ?_
  refine Eq.ndrec (motive := fun t => wpGen ObsSem.ct p384EccCtEnv Q X _ _ t)
    (hk _ (by rw [wsMem_6_eq]; exact hm)) ?_
  dsimp only [feInvCoreLeak]
  simp only [List.append_assoc,
    show (2#64 : BitVec 64).toNat = 2 from rfl, show (3#64 : BitVec 64).toNat = 3 from rfl,
    show (6#64 : BitVec 64).toNat = 6 from rfl, show (15#64 : BitVec 64).toNat = 15 from rfl,
    show (30#64 : BitVec 64).toNat = 30 from rfl, show (31#64 : BitVec 64).toNat = 31 from rfl,
    show (60#64 : BitVec 64).toNat = 60 from rfl, show (94#64 : BitVec 64).toNat = 94 from rfl,
    show (120#64 : BitVec 64).toNat = 120 from rfl]

/-- `ObsSem.ct` contract for `p384_fe_inv(out, pa, ws)`. -/
public theorem p384FeInv_ct_ok :
    ∀ args m tr Q X, feInvCtSpec args m tr Q X →
      p384FeInv.wpGen ObsSem.ct p384EccCtEnv args m tr Q X := by
  rintro ⟨out, pa, ws, ⟨⟩⟩ m tr Q X h
  dsimp only [feInvCtSpec] at h
  rcases h with ⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩
  · refine p384FeInv_ct_gen (R := feAny out ⋆ R) (by fperm hm) fun _ hm => ?_
    rw [wsMem_6_eq] at hm
    refine ctBinDisj hm fun _ hm => ?_
    dsimp only [wpGen]
    refine Eq.ndrec (motive := fun t => Q () _ t)
      (hk _ (by rw [wsMem_6_eq]; fperm hm)) ?_
    dsimp only [feInvBodyLeak]; simp only [List.append_assoc]
  · refine p384FeInv_ct_gen hm fun _ hm => ?_
    rw [wsMem_6_eq] at hm
    refine ctBinAliasB hm fun _ hm => ?_
    dsimp only [wpGen]
    refine Eq.ndrec (motive := fun t => Q () _ t)
      (hk _ (by rw [wsMem_6_eq]; exact hm)) ?_
    dsimp only [feInvBodyLeak]; simp only [List.append_assoc]

/-- Two-layout `ObsSem.ct` contract (`disjoint ∨ out = pp`) for `p384_point_neg(out, pp)`. -/
public theorem p384PointNeg_ct_ok :
    ∀ args m tr Q X, pointNegCtSpec args m tr Q X →
      p384PointNeg.wpGen ObsSem.ct p384EccCtEnv args m tr Q X := by
  rintro ⟨out, pp, ⟨⟩⟩ m tr Q X h
  dsimp only [pointNegCtSpec] at h
  rcases h with ⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩
  · dsimp only [Func.wpGen, p384PointNeg]
    rw [jacAny_eq out, jacAny_eq pp] at hm
    refine ctCopy6K hm fun _ hm => ?_
    refine ct_offsetK_step out 48#64 _ <| ct_offsetK_step pp 48#64 _ ?_
    refine ctOppDisj hm fun _ hm => ?_
    refine ct_offsetK_step out 96#64 _ <| ct_offsetK_step pp 96#64 _ ?_
    refine ctCopy6K hm fun _ hm => ?_
    dsimp only [wpGen]
    refine Eq.ndrec (motive := fun t => Q () _ t)
      (hk _ (by rw [jacAny_eq out, jacAny_eq pp]; exact hm)) ?_
    dsimp only [pointNegBodyLeak]; simp only [List.append_assoc]
  · dsimp only [Func.wpGen, p384PointNeg]
    rw [jacAny_eq out] at hm
    refine ctCopy6K_alias hm fun _ hm => ?_
    refine ct_offsetK_step out 48#64 _ <| ct_offsetK_step out 48#64 _ ?_
    refine ctOppAlias hm fun _ hm => ?_
    refine ct_offsetK_step out 96#64 _ <| ct_offsetK_step out 96#64 _ ?_
    refine ctCopy6K_alias hm fun _ hm => ?_
    dsimp only [wpGen]
    refine Eq.ndrec (motive := fun t => Q () _ t)
      (hk _ (by rw [jacAny_eq out]; exact hm)) ?_
    dsimp only [pointNegBodyLeak]; simp only [List.append_assoc]

public theorem p384PointNeg_isCT :
    Func.IsCT (Pub := P384PointNegPub) (Sec := P384PointNegSec)
      p384EccCtEnv p384PointNeg
      (fun pub _ => (pub.out, pub.pp, ())) (fun _ sec => sec.m)
      p384PointNegValid p384PointNegPubLeak := by
  rintro ⟨out, pp⟩ ⟨R, m⟩ tr₀ h
  dsimp only [p384PointNegValid] at h
  rcases h with hm | ⟨rfl, hm⟩
  · refine p384PointNeg_ct_ok (out, pp, ()) m tr₀ _ _ (Or.inl ⟨R, by fperm hm, fun _ _ => rfl⟩)
  · refine p384PointNeg_ct_ok (out, out, ()) m tr₀ _ _ (Or.inr ⟨rfl, R, hm, fun _ _ => rfl⟩)

private theorem p384PointDouble_ct_gen {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} {out pp ws : BitVec 64} {R : Mem 64 → Prop}
    (hm : (jacAny pp ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacAny pp ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p384EccCtEnv Q X
        (copy6K out (ws + 96#64) <| offsetK out 48#64 fun outY =>
          copy6K outY (ws + 192#64) <| offsetK out 96#64 fun outZ =>
            copy6K outZ (ws + 240#64) (.ret ())) m'
        (tr ++ pointDoubleCoreLeak pp ws)) :
    p384PointDouble.wpGen ObsSem.ct p384EccCtEnv (out, pp, ws, ()) m tr Q X := by
  rw [jacAny_eq pp, wsMem_6_eq] at hm
  dsimp only [Func.wpGen, p384PointDouble]
  refine ct_offsetK_step pp 0#64 _ <| ct_offsetK_step pp 48#64 _ <| ct_offsetK_step pp 96#64 _ <|
    ct_offsetK_step ws 0#64 _ <| ct_offsetK_step ws 48#64 _ <| ct_offsetK_step ws 96#64 _ <|
    ct_offsetK_step ws 144#64 _ <| ct_offsetK_step ws 192#64 _ <| ct_offsetK_step ws 240#64 _ ?_
  rw [BitVec.add_zero, BitVec.add_zero]
  refine ctSqrDisj hm fun _ hm => ctSqrDisj hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctBinDisj hm fun _ hm => ctBinDisj hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctBinSameIn hm fun _ hm => ctBinAliasA hm fun _ hm => ctBinSameIn hm fun _ hm =>
    ctBinAliasAB hm fun _ hm => ctBinSameIn hm fun _ hm => ctSqrDisj hm fun _ hm =>
    ctBinAliasA hm fun _ hm => ctBinDisj hm fun _ hm => ctSqrAlias hm fun _ hm =>
    ctBinAliasA hm fun _ hm => ctBinAliasA hm fun _ hm => ctSqrDisj hm fun _ hm =>
    ctBinAliasAB hm fun _ hm => ctBinAliasAB hm fun _ hm => ctBinAliasAB hm fun _ hm =>
    ctBinAliasA hm fun _ hm => ctBinAliasB hm fun _ hm => ctBinAliasA hm fun _ hm => ?_
  refine Eq.ndrec (motive := fun t => wpGen ObsSem.ct p384EccCtEnv Q X _ _ t)
    (hk _ (by rw [jacAny_eq pp, wsMem_6_eq]; exact hm)) ?_
  dsimp only [pointDoubleCoreLeak]; simp only [List.append_assoc]

private theorem p384PointDouble_copyOut_ct {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} {out pp ws : BitVec 64} {R : Mem 64 → Prop}
    (hm : (jacAny out ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacAny out ⋆ wsMem 6 ws ⋆ R) m' → Q () m' (tr ++ pointDoubleBodyLeak out pp ws)) :
    wpGen ObsSem.ct p384EccCtEnv Q X
      (copy6K out (ws + 96#64) <| offsetK out 48#64 fun outY =>
        copy6K outY (ws + 192#64) <| offsetK out 96#64 fun outZ =>
          copy6K outZ (ws + 240#64) (.ret ())) m
      (tr ++ pointDoubleCoreLeak pp ws) := by
  rw [jacAny_eq out, wsMem_6_eq] at hm
  refine ctCopy6K hm fun _ hm => ?_
  refine ct_offsetK_step out 48#64 _ ?_; refine ctCopy6K hm fun _ hm => ?_
  refine ct_offsetK_step out 96#64 _ ?_; refine ctCopy6K hm fun _ hm => ?_
  dsimp only [wpGen]
  refine Eq.ndrec (motive := fun t => Q () _ t)
    (hk _ (by rw [jacAny_eq out, wsMem_6_eq]; exact hm)) ?_
  dsimp only [pointDoubleBodyLeak]; simp only [List.append_assoc]

public theorem p384PointDouble_ct_ok :
    ∀ args m tr Q X, pointDoubleCtSpec args m tr Q X →
      p384PointDouble.wpGen ObsSem.ct p384EccCtEnv args m tr Q X := by
  rintro ⟨out, pp, ws, ⟨⟩⟩ m tr Q X h
  dsimp only [pointDoubleCtSpec] at h
  rcases h with ⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩
  · exact p384PointDouble_ct_gen (R := jacAny out ⋆ R) (by fperm hm) fun _ hm =>
      p384PointDouble_copyOut_ct (R := jacAny pp ⋆ R) (by fperm hm) fun m' hm' =>
        hk m' (by fperm hm')
  · exact p384PointDouble_ct_gen hm fun _ hm => p384PointDouble_copyOut_ct hm hk

section CtEccCalls
variable {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
  {m : Mem 64} {tr : LeakTrace} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}

private theorem callCtPointDoubleDisj {out pp ws : BitVec 64}
    (hm : (jacAny out ⋆ jacAny pp ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacAny out ⋆ jacAny pp ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p384EccCtEnv Q X k m' (tr ++ pointDoubleCallLeak out pp ws)) :
    wpGen ObsSem.ct p384EccCtEnv Q X (callVoid3K "p384_point_double" out pp ws k) m tr :=
  ct_void_call (Or.inl ⟨R, hm, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩) hk

private theorem callCtPointDoubleAlias {pp ws : BitVec 64}
    (hm : (jacAny pp ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacAny pp ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p384EccCtEnv Q X k m' (tr ++ pointDoubleCallLeak pp pp ws)) :
    wpGen ObsSem.ct p384EccCtEnv Q X (callVoid3K "p384_point_double" pp pp ws k) m tr :=
  ct_void_call (Or.inr ⟨rfl, R, hm, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩) hk

private theorem callCtPointAddDisj {out pp pq ws : BitVec 64}
    (hm : (jacAny out ⋆ jacAny pp ⋆ jacAny pq ⋆ wsMem 12 ws ⋆ R) m)
    (hk : ∀ m', (jacAny out ⋆ jacAny pp ⋆ jacAny pq ⋆ wsMem 12 ws ⋆ R) m' →
      wpGen ObsSem.ct p384EccCtEnv Q X k m' (tr ++ pointAddCallLeak out pp pq ws)) :
    wpGen ObsSem.ct p384EccCtEnv Q X (callVoid4K "p384_point_add" out pp pq ws k) m tr :=
  ct_void_call ⟨R, hm, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩ hk

private theorem callCtFeInvDisj {out pa ws : BitVec 64}
    (hm : (feAny out ⋆ feAny pa ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (feAny out ⋆ feAny pa ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p384EccCtEnv Q X k m' (tr ++ feInvCallLeak out pa ws)) :
    wpGen ObsSem.ct p384EccCtEnv Q X (callVoid3K "p384_fe_inv" out pa ws k) m tr :=
  ct_void_call (Or.inl ⟨R, hm, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩) hk

private theorem callCtScalarmult {out pscalar ppt ws : BitVec 64}
    (hm : ((affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws) ⋆ R) m)
    (hk : ∀ m', ((affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws) ⋆ R) m' →
      wpGen ObsSem.ct p384EccCtEnv Q X k m'
        (tr ++ (.call "p384_scalarmult" :: p384ScalarmultPubLeak ⟨out, pscalar, ppt, ws⟩))) :
    wpGen ObsSem.ct p384EccCtEnv Q X (callVoid4K "p384_scalarmult" out pscalar ppt ws k) m tr :=
  ct_void_call ⟨R, hm, fun _ h =>
    ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩ hk

end CtEccCalls

private theorem p384PointAdd_core_ct {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} {out pp pq ws : BitVec 64} {R : Mem 64 → Prop}
    (hm : (jacAny pp ⋆ jacAny pq ⋆ wsMem 6 ws ⋆ jacAny (ws + 288#64) ⋆ R) m)
    (hk : ∀ c1 c2 c3 m',
      (jacAny pp ⋆ jacAny pq ⋆ wsMem 6 ws ⋆ jacAny (ws + 288#64) ⋆ R) m' →
      wpGen ObsSem.ct p384EccCtEnv Q X
        (pointSelectK (ws + 288#64) c1 (ws + 288#64) (ws + 432#64) <|
          pointSelectK (ws + 288#64) c2 (ws + 288#64) pp <|
          pointSelectK out c3 (ws + 288#64) pq (.ret ())) m'
        (tr ++
          eccCallSqrLeak ws (pp + 96#64) ++
          eccCallSqrLeak (ws + 48#64) (pq + 96#64) ++
          eccCall3Leak "p384_mul" (ws + 96#64) pp (ws + 48#64) ++
          eccCall3Leak "p384_mul" (ws + 144#64) pq ws ++
          eccCall3Leak "p384_mul" (ws + 48#64) (ws + 48#64) (pq + 96#64) ++
          eccCall3Leak "p384_mul" (ws + 192#64) (pp + 48#64) (ws + 48#64) ++
          eccCall3Leak "p384_mul" ws ws (pp + 96#64) ++
          eccCall3Leak "p384_mul" (ws + 240#64) (pq + 48#64) ws ++
          eccCall3Leak "p384_sub" ws (ws + 144#64) (ws + 96#64) ++
          eccCall3Leak "p384_sub" (ws + 48#64) (ws + 240#64) (ws + 192#64) ++
          eccLoad6Leak ws ++ eccLoad6Leak (ws + 48#64) ++
          eccLoad6Leak (pq + 96#64) ++ eccLoad6Leak (pp + 96#64) ++
          eccCallSqrLeak (ws + 144#64) ws ++
          eccCall3Leak "p384_mul" (ws + 240#64) ws (ws + 144#64) ++
          eccCall3Leak "p384_mul" (ws + 96#64) (ws + 96#64) (ws + 144#64) ++
          eccCallSqrLeak (ws + 144#64) (ws + 48#64) ++
          eccCall3Leak "p384_sub" (ws + 288#64) (ws + 144#64) (ws + 240#64) ++
          eccCall3Leak "p384_sub" (ws + 288#64) (ws + 288#64) (ws + 96#64) ++
          eccCall3Leak "p384_sub" (ws + 288#64) (ws + 288#64) (ws + 96#64) ++
          eccCall3Leak "p384_sub" (ws + 96#64) (ws + 96#64) (ws + 288#64) ++
          eccCall3Leak "p384_mul" (ws + 96#64) (ws + 48#64) (ws + 96#64) ++
          eccCall3Leak "p384_mul" (ws + 192#64) (ws + 192#64) (ws + 240#64) ++
          eccCall3Leak "p384_sub" (ws + 336#64) (ws + 96#64) (ws + 192#64) ++
          eccCall3Leak "p384_mul" (ws + 384#64) (pp + 96#64) (pq + 96#64) ++
          eccCall3Leak "p384_mul" (ws + 384#64) (ws + 384#64) ws)) :
    wpGen ObsSem.ct p384EccCtEnv Q X
      (offsetK pp 0#64 fun x1 => offsetK pp 48#64 fun y1 => offsetK pp 96#64 fun z1 =>
       offsetK pq 0#64 fun x2 => offsetK pq 48#64 fun y2 => offsetK pq 96#64 fun z2 =>
       offsetK ws 0#64 fun s0 => offsetK ws 48#64 fun s1 => offsetK ws 96#64 fun s2 =>
       offsetK ws 144#64 fun s3 => offsetK ws 192#64 fun s4 => offsetK ws 240#64 fun s5 =>
       offsetK ws 288#64 fun s6 => offsetK ws 336#64 fun s7 => offsetK ws 384#64 fun s8 =>
       callVoid2K "p384_sqr" s0 z1 <| callVoid2K "p384_sqr" s1 z2 <|
       callVoid3K "p384_mul" s2 x1 s1 <| callVoid3K "p384_mul" s3 x2 s0 <|
       callVoid3K "p384_mul" s1 s1 z2 <| callVoid3K "p384_mul" s4 y1 s1 <|
       callVoid3K "p384_mul" s0 s0 z1 <| callVoid3K "p384_mul" s5 y2 s0 <|
       callVoid3K "p384_sub" s0 s3 s2 <| callVoid3K "p384_sub" s1 s5 s4 <|
       isZero6K s0 fun hz => isZero6K s1 fun hr =>
       .let_ (Op.mk (.and i64) (.var hz, .var hr, ())) fun (hrz, ()) =>
       isZero6K z2 fun hz2 => isZero6K z1 fun hz1 =>
       callVoid2K "p384_sqr" s3 s0 <| callVoid3K "p384_mul" s5 s0 s3 <|
       callVoid3K "p384_mul" s2 s2 s3 <| callVoid2K "p384_sqr" s3 s1 <|
       callVoid3K "p384_sub" s6 s3 s5 <| callVoid3K "p384_sub" s6 s6 s2 <|
       callVoid3K "p384_sub" s6 s6 s2 <| callVoid3K "p384_sub" s2 s2 s6 <|
       callVoid3K "p384_mul" s2 s1 s2 <| callVoid3K "p384_mul" s4 s4 s5 <|
       callVoid3K "p384_sub" s7 s2 s4 <| callVoid3K "p384_mul" s8 z1 z2 <|
       callVoid3K "p384_mul" s8 s8 s0 <|
       pointSelectK s6 hrz s6 (ws + 432#64) <| pointSelectK s6 hz2 s6 pp <|
       pointSelectK out hz1 s6 pq (.ret ())) m tr := by
  rw [jacAny_eq pp, jacAny_eq pq, wsMem_6_eq, jacAny_eq (ws + 288#64)] at hm
  have h336 : (ws + 288#64) + 48#64 = ws + 336#64 := by rw [BitVec.add_assoc]; rfl
  have h384 : (ws + 288#64) + 96#64 = ws + 384#64 := by rw [BitVec.add_assoc]; rfl
  rw [h336, h384] at hm
  refine ct_offsetK_step pp 0#64 _ <| ct_offsetK_step pp 48#64 _ <| ct_offsetK_step pp 96#64 _ <|
    ct_offsetK_step pq 0#64 _ <| ct_offsetK_step pq 48#64 _ <| ct_offsetK_step pq 96#64 _ <|
    ct_offsetK_step ws 0#64 _ <| ct_offsetK_step ws 48#64 _ <| ct_offsetK_step ws 96#64 _ <|
    ct_offsetK_step ws 144#64 _ <| ct_offsetK_step ws 192#64 _ <| ct_offsetK_step ws 240#64 _ <|
    ct_offsetK_step ws 288#64 _ <| ct_offsetK_step ws 336#64 _ <| ct_offsetK_step ws 384#64 _ ?_
  rw [BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  refine ctSqrDisj hm fun _ hm => ctSqrDisj hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctBinDisj hm fun _ hm => ctBinAliasA hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctBinAliasA hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctBinDisj hm fun _ hm => ctBinDisj hm fun _ hm => ?_
  refine eccIsZero6K_ct (split1_fwd hm) fun _ => eccIsZero6K_ct (split1_fwd hm) fun _ =>
    ct_and_step _ _ _ <| eccIsZero6K_ct (split1_fwd hm) fun _ =>
    eccIsZero6K_ct (split1_fwd hm) fun _ => ?_
  refine ctSqrDisj hm fun _ hm => ctBinDisj hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctSqrDisj hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctBinAliasA hm fun _ hm => ctBinAliasA hm fun _ hm => ctBinAliasA hm fun _ hm =>
    ctBinAliasB hm fun _ hm => ctBinAliasA hm fun _ hm => ctBinDisj hm fun _ hm =>
    ctBinDisj hm fun _ hm => ctBinAliasA hm fun _ hm => ?_
  refine Eq.ndrec (motive := fun t => wpGen ObsSem.ct p384EccCtEnv Q X _ _ t)
    (hk _ _ _ _ (by
      rw [jacAny_eq pp, jacAny_eq pq, wsMem_6_eq, jacAny_eq (ws + 288#64), h336, h384]
      exact hm)) ?_
  simp only [List.append_assoc]

public theorem p384PointAdd_ct_ok :
    ∀ args m tr Q X, pointAddCtSpec args m tr Q X →
      p384PointAdd.wpGen ObsSem.ct p384EccCtEnv args m tr Q X := by
  rintro ⟨out, pp, pq, ws, ⟨⟩⟩ m tr Q X ⟨R, hm, hk⟩
  dsimp only [Func.wpGen, p384PointAdd]
  refine ct_offsetK_step ws 432#64 _ ?_
  rw [wsMem_12_eq] at hm
  refine callCtPointDoubleDisj (split3_fwd hm) fun _ hm' => ?_
  have hm := split3_bwd_of hm hm'
  refine p384PointAdd_core_ct (split4_fwd hm) fun _ _ _ _ hm' => ?_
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

public theorem p384Scalarmult_ct_ok :
    ∀ args m tr Q X, scalarmultCtSpec args m tr Q X →
      p384Scalarmult.wpGen ObsSem.ct p384EccCtEnv args m tr Q X := by
  rintro ⟨out, pscalar, ppt, ws, ⟨⟩⟩ m tr₀ Q X h
  dsimp only [scalarmultCtSpec] at h
  rcases h with ⟨R, hm, hk⟩
  rw [wsMem_22_eq, wsMem_12_eq, wsMem_6_eq, affAny_eq ppt,
    jacAny_eq (ws + 576#64), jacAny_eq (ws + 720#64)] at hm
  dsimp only [Func.wpGen, p384Scalarmult]
  refine eccLoad6K_ct (split1_fwd hm) fun k0 k1 k2 k3 k4 k5 =>
    ct_add_step ws 576#64 _ <| ct_add_step ws 720#64 _ <|
    ct_add_step ws 864#64 _ <| ct_add_step ws 1008#64 _ ?_
  refine ctStoreConst6K hm fun _ hm => ctBinDisj hm fun _ hm => ?_
  refine ct_add_step (ws + 576#64) 48#64 _ <| ct_add_step ppt 48#64 _ ?_
  refine ctBinDisj hm fun _ hm => ?_
  refine eccIsZero12K_ct (by rw [affAny_eq ppt]; exact split2_fwd hm) fun _ => ?_
  refine ctStoreConst6K hm fun _ hm => ctStoreConst6K hm fun _ hm => ?_
  refine ct_add_step (ws + 576#64) 96#64 _ ?_
  refine callCtSelDisj (fun _ _ _ _ _ h => h) (split3_fwd hm) fun _ hm' => ?_
  have hm := split3_bwd_of hm hm'
  refine ctStoreConst6K hm fun _ hm => ?_
  refine ct_add_step (ws + 720#64) 48#64 _ ?_; refine ctStoreConst6K hm fun _ hm => ?_
  refine ct_add_step (ws + 720#64) 96#64 _ ?_; refine ctStoreConst6K hm fun _ hm => ?_
  let FrameCt : Mem 64 → Prop :=
    feAny (ws + 1008#64) ⋆ feAny pscalar ⋆ affAny out ⋆ affAny ppt ⋆ R
  let trPre := tr₀ ++ eccLoad6Leak pscalar ++ eccStore6Leak (ws + 1008#64) ++
    eccCall3Leak "p384_mul" (ws + 576#64) ppt (ws + 1008#64) ++
    eccCall3Leak "p384_mul" (ws + 576#64 + 48#64) (ppt + 48#64) (ws + 1008#64) ++
    eccLoad6Leak ppt ++ eccLoad6Leak (ppt + 48#64) ++ eccStore6Leak (ws + 1008#64) ++
    eccStore6Leak ws ++ eccCallSelLeak (ws + 576#64 + 96#64) (ws + 1008#64) ws ++
    eccStore6Leak (ws + 720#64) ++ eccStore6Leak (ws + 720#64 + 48#64) ++
    eccStore6Leak (ws + 720#64 + 96#64)
  refine wpGen_ct_loop_break
    (BrkPost := fun _ m' tr' =>
      (jacAny (ws + 720#64) ⋆ jacAny (ws + 576#64) ⋆ jacAny (ws + 864#64) ⋆
        wsMem 12 ws ⋆ FrameCt) m' ∧ tr' = trPre ++ scalarmultLoopLeak ws 384)
    (Inv := fun r (rem, ()) m' tr' =>
      r = rem.toNat ∧ 1 ≤ rem.toNat ∧ rem.toNat ≤ 384 ∧
      (jacAny (ws + 720#64) ⋆ jacAny (ws + 576#64) ⋆ jacAny (ws + 864#64) ⋆
        wsMem 12 ws ⋆ FrameCt) m' ∧
      tr' ++ scalarmultLoopLeak ws rem.toNat = trPre ++ scalarmultLoopLeak ws 384)
    ?_ ?_ ?_
  · rintro _ ⟨⟩ mEpi _ ⟨hm, rfl⟩
    dsimp only [Blocks.get]
    rw [wsMem_12_split6, jacAny_eq (ws + 720#64), jacAny_eq (ws + 864#64)] at hm
    dsimp only [FrameCt] at hm
    rw [affAny_eq out] at hm
    refine callCtFeInvDisj (split3_fwd hm) fun _ hm' => ?_
    have hm := split3_bwd_of hm hm'
    refine ct_add_step (ws + 864#64) 48#64 _ <| ct_add_step (ws + 864#64) 96#64 _ ?_
    refine ctSqrDisj hm fun _ hm => ctBinDisj hm fun _ hm =>
      ctBinAliasB hm fun _ hm => ctBinAliasB hm fun _ hm =>
      ctStoreConst6K hm fun _ hm => ctBinDisj hm fun _ hm => ?_
    refine ct_add_step out 48#64 _ ?_; refine ctBinDisj hm fun _ hm => ?_
    dsimp only [wpGen]
    rw [← affAny_eq out, ← jacAny_eq (ws + 864#64),
      ← jacAny_eq (ws + 720#64), ← wsMem_12_split6] at hm
    refine Eq.ndrec (motive := fun t => Q () _ t) (hk _ (by
      rw [wsMem_22_eq]; fperm hm)) ?_
    dsimp only [p384ScalarmultPubLeak, trPre]; simp only [List.append_assoc]
  · rintro B L _ ⟨rem, ⟨⟩⟩ mCur trCur hB hL ⟨rfl, hrem1, hrem384, hmCur, htr⟩
    dsimp only [Blocks.get]
    refine ct_sub_step rem 1#64 _ <|
      eccExtractBit6K_ct k0 k1 k2 k3 k4 k5 (rem - 1#64) fun _ => ?_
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
          pointDoubleCallLeak (ws + 720#64) (ws + 720#64) ws ++
          pointAddCallLeak (ws + 864#64) (ws + 720#64) (ws + 576#64) ws ++
          eccPointSelLeak (ws + 720#64) (ws + 720#64) (ws + 864#64) ++ [.branch true] ++
          scalarmultLoopLeak ws (rem.toNat - 1) := by
        obtain ⟨k, hkEq⟩ : ∃ k, rem.toNat = k + 2 := ⟨rem.toNat - 2, (Nat.sub_add_cancel hge2).symm⟩
        rw [hkEq]; rfl
      rw [hne]
      exact hL (rem - 1#64).toNat (rem - 1#64, ()) m3 _
        (hcnt1 ▸ Nat.sub_lt hrem1 (by decide))
        ⟨rfl, hpos, hcnt1 ▸ Nat.le_trans (Nat.sub_le _ _) hrem384, hm3,
          by rw [hcnt1, ← htr, hstep]; simp only [List.append_assoc]⟩
    · have hcnt1 := bv_sub1_eq_one hrem1
        (Classical.not_not.mp (of_decide_eq_false (by simpa using hze)))
      have hstep : scalarmultLoopLeak ws rem.toNat =
          pointDoubleCallLeak (ws + 720#64) (ws + 720#64) ws ++
          pointAddCallLeak (ws + 864#64) (ws + 720#64) (ws + 576#64) ws ++
          eccPointSelLeak (ws + 720#64) (ws + 720#64) (ws + 864#64) ++ [.branch false] := by
        rw [hcnt1]; rfl
      rw [hze]
      exact hB () m3 _ ⟨hm3, by rw [← htr, hstep]; simp only [List.append_assoc]⟩
  · intro _ L _ hL
    rw [← jacAny_eq (ws + 720#64), ← jacAny_eq (ws + 576#64), ← affAny_eq ppt,
      ← wsMem_6_eq, ← wsMem_12_eq, ← wsMem_22_eq] at hm
    refine hL 384 (384#64, ()) _ _ ⟨rfl, by decide, by decide, ?_,
      by dsimp only [trPre]; simp [List.append_assoc]⟩
    dsimp only [FrameCt]; rw [wsMem_22_eq] at hm; fperm hm

public theorem p384Scalarmult_isCT :
    Func.IsCT (Pub := P384ScalarmultPub) (Sec := P384ScalarmultSec)
      p384EccCtEnv p384Scalarmult
      (fun pub _ => (pub.out, pub.pscalar, pub.ppt, pub.ws, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.ks.length = 6 ∧
        (affAny pub.out ⋆ array64 pub.pscalar sec.ks ⋆ affAny pub.ppt ⋆
          wsMem 22 pub.ws ⋆ sec.R) sec.m)
      p384ScalarmultPubLeak := by
  rintro ⟨out, pscalar, ppt, ws⟩ ⟨ks, R, m⟩ tr₀ ⟨hks, hm⟩
  have hm1 : (feAny pscalar ⋆ (affAny out ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R)) m :=
    feAny_intro hks (by fperm hm)
  refine p384Scalarmult_ct_ok (out, pscalar, ppt, ws, ()) m tr₀ _ _ ?_
  dsimp only [scalarmultCtSpec]
  exact ⟨R, by fperm hm1, fun _ _ => rfl⟩

public theorem p384Scalarmult_ct_noninterference
    (pub : P384ScalarmultPub) (s₁ s₂ : P384ScalarmultSec)
    (h₁ : s₁.ks.length = 6 ∧
      (affAny pub.out ⋆ array64 pub.pscalar s₁.ks ⋆ affAny pub.ppt ⋆
        wsMem 22 pub.ws ⋆ s₁.R) s₁.m)
    (h₂ : s₂.ks.length = 6 ∧
      (affAny pub.out ⋆ array64 pub.pscalar s₂.ks ⋆ affAny pub.ppt ⋆
        wsMem 22 pub.ws ⋆ s₂.R) s₂.m) :
    ∃ L : LeakTrace,
      p384Scalarmult.wpGen ObsSem.ct p384EccCtEnv (pub.out, pub.pscalar, pub.ppt, pub.ws, ())
        s₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p384Scalarmult.wpGen ObsSem.ct p384EccCtEnv (pub.out, pub.pscalar, pub.ppt, pub.ws, ())
        s₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference p384Scalarmult_isCT h₁ h₂

private theorem wsMem_24_split22 (p : BitVec 64) :
    wsMem 24 p = (affAny p ⋆ wsMem 22 (p + 96#64)) := by
  rw [wsMem_add 2 22 p]
  simp only [wsMem, affAny, sep_emp, sep_assoc]

public theorem p384ScalarmultBytes_ct_ok :
    ∀ args m tr Q X, scalarmultBytesCtSpec args m tr Q X →
      p384ScalarmultBytes.wpGen ObsSem.ct p384EccCtEnv args m tr Q X := by
  rintro ⟨pscalar, slen, ppt, plen, pout, olen, ⟨⟩⟩ m tr Q X h
  dsimp only [scalarmultBytesCtSpec] at h
  rcases h with ⟨rfl, rfl, rfl, x, y, R, hm, hk⟩
  dsimp only [Func.wpGen, p384ScalarmultBytes]
  refine ct_ceql_self_jnz 48#64 _ _ <| ct_ceql_self_jnz 96#64 _ _ <| ct_ceql_self_jnz 1152#64 _ _ ?_
  have hmX : (feMem ppt x ⋆ (feMem (ppt + 48#64) y ⋆ feAny pscalar ⋆ wsMem 24 pout ⋆ R)) m := by
    rw [affMem_eq ppt] at hm; fperm hm
  refine eccLoad6K_feMem_ct hmX fun x0 x1 x2 x3 x4 x5 hvx hltx => ?_
  refine eccLtP384K_true_ct (hvx.symm ▸ hltx) <| ct_jnz_true _ _ <| ct_add_step ppt 48#64 _ ?_
  have hmY : (feMem (ppt + 48#64) y ⋆ (feMem ppt x ⋆ feAny pscalar ⋆ wsMem 24 pout ⋆ R)) m := by
    fperm hmX
  refine eccLoad6K_feMem_ct hmY fun y0 y1 y2 y3 y4 y5 hvy hlty => ?_
  refine eccLtP384K_true_ct (hvy.symm ▸ hlty) <| ct_jnz_true _ _ <| ct_add_step pout 96#64 _ ?_
  have hmSM : ((affAny pout ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 (pout + 96#64)) ⋆ R) m := by
    rw [affMem_eq ppt, wsMem_24_split22] at hm
    rw [affAny_eq ppt]
    have h1 := sep_mono (P' := feAny ppt) (fun _ h => feMem_to_feAny h)
      (split1_fwd (A := feMem ppt x) hm)
    have h2 := sep_mono (P' := feAny (ppt + 48#64)) (fun _ h => feMem_to_feAny h)
      (split1_fwd (A := feMem (ppt + 48#64) y) h1)
    fperm h2
  refine callCtScalarmult hmSM fun m' hm' => ?_
  dsimp only [wpGen, vals, Arg.val]
  have hmPost : (feAny pscalar ⋆ affAny ppt ⋆ wsMem 24 pout ⋆ R) m' := by
    rw [wsMem_24_split22]; fperm hm'
  refine Eq.ndrec (motive := fun t => Q (1#64, ()) m' t) (hk m' hmPost) ?_
  dsimp only [p384ScalarmultBytesBodyLeak]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem scalarmultBytesValid_to_ctMem {pub : P384ScalarmultBytesPub}
    {sec : P384ScalarmultBytesSec} (hv : p384ScalarmultBytesValid pub sec) :
    (feAny pub.pscalar ⋆
      affMem pub.ppt (littleEndian (sec.ptBs.take 48)) (littleEndian (sec.ptBs.drop 48)) ⋆
      wsMem 24 pub.pout ⋆ sec.R) sec.m := by
  rcases hv with ⟨hs48, hp96, ho1152, hxLt, hyLt, hm⟩
  have h1 : (feAny pub.pscalar ⋆ (Eq (sec.ptBs.At pub.ppt) ⋆
      Eq (sec.out0.At pub.pout) ⋆ sec.R)) sec.m :=
    sep_mono_left (fun _ => eq_At_to_feAny hs48) (by fperm hm)
  have h2 : (wsMem 24 pub.pout ⋆ (feAny pub.pscalar ⋆
      Eq (sec.ptBs.At pub.ppt) ⋆ sec.R)) sec.m :=
    sep_mono_left (P := Eq (sec.out0.At pub.pout))
      (fun _ => eq_At_to_wsMem 24 pub.pout sec.out0 ho1152 (by decide)) (by fperm h1)
  have hptSplit := eq_At_96_split (p := pub.ppt) hp96
  have hxVal := limbsVal_decodeLimbs64_48 (bs := sec.ptBs.take 48)
    (List.length_take_of_le (hp96.symm ▸ by decide))
  have hyVal := limbsVal_decodeLimbs64_48 (bs := sec.ptBs.drop 48)
    (by rw [List.length_drop, hp96])
  have h3 : ((array64 pub.ppt (decodeLimbs64 6 (sec.ptBs.take 48)) ⋆
      array64 (pub.ppt + 48#64) (decodeLimbs64 6 (sec.ptBs.drop 48))) ⋆
      (feAny pub.pscalar ⋆ wsMem 24 pub.pout ⋆ sec.R)) sec.m := by
    rw [hptSplit] at h2; fperm h2
  have h4 := sep_mono_left
    (P' := affMem pub.ppt (littleEndian (sec.ptBs.take 48)) (littleEndian (sec.ptBs.drop 48)))
    (fun _ => Std.ExtHashMap.sep_mono
      (P' := feMem pub.ppt (littleEndian (sec.ptBs.take 48)))
      (Q' := feMem (pub.ppt + 48#64) (littleEndian (sec.ptBs.drop 48)))
      (fun _ hx => ⟨_, decodeLimbs64_length 6 _, hxVal, hxLt, hx⟩)
      (fun _ hy => ⟨_, decodeLimbs64_length 6 _, hyVal, hyLt, hy⟩)) h3
  fperm h4

public theorem p384ScalarmultBytes_isCT :
    Func.IsCT (Pub := P384ScalarmultBytesPub) (Sec := P384ScalarmultBytesSec)
      p384EccCtEnv p384ScalarmultBytes
      (fun pub _ => (pub.pscalar, 48#64, pub.ppt, 96#64, pub.pout, 1152#64, ()))
      (fun _ sec => sec.m)
      p384ScalarmultBytesValid p384ScalarmultBytesPubLeak := by
  rintro pub sec tr₀ hv
  exact p384ScalarmultBytes_ct_ok _ sec.m tr₀ _ _
    ⟨rfl, rfl, rfl, _, _, sec.R, scalarmultBytesValid_to_ctMem hv, fun _ _ => rfl⟩

public theorem p384ScalarmultBytes_functional_and_ct
    (pub : P384ScalarmultBytesPub) (sec : P384ScalarmultBytesSec)
    (hv : p384ScalarmultBytesValid pub sec) :
    p384ScalarmultBytes.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv p384EccEnv).Prod p384EccCtEnv)
      (pub.pscalar, 48#64, pub.ppt, 96#64, pub.pout, 1152#64, ())
      sec.m ((), [])
      (fun (rc, ()) m' w =>
        rc = 1#64 ∧
        (∃ outBs : List UInt8, outBs.length = 1152 ∧
          outBs.take 96 = p384ScalarMulBytes sec.sBs sec.ptBs ∧
          (Eq (outBs.At pub.pout) ⋆ Eq (sec.sBs.At pub.pscalar) ⋆
            Eq (sec.ptBs.At pub.ppt) ⋆ sec.R) m') ∧
        w.2 = p384ScalarmultBytesPubLeak pub)
      (fun _ _ _ _ _ => False) := by
  have ⟨hs48, hp96, ho1152, hxLt, hyLt, hm⟩ := hv
  have hsLe : sec.sBs.length ≤ maxNativeArenaBytes := by
    rw [hs48]; unfold maxNativeArenaBytes; decide
  have hpLe : sec.ptBs.length ≤ maxNativeArenaBytes := by
    rw [hp96]; unfold maxNativeArenaBytes; decide
  have hoLe : sec.out0.length ≤ maxNativeArenaBytes := by
    rw [ho1152]; unfold maxNativeArenaBytes; decide
  have hwp := p384ScalarmultBytes_correct p384EccEnv (fun _ _ _ _ h => h)
    (pub.pscalar, 48#64, pub.ppt, 96#64, pub.pout, 1152#64, ()) sec.m
    (fun (rc, ()) m' =>
      rc = 1#64 ∧ ∃ outBs : List UInt8, outBs.length = 1152 ∧
        outBs.take 96 = p384ScalarMulBytes sec.sBs sec.ptBs ∧
        (Eq (outBs.At pub.pout) ⋆ Eq (sec.sBs.At pub.pscalar) ⋆
          Eq (sec.ptBs.At pub.ppt) ⋆ sec.R) m')
    (fun _ _ _ _ => False)
    ⟨sec.sBs, sec.ptBs, sec.out0, sec.R, hsLe, hpLe, hoLe, hm,
      by rw [hs48], by rw [hp96], by rw [ho1152],
      fun rc outBs m' houtLen _ hiff hval _ hm' => by
        have hrc : rc = 1#64 := hiff.mpr ⟨hs48, hp96, ho1152, hxLt, hyLt⟩
        exact ⟨hrc, outBs, houtLen.trans ho1152, hval hrc, hm'⟩⟩
  have hct := p384ScalarmultBytes_isCT pub sec [] hv
  have hcomb := Func.wp_and_ct_conj p384ScalarmultBytes_wf hwp (by simpa using hct)
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) p384ScalarmultBytes_wf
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

public theorem p384EccCtEnv_only_mod_sigs :
    ∀ f as rs xs m tr Q X, p384EccCtEnv.call f as rs xs m tr Q X →
      (f, as, rs) ∈ p384EccMod.sigs :=
  fun f as rs _ _ _ _ _ hc => ctEnvOfEntries_only_sigs p384EccCtEntries f as rs hc

private theorem moduleOkG_of_moduleOk {W : Type} {S : ObsSem W} {Γ₀ : Env} {Γ : WpEnvG W}
    {M : Module} (hM : ModuleOk Γ₀ M)
    (hwp : ∀ fn ∈ M.fns, ∀ xs m w Q X,
      Γ.call fn.name fn.as fn.rs xs m w Q X → Func.wpGen S Γ fn.body xs m w Q X) :
    ModuleOkG S Γ M where
  nodup := hM.nodup
  fnsOk pre fn post hsplit :=
    have hok := hM.fnsOk pre fn post hsplit
    ⟨hok.1, hok.2.1, hwp fn (hsplit ▸ List.mem_append_right _ (List.Mem.head _))⟩

/-- Closed 13-function `ModuleOkG ObsSem.ct p384EccCtEnv p384EccMod` certificate (`<= std3`). -/
public theorem p384EccMod_ct_ok : ModuleOkG ObsSem.ct p384EccCtEnv p384EccMod :=
  moduleOkG_of_moduleOk p384EccMod_ok (by
    simp only [p384EccMod, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨p384Mul_ct_ok p384EccCtEnv, p384Sqr_ct_ok p384EccCtEnv (fun _ _ _ _ _ h => h),
      p384Add_ct_ok p384EccCtEnv, p384Sub_ct_ok p384EccCtEnv, p384Opp_ct_ok p384EccCtEnv,
      p384Selectznz_ct_ok p384EccCtEnv, p384FeSqrN_ct_ok, p384FeInv_ct_ok, p384PointNeg_ct_ok,
      p384PointDouble_ct_ok, p384PointAdd_ct_ok, p384Scalarmult_ct_ok, p384ScalarmultBytes_ct_ok⟩)

#assert_std3 p384Scalarmult_callSpec
#assert_std3 p384EccMod_doitSafe
#assert_std3 p384Mul_ct_ok
#assert_std3 p384Sqr_ct_ok
#assert_std3 p384FeSqrN_ct_ok
#assert_std3 p384Scalarmult_isCT
#assert_std3 p384ScalarmultBytes_isCT
#assert_std3 p384ScalarmultBytes_functional_and_ct
#assert_std3 p384EccMod_ct_ok

end LeanQbe.T.Examples.FiatCrypto.P384Ecc
