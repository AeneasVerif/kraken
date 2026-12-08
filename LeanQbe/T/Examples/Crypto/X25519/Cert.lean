module

public import LeanQbe.T.Examples.Crypto.X25519.Proofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas

/-!
# RFC 7748 X25519 Portable `QbeUnit`, `NativeProc`, `FastInterp` `Verified6`, & Realization Lifts

Arch-free (`0` `Amd64`/`Arm64` imports, `<= std3`, `0` `sorry`) packaging of the verified
11-function constant-time X25519 module `x25519Mod`:
1. **`x25519Unit` & `x25519InterpReal`**: verified `QbeUnit` and `InterpRealization`.
2. **`x25519Proc` (`x25519_callSpec`)**: arch-free `NativeProc` for `x25519_bytes` reading two
   32-byte input buffers `(scalar32, u32)` and producing one canonical 32-byte output buffer
   `#[x25519Spec scalar32 u32]`.
3. **Arch-parametric `Realization sem x25519Unit` bridges**: `x25519_spec_of_realization`,
   `x25519_consistent_of_realization`, `x25519_exists_returns_of_realization`, and
   `x25519_returns_eq_spec` (instantiated identically for both x86-64 `byteSem` and AArch64
   `byteSem`).
4. **Verified `FastInterp` (`x25519_spec6At`, `x25519Verified6`, `x25519_fastinterp_eq_spec`)**:
   fuel-free base-0 `Verified6` bundle with verified bytecode slot allocation
   (`Verified6.slotAlloc`), superinstruction fusion (`Verified6.fuse`), and `Pack64` execution
   (`runFastInterpPacked`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.X25519

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native LeanQbe.T.FastInterp

/-! ## 1. Verified `QbeUnit` & `InterpRealization` -/

/-- Verified 11-function QBE unit for RFC 7748 X25519 (`x25519_scalarmult` + `x25519_bytes`). -/
@[expose] public def x25519Unit : QbeUnit :=
  ⟨x25519Mod, x25519Env, x25519Mod_ok⟩

/-- Certified interpreter realization of `x25519Unit`. -/
@[expose, interp_realization] public def x25519InterpReal : InterpRealization x25519Unit :=
  InterpRealization.ofUnit x25519Unit rfl

public theorem x25519Mod_externs : x25519Mod.externs = [] := rfl

public theorem x25519ScalarmultFn_mem : x25519ScalarmultFn ∈ x25519Mod.fns := by
  simp [x25519Mod]

public theorem x25519BytesFn_mem : x25519BytesFn ∈ x25519Mod.fns := by
  simp [x25519Mod]

/-! ## 2. Arch-Free `NativeProc` & `QbeCallSpec` (`x25519Proc`) -/

/-- 6-argument C ABI `(pscalar, slen, pu, ulen, pout, olen) -> rc` with one 32-byte zeroed output
scratch buffer and one 32-byte output readback `#[(0, 32)]`. -/
@[expose] public def x25519Abi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[32] #[(0, 32)]

/-- Decidable length-only arena domain (`slen + ulen + 32 ≤ 2^40`). -/
@[expose] public def x25519Dom : NativeDom :=
  nativeArenaDom x25519Abi maxNativeArenaBytes

/-- Exact RFC 7748 functional postcondition for `x25519_bytes`. -/
@[expose] public def x25519Post : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ((h : 1 < ins.size) → (obs.rc = 1#64 ↔ ins[0].length = 32 ∧ ins[1].length = 32)) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 32 ∧ ins[1].length = 32 ∧
    obs.outs = #[x25519Spec ins[0] ins[1]]) ∧
  (obs.rc = 0#64 → obs.outs = #[List.replicate 32 0])

private theorem len01_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem x25519_arena_unpack {ins : NativeInputs}
    (hdom : x25519Dom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[32])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 p1 b1 inRest p2 b2,
      inBufs = (p0, b0) :: (p1, b1) :: inRest ∧
      scrBufs = [(p2, b2)] ∧
      b0.length ≤ maxNativeArenaBytes ∧ b1.length ≤ maxNativeArenaBytes ∧
      (∃ h : 1 < ins.size, b0 = ins[0] ∧ b1 = ins[1]) ∧
      b2 = List.replicate 32 0 ∧
      (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m := by
  have hdom' : x25519Abi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        x25519Abi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + 32 ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [x25519Abi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, x25519Abi, NativeAbi.ofArgs] at hwfAbi; omega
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
      have hb2 : b2 = List.replicate 32 0 := by simpa using hscrEq 0 (by simp)
      have htl : 2 ≤ ins.toList.length := by simpa using hinsLen
      have hpair : (ins.toList[0]'(by omega)).length + (ins.toList[1]'(by omega)).length ≤
          (ins.toList.map List.length).sum :=
        len01_le_sum (xs := ins.toList) htl
      have hlen0 : b0.length ≤ maxNativeArenaBytes := by
        rw [hb0]; change (ins.toList[0]'(by omega)).length ≤ _; omega
      have hlen1 : b1.length ≤ maxNativeArenaBytes := by
        rw [hb1]; change (ins.toList[1]'(by omega)).length ≤ _; omega
      have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm
        rw [sep_emp] at hm
        exact sep_ac hm
      exact ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1,
        ⟨by omega, hb0, hb1⟩, hb2, hm'⟩
    · simp at hscrLen1

private theorem arenaReadsOuts_32 {m' : Mem 64} {p2 : BitVec 64} {b2 outBs : List UInt8}
    {R : Mem 64 → Prop} (hlen : outBs.length = 32)
    (hm' : (Eq (outBs.At p2) ⋆ R) m') :
    ArenaReadsOuts m' [(p2, b2)] #[(0, 32)] #[outBs] := by
  have hr : ArenaReadsOuts m' [(p2, b2)] #[(0, outBs.length)] #[outBs] :=
    ArenaReadsOuts.singleton (by
      simpa [List.getD] using loadBytes_sep_At (by rw [hlen]; decide) hm')
  rwa [hlen] at hr

/-- Arch-free `QbeCallSpec` contract for `x25519_bytes`. -/
public theorem x25519_callSpec :
    QbeCallSpec x25519Unit "x25519_bytes" x25519Abi x25519Dom x25519Post := by
  refine ⟨x25519BytesFn.body,
    by simp [x25519Unit, x25519Mod, x25519BytesFn, nativeSig, x25519Abi, NativeAbi.ofArgs],
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨hinsLen, hb0, hb1⟩, hb2, hm'⟩ :=
    x25519_arena_unpack hdom hin hscr hm
  have hb2Len : b2.length = 32 := by rw [hb2, List.length_replicate]
  have hlen2 : b2.length ≤ maxNativeArenaBytes := by
    rw [hb2Len]; unfold maxNativeArenaBytes; decide
  refine x25519Bytes_correct x25519Env (fun _ _ _ _ h => h) _ m _ _
    ⟨b0, b1, b2, arenaMem inRest, hlen0, hlen1, hlen2, hm', rfl, rfl, rfl,
      fun rc outBs m' houtLen h01 hiff hval hzero hmOut => ?_⟩
  have hout32 : outBs.length = 32 := houtLen.trans hb2Len
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 32)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hmOut' :
        (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' :=
      sep_ac hmOut
    exact arenaReadsOuts_32 hout32 hmOut'
  refine ⟨#[outBs], by simpa [x25519Abi, NativeAbi.ofArgs] using hro,
    rfl, hout32, h01,
    fun _ => by
      rw [← hb0, ← hb1]
      exact ⟨fun hrc => ⟨(hiff.mp hrc).1, (hiff.mp hrc).2.1⟩,
        fun ⟨h0, h1⟩ => hiff.mpr ⟨h0, h1, hb2Len⟩⟩,
    fun hrc _ => by
      have ⟨hl0, hl1, _⟩ := hiff.mp hrc
      rw [← hb0, ← hb1, hval hrc]
      exact ⟨hl0, hl1, rfl⟩,
    fun hrc0 => by rw [hzero hrc0, hb2]⟩

/-- Arch-free verified `NativeProc` for RFC 7748 `x25519_bytes`. -/
@[expose] public def x25519Proc : NativeProc where
  unit := x25519Unit
  fn := "x25519_bytes"
  abi := x25519Abi
  dom := x25519Dom
  post := x25519Post
  spec := x25519_callSpec

/-- Sufficient length bound for `x25519Dom #[s, u] = true`. -/
public theorem x25519Dom_of_len_le {s u : List UInt8}
    (h : s.length + u.length + 32 ≤ maxNativeArenaBytes) :
    x25519Dom #[s, u] = true := by
  simp only [x25519Dom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, x25519Abi, NativeAbi.ofArgs], ?_⟩
  simp only [x25519Abi, NativeAbi.ofArgs, List.toList_toArray,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- Any two 32-byte inputs `(scalar, u)` satisfy `x25519Dom #[s, u] = true`. -/
public theorem x25519Dom_of_len32 {s u : List UInt8}
    (hs : s.length = 32) (hu : u.length = 32) :
    x25519Dom #[s, u] = true :=
  x25519Dom_of_len_le (by rw [hs, hu]; unfold maxNativeArenaBytes; decide)

/-! ## 3. Arch-Parametric `Realization sem x25519Unit` Soundness & Totality Lifts -/

/-- Lift any realization `R : Realization sem x25519Unit` exporting `"x25519_bytes"` to a closed
machine-level `CodeImage.Spec` contract. -/
public theorem x25519_spec_of_realization {sem : NativeSem}
    (R : Realization sem x25519Unit) (hmem : "x25519_bytes" ∈ R.exports) :
    R.image.Spec sem x25519Dom "x25519_bytes" x25519Abi x25519Post :=
  R.lift hmem x25519_callSpec

/-- Non-vacuity / consistency of `x25519_bytes` for any realization `R`. -/
public theorem x25519_consistent_of_realization {sem : NativeSem}
    (R : Realization sem x25519Unit) (hmem : "x25519_bytes" ∈ R.exports)
    {s u : List UInt8} (hs : s.length = 32) (hu : u.length = 32) :
    ¬ QbeCallSpec x25519Unit "x25519_bytes" x25519Abi x25519Dom (fun _ _ => False) :=
  R.consistent (P := x25519Proc) (ins := #[s, u]) hmem (x25519Dom_of_len32 hs hu)

/-- Exact RFC 7748 determinism: every machine-semantics return `obs` of `"x25519_bytes"` on 32-byte
inputs `(s, u)` produces `obs.rc = 1#64` and `obs.outs = #[x25519Spec s u]`. -/
public theorem x25519_returns_eq_spec {sem : NativeSem}
    (R : Realization sem x25519Unit) (hmem : "x25519_bytes" ∈ R.exports)
    {s u : List UInt8} {obs : NativeObs}
    (hs : s.length = 32) (hu : u.length = 32)
    (hr : R.image.Returns sem "x25519_bytes" x25519Abi #[s, u] obs) :
    obs.rc = 1#64 ∧ obs.outs = #[x25519Spec s u] := by
  have hret : x25519Proc.Returns #[s, u] obs :=
    R.returns (P := x25519Proc) hmem (x25519Dom_of_len32 hs hu) hr
  have hpost : x25519Post #[s, u] obs := NativeProc.post_of_returns hret
  obtain ⟨_, _, _, hiff, hval, _⟩ := hpost
  have hsz : 1 < (#[s, u] : NativeInputs).size := by simp
  have hrc : obs.rc = 1#64 := (hiff hsz).mpr ⟨hs, hu⟩
  exact ⟨hrc, (hval hrc hsz).2.2⟩

/-- Machine-level totality: on every pair of 32-byte inputs `(s, u)`, `R.image` has a terminating
`sem` execution returning `obs.rc = 1#64` and `obs.outs = #[x25519Spec s u]`. -/
public theorem x25519_exists_returns_of_realization {sem : NativeSem}
    (R : Realization sem x25519Unit) (hmem : "x25519_bytes" ∈ R.exports)
    (s u : List UInt8) (hs : s.length = 32) (hu : u.length = 32) :
    ∃ obs, R.image.Returns sem "x25519_bytes" x25519Abi #[s, u] obs ∧
      x25519Proc.Returns #[s, u] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[x25519Spec s u] := by
  obtain ⟨obs, hret, hpRet, _⟩ :=
    R.exists_returns (P := x25519Proc) (ins := #[s, u]) hmem (x25519Dom_of_len32 hs hu)
  obtain ⟨hrc, houts⟩ := x25519_returns_eq_spec R hmem hs hu hret
  exact ⟨obs, hret, hpRet, hrc, houts⟩

/-! ## 4. Verified `FastInterp` (`Verified6` + `SlotAlloc` + `Fuse` + `Pack64`) -/

/-- Base-0 `FastInterp` precondition (`sBs`, `uBs`, and `n` each `≤ maxNativeArenaBytes`). -/
@[expose] public def X25519FiPre (sBs uBs : List UInt8) (n : Nat) : Prop :=
  sBs.length ≤ maxNativeArenaBytes ∧
  uBs.length ≤ maxNativeArenaBytes ∧
  n ≤ maxNativeArenaBytes

/-- Base-0 `FastInterp` postcondition pinning `(rc, outBs)` to `(1, x25519Spec sBs uBs)` on valid
32-byte buffers and `(0, replicate n 0)` otherwise. -/
@[expose] public def X25519FiPost (sBs uBs : List UInt8) (n : Nat)
    (rc : BitVec 64) (m' : Mem 64) : Prop :=
  ∃ outBs : List UInt8,
    outBs.length = n ∧
    (rc = 0#64 ∨ rc = 1#64) ∧
    (rc = 1#64 ↔ sBs.length = 32 ∧ uBs.length = 32 ∧ n = 32) ∧
    (rc = 1#64 → outBs = x25519Spec sBs uBs) ∧
    (rc = 0#64 → outBs = List.replicate n 0) ∧
    (Eq (outBs.At (FastInterp.po sBs.length uBs.length)) ⋆
      Eq (sBs.At FastInterp.p1) ⋆
      Eq (uBs.At (FastInterp.p2 sBs.length)) ⋆ emp) m'

private theorem fiInit_mem_sep (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    (Eq (bs1.At FastInterp.p1) ⋆
      Eq (bs2.At (FastInterp.p2 bs1.length)) ⋆
      Eq ((List.replicate n 0).At (FastInterp.po bs1.length bs2.length)) ⋆ emp)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
  have h12 := Mem.At_append_sep bs1 bs2 0#64 (by omega)
  have h123 := Mem.At_append_sep (bs1 ++ bs2) (List.replicate n 0) 0#64 (by simp; omega)
  have hz : (0#64 : BitVec 64) + BitVec.ofNat 64 bs1.length = FastInterp.p2 bs1.length := by
    rw [BitVec.zero_add]; rfl
  have hz2 : (0#64 : BitVec 64) + BitVec.ofNat 64 (bs1 ++ bs2).length =
      FastInterp.po bs1.length bs2.length := by
    rw [BitVec.zero_add, List.length_append]; rfl
  rw [hz] at h12
  rw [hz2, h12] at h123
  rw [sep_emp]
  exact (congrFun h123 ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)).mp rfl

/-- Canonical base-0 `Spec6At` contract for `x25519BytesFn` in `x25519Mod`. -/
public theorem x25519_spec6At :
    FastInterp.Spec6At x25519Env x25519Mod x25519BytesFn X25519FiPre X25519FiPost := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n ⟨h1, h2, h3⟩ hfit => ?_⟩
  have hm0 := fiInit_mem_sep bs1 bs2 n hfit
  have hrep : (List.replicate n (0 : UInt8)).length = n := List.length_replicate
  exact x25519Mod_ok.ofModule.wp_mem x25519BytesFn_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem x25519BytesFn_mem),
      bs1, bs2, List.replicate n 0, emp,
      h1, h2, hrep.symm ▸ h3, hm0,
      rfl, rfl, by rw [hrep],
      fun rc outBs m' houtLen h01 hiff hval hzero hm' =>
        ⟨outBs, houtLen.trans hrep, h01,
          by rw [hrep] at hiff; exact hiff,
          hval, hzero, hm'⟩⟩

/-- Raw runtime-compiled `Verified6` bundle for `x25519Mod`. -/
@[expose] public def x25519Verified6Raw {P : Prog}
    (hc : FastInterp.compile x25519Mod = .ok P) : Verified6 :=
  Verified6.ofSpec x25519Mod_ok x25519Mod_externs x25519BytesFn_mem x25519_spec6At hc

/-- Slot-allocated and superinstruction-fused `Verified6` bundle for `x25519Mod` (`<= std3`). -/
@[expose] public def x25519Verified6 {P : Prog}
    (hc : FastInterp.compile x25519Mod = .ok P) : Verified6 :=
  (x25519Verified6Raw hc).slotAlloc.fuse

/-- End-to-end `FastInterp` (`SlotAlloc` + `Fuse` + `Pack64`) bit-exact equivalence with pure
RFC 7748 `x25519Spec` on all 32-byte inputs (`<= std3`). -/
public theorem x25519_fastinterp_eq_spec {P : Prog}
    (hc : FastInterp.compile x25519Mod = .ok P)
    (pp : PackedProg := (x25519Verified6 hc).pack64)
    (sBA uBA : ByteArray)
    (hs : sBA.size = 32) (hu : uBA.size = 32)
    (hFit : sBA.size + uBA.size + 32 < USize.size) :
    let hPre : (x25519Verified6 hc).Pre sBA.data.toList uBA.data.toList 32 := by
      change X25519FiPre sBA.data.toList uBA.data.toList 32
      rw [X25519FiPre, Array.length_toList, Array.length_toList]
      change sBA.size ≤ maxNativeArenaBytes ∧
        uBA.size ≤ maxNativeArenaBytes ∧ 32 ≤ maxNativeArenaBytes
      rw [hs, hu]
      unfold maxNativeArenaBytes; decide
    runFastInterp (x25519Verified6 hc) sBA uBA 32 hPre hFit =
      (1, ⟨(x25519Spec sBA.data.toList uBA.data.toList).toArray⟩) ∧
    runFastInterpPacked (x25519Verified6 hc) pp sBA uBA 32 hPre hFit =
      (1, ⟨(x25519Spec sBA.data.toList uBA.data.toList).toArray⟩) := by
  intro hPre
  have hl1 : sBA.data.toList.length = sBA.size := Array.length_toList
  have hl2 : uBA.data.toList.length = uBA.size := Array.length_toList
  have h1 : runFastInterp (x25519Verified6 hc) sBA uBA 32 hPre hFit =
      (1, ⟨(x25519Spec sBA.data.toList uBA.data.toList).toArray⟩) := by
    have he := runFastInterp_eq_expected (x25519Verified6 hc) sBA uBA 32 hPre hFit
      (expected := fun a b _ => (1#64, x25519Spec a b))
      (fun r m' hm' => by
        obtain ⟨outBs, houtLen, _, hiff, hval, _, hmOut⟩ := hm'
        have hrc : r = 1#64 := hiff.mpr ⟨hl1.trans hs, hl2.trans hu, rfl⟩
        have houtEq : outBs = x25519Spec sBA.data.toList uBA.data.toList := hval hrc
        have hmOut' : (Eq (outBs.At (FastInterp.po sBA.size uBA.size)) ⋆
            (Eq (sBA.data.toList.At FastInterp.p1) ⋆
              Eq (uBA.data.toList.At (FastInterp.p2 sBA.data.toList.length)) ⋆ emp)) m' := by
          rw [← hl1, ← hl2]; exact sep_ac hmOut
        have hload := loadBytes_sep_At (by rw [houtLen]; decide) hmOut'
        rw [houtLen] at hload
        exact ⟨outBs, hload, Prod.ext hrc houtEq⟩)
    simpa using he
  have h2 : runFastInterpPacked (x25519Verified6 hc) pp sBA uBA 32 hPre hFit =
      (1, ⟨(x25519Spec sBA.data.toList uBA.data.toList).toArray⟩) := by
    rw [runFastInterpPacked_eq]
    exact h1
  exact ⟨h1, h2⟩

/-- End-to-end `FastInterp` (`SlotAlloc` + `Fuse` + `Pack64`) invalid-length rejection: whenever
`¬(sBA.size = 32 ∧ uBA.size = 32 ∧ n = 32)`, `runFastInterpRc` and `runFastInterpPackedRc` return
`0` (`<= std3`). -/
public theorem x25519_fastinterp_reject_invalid_len {P : Prog}
    (hc : FastInterp.compile x25519Mod = .ok P)
    (pp : PackedProg := (x25519Verified6 hc).pack64)
    (sBA uBA : ByteArray) (n : Nat)
    (hPre : (x25519Verified6 hc).Pre sBA.data.toList uBA.data.toList n)
    (hBad : ¬(sBA.size = 32 ∧ uBA.size = 32 ∧ n = 32))
    (hFit : sBA.size + uBA.size + n < USize.size) :
    runFastInterpRc (x25519Verified6 hc) sBA uBA n hPre hFit = 0 ∧
    runFastInterpPackedRc (x25519Verified6 hc) pp sBA uBA n hPre hFit = 0 := by
  obtain ⟨_, _, _, _, _, _, h01, hiff, _⟩ :=
    runFastInterpRc_post (x25519Verified6 hc) sBA uBA n hPre hFit
  have h1 : runFastInterpRc (x25519Verified6 hc) sBA uBA n hPre hFit = 0 := by
    rcases h01 with h0 | h1'
    · exact UInt64.eq_of_toBitVec_eq h0
    · exfalso
      have ⟨hs, hu, hn⟩ := hiff.mp h1'
      rw [Array.length_toList] at hs hu
      exact hBad ⟨hs, hu, hn⟩
  exact ⟨h1, (runFastInterpPackedRc_eq (x25519Verified6 hc) pp sBA uBA n hPre hFit).trans h1⟩

end LeanQbe.T.Examples.Crypto.X25519
