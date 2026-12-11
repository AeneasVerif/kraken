/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha256.Proofs
public import LeanQbe.T.Flat
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Examples.Crypto.Sha256.Program
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free `QbeUnit`, `NativeProc`, & Parametric `Realization byteSem` Bundle (`Cert`)

Packages verified constant-time SHA-256 (`sha256_compress`, `<= std3`, `0` arch imports so
`LeanQbe.T.Examples.Hub` preserves strict x86-64 / AArch64 isolation) for dual-arch `byteSem`
realizations:
- `sha256Unit : QbeUnit` and `@[interp_realization] sha256InterpReal`.
- `sha256CompressAbi`, `sha256CompressDom`, `sha256CompressPost`, `sha256Compress_callSpec`, and
  `sha256CompressProc : NativeProc`.
- Parametric `Realization sem sha256Unit` lift theorems (`sha256Real_spec`,
  `sha256Real_consistent`, `sha256Real_exists_returns`, `sha256Real_nist_empty`,
  `sha256Real_nist_abc`, `sha256Real_nist_448`) instantiated at both `Amd64.Native.byteSem` and
  `Arm64.Native.byteSem` in `Sha256Test` / `Sha256Arm64Test`.
- `#assert_std3` audits across `Spec`, `Proofs`, and `Cert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha256

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil

/-! ## 1. Materialized `TFlatFn` Module, Verified `QbeUnit`, & `InterpRealization` -/

public section

meta section
open Lean Elab Command in
run_cmd do
  let ns ← getCurrNamespace
  let modNm := ns ++ `sha256FlatMod
  let fnsNm := ns ++ `sha256FlatFns
  let srcFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst ``sha256Mod)
  let tfs : List TFlatFn :=
    sha256Mod.fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  liftCoreM do
    let (flatConsts, fnConsts) ← InlineMeta.emitMatFnDefs modNm tfs true
    addCertDef fnsNm listFlatTy (InlineMeta.mkListLit .zero flatTy flatConsts) true
    let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk)
      (InlineMeta.mkListLit .one fnTy fnConsts)
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))
    addCertDef modNm modTy modVal true
    let flatModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm)
    let mapFlatE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst fnsNm)
    addKernelEqThm (ns ++ `sha256FlatMod_fns_flat_eq) listFnTy flatModFnsE mapFlatE .one
    addKernelEqThm (ns ++ `sha256FlatMod_fns_eq) listFnTy flatModFnsE srcFnsE .one
end

/-- Exact module equality between materialized `sha256FlatMod` and PHOAS `sha256Mod`. -/
theorem sha256FlatMod_eq : sha256FlatMod = sha256Mod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))
    sha256FlatMod_fns_eq

theorem sha256FlatMod_moduleOk : ModuleOk sha256Env sha256FlatMod :=
  sha256FlatMod_eq ▸ sha256_moduleOk

end

/-- Verified QBE unit for `sha256_compress` (backed by computable materialized `sha256FlatMod` so
`linked_seg_cert!` activates per-pass staged `TFlat` kernel compilation). -/
@[expose] public def sha256Unit : QbeUnit :=
  ⟨sha256FlatMod, sha256Env, sha256FlatMod_moduleOk⟩

/-- Verified pure-Lean binary codec / interpreter realization of `sha256Unit`. -/
@[expose, interp_realization] public def sha256InterpReal : InterpRealization sha256Unit :=
  InterpRealization.ofUnit sha256Unit rfl

/-! ## 2. Byte-Buffer ABI, Domain, Postcondition, & `NativeProc` -/

/-- C ABI for `sha256_compress(out, state, block, work) -> 0`:
- `in[0]` (`state`): 32-byte little-endian `uint32_t[8]` input chaining state
- `in[1]` (`block`): 64-byte big-endian FIPS 180-4 message block
- `scratch[0]` (`out`): 32-byte output buffer read back as `outs[0]`
- `scratch[1]` (`work`): 64-byte rolling 16-word schedule ring buffer. -/
@[expose] public def sha256CompressAbi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .ptr 1, .scratchPtr 1] #[32, 64] #[(0, 32)]

/-- Domain admitting `(state, block)` pairs of exact byte lengths `(32, 64)`. -/
@[expose] public def sha256CompressDom : NativeDom :=
  sha256CompressAbi.guardDom fun ins =>
    decide (ins.size = 2 ∧ ins[0]!.length = 32 ∧ ins[1]!.length = 64 ∧
      (ins.toList.map List.length).sum + sha256CompressAbi.scratch.toList.sum ≤
        maxNativeArenaBytes)

/-- Functional postcondition on `NativeObs`: `rc = 0#64` and `outs` contains the exact 32-byte
little-endian `compressBytes` output state. -/
@[expose] public def sha256CompressPost : NativePost := fun ins obs =>
  obs.rc = 0#64 ∧
  obs.outs = #[(compressBytes (State.ofLEBytes ins[0]!) ins[1]!).toLEBytes]

public theorem State.toLEBytes_ofLEBytes {bs : List UInt8} (h : bs.length = 32) :
    (State.ofLEBytes bs).toLEBytes = bs := by
  have hwlen : (leBytesToWords bs).length = 8 := leBytesToWords_length (k := 8) h
  rcases hws : leBytesToWords bs with
    _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    rw [hws] at hwlen <;> simp at hwlen
  have hflat := flatMap_wordToLEBytes_leBytesToWords (k := 8) h
  rw [hws] at hflat
  dsimp only [State.ofLEBytes, State.toLEBytes, State.ofWords, State.toWords]
  rw [hws]
  exact hflat

public theorem sha256CompressDom_mk {stBytes blkBytes : List UInt8}
    (hst : stBytes.length = 32) (hblk : blkBytes.length = 64) :
    sha256CompressDom #[stBytes, blkBytes] = true := by
  simp only [sha256CompressDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · simpa using hst
  · simpa using hblk
  · simp [sha256CompressAbi, NativeAbi.ofArgs, maxNativeArenaBytes, hst, hblk]

public theorem sha256Compress_callSpec :
    QbeCallSpec sha256Unit "sha256_compress" sha256CompressAbi sha256CompressDom
      sha256CompressPost := by
  refine ⟨sha256Compress, by
    change sha256CompressFn ∈ sha256FlatMod.fns
    rw [sha256FlatMod_fns_eq]
    exact List.mem_cons_of_mem _ List.mem_cons_self, rfl, fun ins hdom => ?_, ?_⟩
  · simp only [sha256CompressDom, nativeArenaDom, NativeAbi.guardDom,
      Bool.and_eq_true, decide_eq_true_eq] at hdom ⊢
    exact ⟨hdom.1, hdom.2.2.2.2⟩
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    have hextra := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    rcases hextra with ⟨hsz2, hlen0, hlen1, _⟩
    rcases hin with ⟨hinLen, hinEq⟩
    rcases hscr with ⟨hscrLen, hscrEq⟩
    have hinLen2 : inBufs.length = 2 := hinLen.trans hsz2
    have hscrLen2 : scrBufs.length = 2 := by
      simpa [sha256CompressAbi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨pState, bState⟩, _ | ⟨⟨pBlock, bBlock⟩, _ | _⟩⟩ <;>
      simp at hinLen2
    rcases scrBufs with _ | ⟨⟨pOut, bOut⟩, _ | ⟨⟨pWork, bWork⟩, _ | _⟩⟩ <;>
      simp at hscrLen2
    have hb0 : bState = ins[0]'(by omega) := hinEq 0 (by omega)
    have hb1 : bBlock = ins[1]'(by omega) := hinEq 1 (by omega)
    have hbang0 : ins[0]! = ins[0]'(by omega) := getElem!_pos ins 0 (by omega)
    have hbang1 : ins[1]! = ins[1]'(by omega) := getElem!_pos ins 1 (by omega)
    have hStateLen : bState.length = 32 := by rw [hb0, ← hbang0]; exact hlen0
    have hBlockLen : bBlock.length = 64 := by rw [hb1, ← hbang1]; exact hlen1
    have hOutLen : bOut.length = 32 := by
      have h0 := hscrEq 0 (by simp [sha256CompressAbi, NativeAbi.ofArgs])
      simp [sha256CompressAbi, NativeAbi.ofArgs] at h0
      rw [h0]; rfl
    have hWorkLen : bWork.length = 64 := by
      have h1 := hscrEq 1 (by simp [sha256CompressAbi, NativeAbi.ofArgs])
      simp [sha256CompressAbi, NativeAbi.ofArgs] at h1
      rw [h1]; rfl
    let init := State.ofLEBytes bState
    have hInitBytes : init.toLEBytes = bState := State.toLEBytes_ofLEBytes hStateLen
    have hm4 : (Eq (bOut.At pOut) ⋆ Eq (init.toLEBytes.At pState) ⋆
        Eq (bBlock.At pBlock) ⋆ Eq (bWork.At pWork) ⋆ emp) m := by
      rw [hInitBytes]
      dsimp only [arenaMem] at hm
      exact sep_ac hm
    dsimp only [sha256Unit, sha256CompressAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
      List.toList_toArray, List.getD]
    refine sha256Compress_correct sha256Env (fun _ _ _ _ h => h)
      (pOut, pState, pBlock, pWork, ()) m _ _
      ⟨init, bOut, bBlock, bWork, emp, hOutLen, hBlockLen, hWorkLen, hm4,
        fun work' m' _ hm' => ?_⟩
    have hmOut : (Eq ((compressBytes init bBlock).toLEBytes.At pOut) ⋆
        (Eq (init.toLEBytes.At pState) ⋆ Eq (bBlock.At pBlock) ⋆
          Eq (work'.At pWork) ⋆ emp)) m' := sep_ac hm'
    have hload : m'.loadBytes pOut 32 = some (compressBytes init bBlock).toLEBytes := by
      have hlen32 : (compressBytes init bBlock).toLEBytes.length = 32 :=
        State.toLEBytes_length _
      have hl := loadBytes_sep_At (by rw [hlen32]; decide) hmOut
      rwa [hlen32] at hl
    refine ⟨#[(compressBytes init bBlock).toLEBytes], ArenaReadsOuts.singleton hload, rfl, ?_⟩
    dsimp only [init]
    rw [hb0, hb1, hbang0, hbang1]

/-- Arch-free verified `NativeProc` for `sha256_compress`. -/
@[expose] public def sha256CompressProc : NativeProc where
  unit := sha256Unit
  fn := "sha256_compress"
  abi := sha256CompressAbi
  dom := sha256CompressDom
  post := sha256CompressPost
  spec := sha256Compress_callSpec

/-! ## 3. Parametric Dual-Arch `Realization sem sha256Unit` Lift & FIPS 180-4 Theorems -/

public theorem sha256Dom_nist_empty :
    sha256CompressDom #[H0.toLEBytes, vecEmptyBlock0] = true :=
  sha256CompressDom_mk (State.toLEBytes_length H0) rfl

public theorem sha256Dom_nist_abc :
    sha256CompressDom #[H0.toLEBytes, vecAbcBlock0] = true :=
  sha256CompressDom_mk (State.toLEBytes_length H0) rfl

public theorem sha256Dom_nist_448_0 :
    sha256CompressDom #[H0.toLEBytes, vec448Block0] = true :=
  sha256CompressDom_mk (State.toLEBytes_length H0) rfl

public theorem sha256Dom_nist_448_1 :
    sha256CompressDom #[(compressBytes H0 vec448Block0).toLEBytes, vec448Block1] = true :=
  sha256CompressDom_mk (State.toLEBytes_length _) rfl

/-- Lift `sha256Compress_callSpec` through any target `Realization sem sha256Unit`
(instantiated at both x86-64 `Amd64.Native.byteSem` and AArch64 `Arm64.Native.byteSem`). -/
public theorem sha256Real_spec {sem : NativeSem} (R : Realization sem sha256Unit)
    (hfn : "sha256_compress" ∈ R.exports) :
    R.image.Spec sem sha256CompressDom "sha256_compress" sha256CompressAbi
      sha256CompressPost :=
  R.lift hfn sha256Compress_callSpec

/-- Non-vacuity / consistency of `sha256_compress` under any `Realization sem sha256Unit`. -/
public theorem sha256Real_consistent {sem : NativeSem} (R : Realization sem sha256Unit)
    (hfn : "sha256_compress" ∈ R.exports) :
    ¬ QbeCallSpec sha256Unit "sha256_compress" sha256CompressAbi sha256CompressDom
        (fun _ _ => False) :=
  R.consistent (P := sha256CompressProc) (ins := #[H0.toLEBytes, vecEmptyBlock0])
    hfn sha256Dom_nist_empty

/-- Totality & functional exactness of `sha256_compress` under any `Realization sem sha256Unit`. -/
public theorem sha256Real_exists_returns {sem : NativeSem} (R : Realization sem sha256Unit)
    (hfn : "sha256_compress" ∈ R.exports) (init : State) (blk : List UInt8)
    (hblk : blk.length = 64) :
    ∃ obs,
      R.image.Returns sem "sha256_compress" sha256CompressAbi #[init.toLEBytes, blk] obs ∧
      sha256CompressProc.Returns #[init.toLEBytes, blk] obs ∧
      obs.rc = 0#64 ∧
      obs.outs = #[(compressBytes init blk).toLEBytes] := by
  have hdom : sha256CompressDom #[init.toLEBytes, blk] = true :=
    sha256CompressDom_mk (State.toLEBytes_length init) hblk
  obtain ⟨obs, hret, hproc, hpost⟩ :=
    R.exists_returns (P := sha256CompressProc) (ins := #[init.toLEBytes, blk]) hfn hdom
  rcases hpost with ⟨hrc, houts⟩
  have h0 : (#[init.toLEBytes, blk] : NativeInputs)[0]! = init.toLEBytes := rfl
  have h1 : (#[init.toLEBytes, blk] : NativeInputs)[1]! = blk := rfl
  rw [h0, h1, State.ofLEBytes_toLEBytes] at houts
  exact ⟨obs, hret, hproc, hrc, houts⟩

/-- End-to-end NIST FIPS 180-4 empty-message (`""`) digest theorem on `R.image.Returns sem`. -/
public theorem sha256Real_nist_empty {sem : NativeSem} (R : Realization sem sha256Unit)
    (hfn : "sha256_compress" ∈ R.exports) :
    ∃ obs,
      R.image.Returns sem "sha256_compress" sha256CompressAbi
        #[H0.toLEBytes, vecEmptyBlock0] obs ∧
      obs.rc = 0#64 ∧
      (State.ofLEBytes obs.outs[0]!).toBEBytes = vecEmptyExpected := by
  obtain ⟨obs, hret, _, hrc, houts⟩ := sha256Real_exists_returns R hfn H0 vecEmptyBlock0 rfl
  refine ⟨obs, hret, hrc, ?_⟩
  rw [houts]
  change (State.ofLEBytes (compressBytes H0 vecEmptyBlock0).toLEBytes).toBEBytes = _
  rw [State.ofLEBytes_toLEBytes]
  exact nist_vector_empty_compress

/-- End-to-end NIST FIPS 180-4 `"abc"` digest theorem on `R.image.Returns sem`. -/
public theorem sha256Real_nist_abc {sem : NativeSem} (R : Realization sem sha256Unit)
    (hfn : "sha256_compress" ∈ R.exports) :
    ∃ obs,
      R.image.Returns sem "sha256_compress" sha256CompressAbi
        #[H0.toLEBytes, vecAbcBlock0] obs ∧
      obs.rc = 0#64 ∧
      (State.ofLEBytes obs.outs[0]!).toBEBytes = vecAbcExpected := by
  obtain ⟨obs, hret, _, hrc, houts⟩ := sha256Real_exists_returns R hfn H0 vecAbcBlock0 rfl
  refine ⟨obs, hret, hrc, ?_⟩
  rw [houts]
  change (State.ofLEBytes (compressBytes H0 vecAbcBlock0).toLEBytes).toBEBytes = _
  rw [State.ofLEBytes_toLEBytes]
  exact nist_vector_abc_compress

/-- End-to-end 2-block NIST FIPS 180-4 448-bit digest theorem chaining two `R.image.Returns sem`
invocations (`block 0` → chaining state → `block 1`). -/
public theorem sha256Real_nist_448 {sem : NativeSem} (R : Realization sem sha256Unit)
    (hfn : "sha256_compress" ∈ R.exports) :
    ∃ obs0 obs1,
      R.image.Returns sem "sha256_compress" sha256CompressAbi
        #[H0.toLEBytes, vec448Block0] obs0 ∧
      R.image.Returns sem "sha256_compress" sha256CompressAbi
        #[obs0.outs[0]!, vec448Block1] obs1 ∧
      obs0.rc = 0#64 ∧ obs1.rc = 0#64 ∧
      (State.ofLEBytes obs1.outs[0]!).toBEBytes = vec448Expected := by
  obtain ⟨obs0, hret0, _, hrc0, houts0⟩ := sha256Real_exists_returns R hfn H0 vec448Block0 rfl
  obtain ⟨obs1, hret1, _, hrc1, houts1⟩ :=
    sha256Real_exists_returns R hfn (compressBytes H0 vec448Block0) vec448Block1 rfl
  have hout0Eq : obs0.outs[0]! = (compressBytes H0 vec448Block0).toLEBytes := by
    rw [houts0]; rfl
  refine ⟨obs0, obs1, hret0, ?_, hrc0, hrc1, ?_⟩
  · rw [hout0Eq]; exact hret1
  · rw [houts1]
    change (State.ofLEBytes
      (compressBytes (compressBytes H0 vec448Block0) vec448Block1).toLEBytes).toBEBytes = _
    rw [State.ofLEBytes_toLEBytes]
    exact nist_vector_448_compress

/-! ## 4. Strict `<= std3` Axiom Assertions (`#assert_std3`) -/

#assert_std3 Ch_eq_opt
#assert_std3 Maj_eq_opt
#assert_std3 compress_eq_roundsRange
#assert_std3 nist_vector_empty
#assert_std3 nist_vector_abc
#assert_std3 nist_vector_448
#assert_std3 nist_vector_empty_compress
#assert_std3 nist_vector_abc_compress
#assert_std3 nist_vector_448_compress
#assert_std3 bswapBits_eq_bswap32
#assert_std3 sha256Compress_word_correct
#assert_std3 sha256Compress_correct
#assert_std3 sha256Compress_wf
#assert_std3 sha256_moduleOk
#assert_std3 sha256Compress_nist_empty
#assert_std3 sha256Compress_nist_abc
#assert_std3 sha256Compress_nist_448_step1
#assert_std3 sha256Compress_doitSafe
#assert_std3 sha256LoadK8_correct
#assert_std3 sha256LoadK8_wf
#assert_std3 sha256LoadK8_doitSafe
#assert_std3 sha256LoadK8_ct_sound
#assert_std3 sha256Compress_isCT
#assert_std3 sha256Compress_ct_noninterference
#assert_std3 sha256Compress_wp_and_ct
#assert_std3 sha256Unit
#assert_std3 sha256InterpReal
#assert_std3 sha256Compress_callSpec
#assert_std3 sha256CompressProc
#assert_std3 sha256Real_spec
#assert_std3 sha256Real_consistent
#assert_std3 sha256Real_exists_returns
#assert_std3 sha256Real_nist_empty
#assert_std3 sha256Real_nist_abc
#assert_std3 sha256Real_nist_448

end LeanQbe.T.Examples.Crypto.Sha256
