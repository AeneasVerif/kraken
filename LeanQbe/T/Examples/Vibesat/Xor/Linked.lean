/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.Proofs3
public import LeanQbe.T.Examples.Vibesat.Xor.GuestBytes
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.Wasm.GuestLinkKit
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# `Vibesat.Xor.Linked`: Closed Wasm+C0 `ModuleOk` & `FastInterp` Soundness for `VXG2`

Links any acyclic lowered freestanding C++20 `wasm32` `VXG2` subsumption-tolerant $\mathbb{F}_2$ /
watched-Gauss guest (both `validVxg2WasmBytes` and `hostileVxg2WasmBytes`) beneath `vxg2HostMod`
via `Wasm.GuestLinkKit`, and packages end-to-end `FastInterp` (`Spec6At`, `Verified6`,
`runFastInterp`) UNSAT certification (`rc = 20 → ¬SatExists inCls`) and bidirectional
equisatisfiability (`rc = 1 → SatExists outCls ↔ SatExists inCls`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Wasm.GuestLinkKit LeanQbe.T.LinkScc

/-! ## 1. Topological Wasm Guest Module & Closed `VXG2` Link -/

@[expose] public def vxg2TopoSortFnsAux (fuel : Nat) (allowed : List SigEntry)
    (acc rest : List Fn) : List Fn :=
  wasmTopoSortFnsAux fuel allowed acc rest

@[expose] public def vxg2TopoSortFns (fns : List Fn) : List Fn :=
  wasmTopoSortFns fns

public theorem vxg2TopoSortFns_mem {fns : List Fn} {f : Fn} (hf : f ∈ vxg2TopoSortFns fns) :
    f ∈ fns :=
  wasmTopoSortFns_mem hf

/-- Closed topological Wasm guest module (`externs := []`, `exits := []`). -/
@[expose] public def vxg2TopoGuestMod (guestFns : List Fn) : Module :=
  wasmTopoGuestMod guestFns

/-- Closed linked `VXG2` module (`guest ++ vxg2HostMod`, `externs := []`, `exits := []`). -/
@[expose] public def vxg2LinkedModOf (guestFns : List Fn) : Module :=
  (vxg2TopoGuestMod guestFns).link vxg2HostMod

/-- Closed `VXG2` module linked against `validVxg2LoweredRes`. -/
@[expose] public def validVxg2LinkedMod? : Except String (WModule × Module × Module) := do
  let (wm, qm) ← validVxg2LoweredRes
  pure (wm, qm, vxg2LinkedModOf qm.fns)

/-- Closed `VXG2` module linked against `hostileVxg2LoweredRes`. -/
@[expose] public def hostileVxg2LinkedMod? : Except String (WModule × Module × Module) := do
  let (wm, qm) ← hostileVxg2LoweredRes
  pure (wm, qm, vxg2LinkedModOf qm.fns)

/-! ## 2. Acyclic Wasm Guest `ModuleOk`, Linkability & Concrete Instantiations -/

public theorem vxg2_wasm_guest_moduleOk {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0) (topoMod : Module)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) :
    let bot : Env := fun _ _ _ _ _ _ _ => False
    let Γg := Env.sccStep topoMod (Env.semScc topoMod bot) bot
    ModuleOk Γg topoMod ∧
      ∀ i, ((WasmSandboxEnv wm i).restrict (topoMod.fns.map Fn.sig)).le
        (Env.ofModule topoMod Γg) :=
  wasm_guest_moduleOk_of_acyclic hv haux topoMod hsub hacyc hext hexits

public theorem vxg2_wasmSandboxEnv_satisfies_extern (wm : WModule) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_vxg2")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64}
    {Q : Post [i32, i64, i32]} {X : XPost}
    (hspec : vxg2WasmExternSpec xs m Q X) :
    WasmSandboxEnv wm xs.2.1.toNat "vibesat_wasm_vxg2"
      [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X :=
  wasmI32x3GuestSpec_to_sandbox hwf hnm hmem hty hspec

@[expose] public def checkVxg2GuestLinkable (wm : WModule) (guestFns : List Fn) : Bool :=
  checkWasmI32x3GuestLinkable vxg2HostMod "vibesat_wasm_vxg2" wm guestFns

@[expose] public def vxg2LinkedEnv (guestFns : List Fn) : Env :=
  wasmLinkedGuestHostEnv vxg2HostMod vxg2HostEnv guestFns

public theorem vxg2LinkedMod_ok_of_lowered {bs : ByteArray} {wm : WModule} {qm : Module}
    (hlow : decodeNormalizeAndLowerWasm vxg2WNormCfg bs = .ok (wm, qm))
    (hchk : checkVxg2GuestLinkable wm qm.fns = true) :
    ModuleOk (vxg2LinkedEnv qm.fns) (vxg2LinkedModOf qm.fns) :=
  wasmLinkedGuestHost_moduleOk vxg2HostMod_ok rfl rfl (fun _ _ _ _ h => h)
    (decodeNormalizeAndLowerWasm_ok hlow).1 (decodeNormalizeAndLowerWasm_ok hlow).2
    (decodeNormalizeAndLowerWasm_auxBytes_of_false rfl hlow) hchk

public theorem validVxg2LinkedMod_ok {wm : WModule} {qm : Module}
    (hlow : validVxg2LoweredRes = .ok (wm, qm))
    (hchk : checkVxg2GuestLinkable wm qm.fns = true) :
    ModuleOk (vxg2LinkedEnv qm.fns) (vxg2LinkedModOf qm.fns) :=
  vxg2LinkedMod_ok_of_lowered hlow hchk

public theorem hostileVxg2LinkedMod_ok {wm : WModule} {qm : Module}
    (hlow : hostileVxg2LoweredRes = .ok (wm, qm))
    (hchk : checkVxg2GuestLinkable wm qm.fns = true) :
    ModuleOk (vxg2LinkedEnv qm.fns) (vxg2LinkedModOf qm.fns) :=
  vxg2LinkedMod_ok_of_lowered hlow hchk

/-! ## 3. `FastInterp` Base-0 `Spec6At`, `Verified6`, and End-to-End Soundness -/

public theorem loadBytes_of_bytes_sep_x {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    m.loadBytes base bs.length = some bs :=
  GuestLinkKit.loadBytes_of_bytes_sep hlen hm

/-- Relational base-0 postcondition for `vxg2_gauss_bytes` at `FastInterp.po`. -/
public def Vxg2Base0Post (bs1 bs2 : List UInt8) (n : Nat) (r : BitVec 64) (m' : Mem 64) : Prop :=
  (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) ∧
  (r = 20#64 → 1048576 ≤ n ∧
    ∃ (inWs : List (BitVec 32)) (inNv : Nat) (inCls : List (List Nat)),
      bytesOf (t := i32) inWs = bs1 ∧
      Cnf1Decoded inWs inNv inCls ∧
      ¬SatExists inCls) ∧
  (r = 1#64 → 1048576 ≤ n ∧
    ∃ (inWs outWs : List (BitVec 32)) (inNv : Nat) (inCls outCls : List (List Nat)),
      bytesOf (t := i32) inWs = bs1 ∧
      outWs.length = 16384 ∧
      Cnf1Decoded inWs inNv inCls ∧
      Cnf1Decoded outWs inNv outCls ∧
      (SatExists outCls ↔ SatExists inCls) ∧
      m'.loadBytes (FastInterp.po bs1.length bs2.length) 65536 = some (bytesOf (t := i32) outWs))

public theorem vxg2_gauss_mem_fns (guestFns : List Fn) :
    vxg2_gauss_bytes ∈ (vxg2LinkedModOf guestFns).fns := by
  simp [vxg2LinkedModOf, Module.link, vxg2HostMod, vxg2_fns]

public theorem vxg2GaussSpec6At {bs : ByteArray} {wm : WModule} {qm : Module}
    (hlow : decodeNormalizeAndLowerWasm vxg2WNormCfg bs = .ok (wm, qm))
    (hchk : checkVxg2GuestLinkable wm qm.fns = true) :
    FastInterp.Spec6At (vxg2LinkedEnv qm.fns) (vxg2LinkedModOf qm.fns) vxg2_gauss_bytes
      (fun _ _ _ => True) Vxg2Base0Post := by
  have hModOk := (vxg2LinkedMod_ok_of_lowered hlow hchk).ofModule
  have hfnMem := vxg2_gauss_mem_fns qm.fns
  have hfnSig : vxg2_gauss_bytes.sig ∈ (vxg2LinkedModOf qm.fns).sigs :=
    List.mem_append_left _ (List.mem_map_of_mem hfnMem)
  have hfnHost : vxg2_gauss_bytes.sig ∈ vxg2HostMod.fns.map Fn.sig :=
    List.mem_map_of_mem (by simp [vxg2HostMod, vxg2_fns])
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  let po' := FastInterp.po bs1.length bs2.length
  have hlen1N : (FastInterp.p2 bs1.length).toNat = bs1.length := by
    rw [FastInterp.p2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen2N : (BitVec.ofNat 64 bs2.length).toNat = bs2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnN : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpoN : po'.toNat = bs1.length + bs2.length := by
    dsimp only [po']; rw [FastInterp.po, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlay : (bytes FastInterp.p1 bs1 ⋆ bytes (FastInterp.p2 bs1.length) bs2 ⋆
      region po' (BitVec.ofNat 64 n).toNat ⋆ emp)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
    rw [hnN, sep_emp]; simpa [FastInterp.p1] using FastInterp.layout_sep bs1 bs2 n (by omega)
  have hspec : vxg2GaussBytesSpec (FastInterp.canonArgs bs1.length bs2.length n)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
      (fun r m' => Vxg2Base0Post bs1 bs2 n r.1 m') (fun _ _ _ _ => False) := by
    refine ⟨bs1, bs2, emp, hlay, hlen1N, hlen2N, by change 0 + _ < _; omega,
      by rw [hlen1N]; omega, by rw [hnN, hpoN]; omega,
      fun r m' hr0120 _ hr20 hr1 => ⟨hr0120, fun h20 => ?_, fun h1 => ?_⟩⟩
    · obtain ⟨hnGe, inWs, inNv, inCls, hinB, hinD, hunsat, _⟩ := hr20 h20
      exact ⟨hnN ▸ hnGe, inWs, inNv, inCls, hinB, hinD, hunsat⟩
    · obtain ⟨hnGe, inWs, outWs, inNv, inCls, outCls,
        hinB, houtL, hinD, houtD, heq, hmOut⟩ := hr1 h1
      rw [hnN] at hnGe hmOut
      have houtBL : (bytesOf (t := i32) outWs).length = 65536 := by
        rw [bytesOf_length (t := i32), houtL]; rfl
      rw [array32_eq_bytes_x po' outWs (by rw [houtL]; decide), sep_emp] at hmOut
      have hld := loadBytes_of_bytes_sep_x (by rw [houtBL]; decide)
        (sep_cast hmOut (by dsimp only [po']; ac_rfl) :
          (bytes po' (bytesOf (t := i32) outWs) ⋆
            (bytes FastInterp.p1 bs1 ⋆ bytes (FastInterp.p2 bs1.length) bs2 ⋆
              region (po' + 65536#64) (n - 65536))) m')
      exact ⟨hnGe, inWs, outWs, inNv, inCls, outCls,
        hinB, houtL, hinD, houtD, heq, houtBL ▸ hld⟩
  exact hModOk.wp_mem hfnMem ⟨hfnSig, Env.linkUnion_inr hfnHost hspec⟩

/-- Build a `FastInterp.Verified6` bundle for any linkable lowered `VXG2` Wasm guest. -/
@[expose] public def vxg2Verified6Of {bs : ByteArray} {wm : WModule} {qm : Module}
    (hlow : decodeNormalizeAndLowerWasm vxg2WNormCfg bs = .ok (wm, qm))
    (hchk : checkVxg2GuestLinkable wm qm.fns = true)
    {P : FastInterp.Prog} (hc : FastInterp.compile (vxg2LinkedModOf qm.fns) = .ok P) :
    FastInterp.Verified6 :=
  FastInterp.Verified6.ofSpec
    (vxg2LinkedMod_ok_of_lowered hlow hchk) rfl
    (vxg2_gauss_mem_fns qm.fns)
    (vxg2GaussSpec6At hlow hchk) hc

/-- Runtime-compiled `Verified6` bundle for `validVxg2WasmBytes`. -/
@[expose] public def validVxg2Verified6? :
    Except String { V : FastInterp.Verified6 // V.Pre = fun _ _ _ => True } :=
  match hlow : validVxg2LoweredRes with
  | .error e => .error e
  | .ok (wm, qm) =>
    if hchk : checkVxg2GuestLinkable wm qm.fns = true then
      match hc : FastInterp.compile (vxg2LinkedModOf qm.fns) with
      | .error e => .error (reprStr e)
      | .ok _ => .ok ⟨vxg2Verified6Of hlow hchk hc, rfl⟩
    else
      .error "validVxg2Verified6?: guest linkability check failed"

/-- Runtime-compiled `Verified6` bundle for `hostileVxg2WasmBytes`. -/
@[expose] public def hostileVxg2Verified6? :
    Except String { V : FastInterp.Verified6 // V.Pre = fun _ _ _ => True } :=
  match hlow : hostileVxg2LoweredRes with
  | .error e => .error e
  | .ok (wm, qm) =>
    if hchk : checkVxg2GuestLinkable wm qm.fns = true then
      match hc : FastInterp.compile (vxg2LinkedModOf qm.fns) with
      | .error e => .error (reprStr e)
      | .ok _ => .ok ⟨vxg2Verified6Of hlow hchk hc, rfl⟩
    else
      .error "hostileVxg2Verified6?: guest linkability check failed"

/-- **End-to-End `VXG2` `FastInterp` UNSAT & Equisatisfiability Theorem (`<= std3`)**. -/
public theorem vxg2_runFastInterp_sound
    {bs : ByteArray} {wm : WModule} {qm : Module}
    (hlow : decodeNormalizeAndLowerWasm vxg2WNormCfg bs = .ok (wm, qm))
    (hchk : checkVxg2GuestLinkable wm qm.fns = true)
    {P : FastInterp.Prog} (hc : FastInterp.compile (vxg2LinkedModOf qm.fns) = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let V := vxg2Verified6Of hlow hchk hc
    let res := FastInterp.runFastInterp V bs1 bs2 n trivial hFit
    (res.1 = 0 ∨ res.1 = 1 ∨ res.1 = 20) ∧
    (res.1 = 20 → 1048576 ≤ n ∧
      ∃ (inWs : List (BitVec 32)) (inNv : Nat) (inCls : List (List Nat)),
        bytesOf (t := i32) inWs = bs1.data.toList ∧
        Cnf1Decoded inWs inNv inCls ∧
        ¬SatExists inCls) ∧
    (res.1 = 1 → 1048576 ≤ n ∧
      ∃ (inWs outWs : List (BitVec 32)) (inNv : Nat) (inCls outCls : List (List Nat)),
        bytesOf (t := i32) inWs = bs1.data.toList ∧
        outWs.length = 16384 ∧
        Native.baSlice res.2 0 65536 = bytesOf (t := i32) outWs ∧
        Cnf1Decoded inWs inNv inCls ∧
        Cnf1Decoded outWs inNv outCls ∧
        (SatExists outCls ↔ SatExists inCls)) := by
  let V := vxg2Verified6Of hlow hchk hc
  obtain ⟨mem', m', houtEq, hsz, href, hr0120, hr20, hr1⟩ :=
    FastInterp.runFastInterp_post V bs1 bs2 n trivial hFit
  have hrc : (FastInterp.runFastInterp V bs1 bs2 n trivial hFit).1 = 0 ∨
      (FastInterp.runFastInterp V bs1 bs2 n trivial hFit).1 = 1 ∨
      (FastInterp.runFastInterp V bs1 bs2 n trivial hFit).1 = 20 := by
    rcases hr0120 with h0 | h1 | h20
    · exact .inl (UInt64.eq_of_toBitVec_eq h0)
    · exact .inr (.inl (UInt64.eq_of_toBitVec_eq h1))
    · exact .inr (.inr (UInt64.eq_of_toBitVec_eq h20))
  refine ⟨hrc, fun hrc20 => hr20 (by rw [hrc20]; rfl), fun hrc1 => ?_⟩
  obtain ⟨hnGe, inWs, outWs, inNv, inCls, outCls,
    hinB, houtL, hinD, houtD, heq, hld⟩ := hr1 (by rw [hrc1]; rfl)
  rw [Array.length_toList, Array.length_toList] at hld
  change m'.loadBytes (FastInterp.po bs1.size bs2.size) 65536 = _ at hld
  have hpoNat : (FastInterp.po bs1.size bs2.size).toNat = bs1.size + bs2.size := by
    have := USize.size_le
    rw [FastInterp.po, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ⟨_, hsliceMem⟩ := FastInterp.memRefines_loadBytes href (by omega) (by decide) hld
  rw [hpoNat] at hsliceMem
  have hsliceOut : Native.baSlice (FastInterp.extractOut bs1.size bs2.size n mem') 0 65536 =
      Native.baSlice mem' (bs1.size + bs2.size) 65536 := by
    apply List.ext_getElem (by rw [Native.baSlice_length, Native.baSlice_length])
    intro j hj1 _
    rw [Native.baSlice_length] at hj1
    rw [Native.baSlice_getElem _ 0 65536 j hj1,
      Native.baSlice_getElem _ _ 65536 j hj1, Nat.zero_add]
    unfold FastInterp.extractOut
    simp only [beq_false_of_ne (by omega : n ≠ 0), Bool.false_eq_true, ↓reduceIte]
    rw [Native.ba_get!_eq _ j (by rw [ByteArray.size_extract]; omega),
      Native.ba_get!_eq mem' _ (by omega), ByteArray.getElem_extract]
  exact ⟨hnGe, inWs, outWs, inNv, inCls, outCls, hinB, houtL,
    by rw [houtEq, hsliceOut, hsliceMem], hinD, houtD, heq⟩

end LeanQbe.T.Examples.Vibesat.Xor
