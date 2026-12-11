/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Examples.Arisca.Build.GuestWm
public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasm
public import LeanQbe.T.Examples.Native.AriscaWasm
public import LeanQbe.T.Examples.Native.AriscaInterp
public import LeanQbe.T.Examples.Native.AriscaWasmInterp
import LeanQbe.T.Wasm.OrderAcyclic
import LeanQbe.T.Examples.Native.AriscaWasmCallees
import LeanQbe.T.FlatLemmas

/-!
# Closed Shipped `310`-Fn C++20 Wasm Guest Package (`LeanQbe.T.Examples.Native.AriscaWasmShipped`)

Arch-free (`0` `Kissat` imports, `0` `Amd64`/`Arm64`/`Kraken` imports, `<= std3`) concrete
instantiation of `AriscaWasmGuestPkg` for the real materialized `310`-function C++20 WebAssembly
guest `arisca_certgen_cpp.wasm` (`GuestWm.guestWm`), closing all `13` guest package obligations:
- `guestTopoOrigMod`: topologically ordered `310`-fn lowered Wasm guest (`externs = []`,
  `exits = []`), proved acyclic (`checkAcyclic = true`) via `lowerModule_order_checkAcyclic` with
  zero kernel reduction of PHOAS `lowerSeq`.
- `shippedAriscaWasmGuestPkg : AriscaWasmGuestPkg`: zero remaining guest hypotheses.
- `shippedAriscaWasmUnit : QbeUnit`: closed `425`-fn (`310` guest + `115` host, `0` externs,
  `0` exits) verified `BVP1` bitblast + ARiSCA + Wasm guest solver unit.
- `shippedAriscaWasm_callSpec`, `shippedAriscaWasmProcTier0..3`, and `@[interp_realization]`
  `shippedAriscaInterpReal` + `shippedAriscaWasm_tier0_interpBA_returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmShipped

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Arisca.Build.GuestWmWasm
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
open LeanQbe.T.Examples.Native.AriscaWasm

/-! ## 1. Callee-First Topological Index Order (`310` Functions of `guestWm`) -/

@[expose] public def guestTopoPermP0 : List Nat :=
  [ 0, 293, 295, 302, 291, 290, 294, 299, 300, 301, 298, 303, 1, 3, 2, 289, 292, 4, 6, 5, 7, 8,
    13, 23, 14, 22, 12, 10, 11, 9, 15, 17, 19, 62, 65, 66, 63, 64, 61, 28, 44, 45, 43, 38, 27, 21,
    35, 36, 46, 60, 50, 59, 58, 49, 37, 34, 33, 52, 55, 57, 54, 56, 53, 51, 48, 32, 25, 26, 47,
    42, 31, 41, 30, 40, 39, 29, 24, 20, 18, 16, 67, 68, 69, 70, 71, 75, 79, 73, 74, 72, 76, 78,
    77, 80, 81, 83, 92, 95, 102, 101, 85, 100, 104, 94, 91 ]

@[expose] public def guestTopoPermP1 : List Nat :=
  [ 93, 103, 86, 84, 82, 87, 90, 89, 88, 97, 96, 98, 99, 105, 108, 107, 106, 109, 110, 111, 113,
    114, 112, 115, 116, 118, 119, 117, 120, 121, 122, 124, 123, 125, 126, 129, 128, 127, 130, 149,
    148, 150, 134, 156, 159, 158, 155, 153, 154, 152, 151, 136, 135, 133, 132, 131, 137, 138, 139,
    140, 142, 141, 143, 160, 144, 145, 146, 147, 157, 297, 168, 167, 194, 218, 189, 219, 228, 263,
    251, 241, 245, 249, 277, 224, 234, 231, 252, 186, 247, 250, 244, 248, 246, 243, 239, 240, 236,
    242, 238, 237, 235, 233, 230, 232, 229 ]

@[expose] public def guestTopoPermP2 : List Nat :=
  [ 223, 221, 227, 259, 256, 255, 254, 226, 258, 257, 198, 203, 253, 225, 222, 217, 213, 276, 275,
    274, 272, 273, 271, 270, 266, 262, 269, 267, 268, 265, 261, 173, 190, 175, 197, 196, 188, 195,
    182, 220, 215, 214, 208, 204, 212, 211, 210, 209, 207, 205, 206, 202, 201, 193, 192, 200, 199,
    191, 187, 174, 264, 260, 176, 304, 166, 165, 178, 171, 181, 184, 185, 183, 180, 179, 172, 164,
    177, 169, 170, 163, 162, 161, 216, 280, 281, 279, 278, 283, 287, 288, 285, 284, 282, 286, 296,
    305, 307, 308, 309, 306 ]

/-- Callee-first topological permutation of `guestWm.funcs` (`0..309`, ending at entry `306` =
`"arisca_wasm_solve_aig"`), matching `GuestFlatS00..S25`. -/
@[expose] public def guestTopoPermIdxs : List Nat :=
  guestTopoPermP0 ++ guestTopoPermP1 ++ guestTopoPermP2

/-- `guestTopoPermIdxs` enumerates all `310` guest functions. -/
public theorem guestTopoPermIdxs_length : guestTopoPermIdxs.length = 310 := by t_kernel_rfl

/-- `guestTopoPermIdxs` contains no duplicate function indices. -/
public theorem guestTopoPermIdxs_nodup : guestTopoPermIdxs.Nodup :=
  listNodup_nodup (by t_kernel_rfl)

/-- Lowered `310`-function QBE `Module` for `arisca_certgen_cpp.wasm` in topological order. -/
@[expose] public def guestTopoOrigMod : Module where
  fns := (guestTopoPermIdxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm)
  externs := []
  exits := []

private theorem guestWm_orderAcyclic : wasmOrderAcyclic guestWm guestTopoPermIdxs = true :=
  AriscaWasmCallees.wasmOrderAcyclic_of_callees AriscaWasmCallees.guestWm_callees
    (by t_kernel_rfl)

/-- Kernel-checked acyclicity of `guestTopoOrigMod` (`310` fns) via
`lowerModule_order_checkAcyclic` (zero PHOAS reduction of `lowerSeq`). -/
public theorem guestTopoOrigMod_acyclic : guestTopoOrigMod.checkAcyclic = true :=
  lowerModule_order_checkAcyclic guestWm_valid guestTopoPermIdxs_nodup guestWm_orderAcyclic

/-- Every function in `guestTopoOrigMod.fns` belongs to `(lowerModule guestWm).fns`. -/
public theorem guestTopoOrigMod_sub :
    ∀ f ∈ guestTopoOrigMod.fns, f ∈ (lowerModule guestWm).fns := by
  intro f hf
  obtain ⟨wf, hwf, rfl⟩ := List.mem_map.mp hf
  obtain ⟨i, _, hget⟩ := List.mem_filterMap.mp hwf
  exact List.mem_map.mpr ⟨wf, List.mem_of_getElem? hget, rfl⟩

/-- The exported entry `"arisca_wasm_solve_aig"` (`guestWmEntryWf`) belongs to
`guestTopoOrigMod.fns`. -/
public theorem guestTopoOrigMod_entry_mem :
    lowerFn guestWm guestWmEntryWf ∈ guestTopoOrigMod.fns := by
  have h306 : 306 ∈ guestTopoPermIdxs := List.elem_iff.mp (by t_kernel_rfl)
  have hget : guestWm.funcs[306]? = some guestWmEntryWf := by t_kernel_rfl
  exact List.mem_map.mpr ⟨guestWmEntryWf, List.mem_filterMap.mpr ⟨306, h306, hget⟩, rfl⟩

private theorem guestTopoOrigMod_names :
    guestTopoOrigMod.names =
      (guestTopoPermIdxs.filterMap (fun i => guestWm.funcs[i]?)).map WFunc.name := by
  simp only [Module.names, guestTopoOrigMod, List.map_nil, List.append_nil, List.map_map]; rfl

/-- All `115` host function names in `baNativeHostMod` are disjoint from `guestTopoOrigMod.names`.
-/
public theorem guestTopoOrigMod_disj_host :
    ∀ nm ∈ baNativeHostMod.fns.map Fn.name, nm ∉ guestTopoOrigMod.names := by
  rw [guestTopoOrigMod_names]
  let gNames := (guestTopoPermIdxs.filterMap (fun i => guestWm.funcs[i]?)).map WFunc.name
  have hchk : (baNativeHostMod.fns.map Fn.name).all (fun nm => !gNames.elem nm) = true := by
    t_kernel_rfl
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp hchk nm hnm
  have he : gNames.elem nm = true := List.elem_iff.mpr hmem
  rw [he] at h1
  simp at h1

/-! ## 2. Closed Shipped `AriscaWasmGuestPkg`, `425`-Fn `QbeUnit`, `NativeProc`, & `.interp` -/

/-- Closed `AriscaWasmGuestPkg` for the real materialized `310`-fn C++20 Wasm32 guest
`arisca_certgen_cpp.wasm` (`0` residual guest hypotheses). -/
@[expose] public def shippedAriscaWasmGuestPkg : AriscaWasmGuestPkg where
  wm := guestWm
  qm := lowerModule guestWm
  topoMod := guestTopoOrigMod
  val_ok := guestWm_valid
  aux_zero := guestWm_auxBytes
  qm_eq := rfl
  sub_qm := guestTopoOrigMod_sub
  acyclic := guestTopoOrigMod_acyclic
  externs_nil := rfl
  exits_nil := rfl
  wf := guestWmEntryWf
  wf_mem := guestWmEntryWf_mem
  wf_name := guestWmEntryWf_name
  has_mem := guestWm_mem_isSome
  wf_type := guestWmEntryWf_type
  mem_topo := guestTopoOrigMod_entry_mem
  disj_host := guestTopoOrigMod_disj_host

/-- Closed verified `425`-fn `QbeUnit` (`310` C++20 Wasm guest + `115` bitblast/ARiSCA host,
`0` externs, `0` exits). -/
@[expose] public def shippedAriscaWasmUnit : QbeUnit :=
  ariscaWasmUnit shippedAriscaWasmGuestPkg

public theorem shippedAriscaWasmUnit_fns_length :
    shippedAriscaWasmUnit.mod.fns.length = 425 := by
  change (guestTopoOrigMod.fns ++ baNativeHostMod.fns).length = 425
  rw [List.length_append]
  have hg : guestTopoOrigMod.fns.length = 310 := by
    change ((guestTopoPermIdxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm)).length
      = 310
    rw [List.length_map]
    t_kernel_rfl
  have hh : baNativeHostMod.fns.length = 115 := by t_kernel_rfl
  omega

public theorem shippedAriscaWasmUnit_externs :
    shippedAriscaWasmUnit.mod.externs = [] := rfl

public theorem shippedAriscaWasmUnit_exits :
    shippedAriscaWasmUnit.mod.exits = [] := rfl

/-- Closed arch-free `QbeCallSpec` for `bv_solve_bytes_arisca_native` backed by the real `310`-fn
C++20 Wasm guest at any `(wmemCap, workCap)`. -/
public theorem shippedAriscaWasm_callSpec
    (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000) :
    QbeCallSpec shippedAriscaWasmUnit "bv_solve_bytes_arisca_native"
      (ariscaWasmAbi wmemCap workCap) (ariscaWasmDom wmemCap workCap) ariscaWasmPost :=
  ariscaWasm_callSpec shippedAriscaWasmGuestPkg wmemCap workCap

/-- Closed arch-free `NativeProc` for `shippedAriscaWasmUnit` at any `(wmemCap, workCap)`. -/
@[expose] public def shippedAriscaWasmProc
    (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000) : NativeProc :=
  ariscaWasmProc shippedAriscaWasmGuestPkg wmemCap workCap

@[expose] public def shippedAriscaWasmProcTier0 : NativeProc :=
  ariscaWasmProcTier0 shippedAriscaWasmGuestPkg

@[expose] public def shippedAriscaWasmProcTier1 : NativeProc :=
  ariscaWasmProcTier1 shippedAriscaWasmGuestPkg

@[expose] public def shippedAriscaWasmProcTier2 : NativeProc :=
  ariscaWasmProcTier2 shippedAriscaWasmGuestPkg

@[expose] public def shippedAriscaWasmProcTier3 : NativeProc :=
  ariscaWasmProcTier3 shippedAriscaWasmGuestPkg

private theorem list_flatten_append {α : Type 1} :
    ∀ xs ys : List (List α), (xs ++ ys).flatten = xs.flatten ++ ys.flatten
  | [], ys => rfl
  | x :: xs, ys => by
      change x ++ (xs ++ ys).flatten = (x ++ xs.flatten) ++ ys.flatten
      rw [list_flatten_append xs ys, List.append_assoc]

/-- Sharded partition equality linking `AriscaWasmInterp.allChunks` to `shippedAriscaWasmUnit`. -/
public theorem shippedAriscaInterp_hpart :
    (AriscaWasmInterp.allChunks.map Prod.fst).flatten =
      (ariscaWasmUnit shippedAriscaWasmGuestPkg).mod.fns := by
  dsimp only [AriscaWasmInterp.allChunks]
  rw [List.map_append, list_flatten_append]
  have hperm : AriscaWasmInterp.guestSliceIdxs.flatten = guestTopoPermIdxs := by
    t_kernel_rfl
  have hg : (AriscaWasmInterp.guestChunks.map Prod.fst).flatten = guestTopoOrigMod.fns := by
    rw [AriscaWasmInterp.guestChunks_flatten, hperm]
    rfl
  have hh := AriscaWasmInterp.hostChunks_flatten
  change (AriscaWasmInterp.guestChunks.map Prod.fst).flatten ++
      (AriscaWasmInterp.hostChunks.map Prod.fst).flatten =
    guestTopoOrigMod.fns ++ baNativeHostMod.fns
  rw [hg, hh]

public theorem shippedAriscaInterp_hflat :
    AriscaWasmInterp.shippedAriscaFlatNat =
      combineFnSliceChunks (ariscaWasmUnit shippedAriscaWasmGuestPkg).mod.fns.length
        (AriscaWasmInterp.allChunks.map Prod.snd) := by
  have hlen : (ariscaWasmUnit shippedAriscaWasmGuestPkg).mod.fns.length = 425 :=
    shippedAriscaWasmUnit_fns_length
  rw [hlen]
  exact AriscaWasmInterp.shippedAriscaFlatNat_eq

/-- Certified `@[interp_realization]` for the closed `425`-fn `shippedAriscaWasmUnit`,
backed by sharded `AriscaWasmInterp.ofFnChunks` (`46` guest + `4` host shards). -/
@[expose, interp_realization] public noncomputable def shippedAriscaInterpReal :
    InterpRealization shippedAriscaWasmUnit :=
  ariscaInterpRealOfChunks shippedAriscaWasmGuestPkg
    AriscaWasmInterp.shippedAriscaFlatNat
    AriscaWasmInterp.allChunks
    shippedAriscaInterp_hpart
    AriscaWasmInterp.allChunks_slices
    shippedAriscaInterp_hflat

/-- Closed Tier-0 `interpFlatCallKernel` -> `BVProgInit.BVLogicalExpr.Unsat` bridge for
`shippedAriscaWasmUnit` (`0` guest hypotheses). -/
public theorem shippedAriscaWasm_tier0_interp_returns (fm : FlatModule)
    (href : fm.Refines shippedAriscaWasmUnit.mod) (bs : List UInt8) (fuel : Nat)
    (hdom : ariscaWasmDom tier0WmemCap tier0WorkCap #[bs] = true)
    (hrun : interpFlatCallKernel fm "bv_solve_bytes_arisca_native"
      (ariscaWasmAbi tier0WmemCap tier0WorkCap) #[bs] fuel =
      .ok { rc := 20#64, outs := #[] }) :
    shippedAriscaWasmProcTier0.Returns #[bs] { rc := 20#64, outs := #[] } ∧
      ∀ prog : BVProgInit.BVLogicalExpr, BVProgInit.parse bs = some prog → prog.Unsat :=
  ariscaWasm_tier0_interp_returns shippedAriscaWasmGuestPkg fm href bs fuel hdom hrun

/-- Closed Tier-0 `interpFlatCallBA` -> `Std.Tactic.BVDecide.BVLogicalExpr.Unsat` bridge for
`shippedAriscaWasmUnit` (`0` guest hypotheses). -/
public theorem shippedAriscaWasm_tier0_interpBA_returns (fm : FlatModule)
    (href : fm.Refines shippedAriscaWasmUnit.mod) (bs : List UInt8) (fuel : Nat)
    (hdom : ariscaWasmDom tier0WmemCap tier0WorkCap #[bs] = true)
    (hrun : (interpFlatCallBA fm "bv_solve_bytes_arisca_native"
      (ariscaWasmAbi tier0WmemCap tier0WorkCap) (inputsToByteArrays #[bs]) fuel).toCallResult =
      .ok { rc := 20#64, outs := #[] }) :
    shippedAriscaWasmProcTier0.Returns #[bs] { rc := 20#64, outs := #[] } ∧
      ∀ prog : Std.Tactic.BVDecide.BVLogicalExpr, BVProg.parse bs = some prog → prog.Unsat :=
  ariscaWasm_tier0_interpBA_returns shippedAriscaWasmGuestPkg fm href bs fuel hdom hrun

/-! ## 3. Kernel-Checked `.wasm` Binary Decode Provenance (`225,273` B) -/

/-- Canonical `225,273`-byte WebAssembly 1.0/2.0 binary (`.wasm`) for the shipped `310`-fn C++20
ARiSCA guest (`GuestWm.guestWm`). -/
@[expose] public def shippedAriscaWasmBytes : ByteArray :=
  guestWmWasmBytes

/-- Normalization configuration for kernel-verified `decodeNormalizeAndLowerWasm` provenance of
`shippedAriscaWasmBytes`. -/
@[expose] public def shippedAriscaWasmNormCfg : WNormConfig :=
  coreNormCfg

/-- Exact byte size of `shippedAriscaWasmBytes` (`225,273` bytes). -/
public theorem shippedAriscaWasmBytes_size : shippedAriscaWasmBytes.size = 225273 :=
  guestWmWasmBytes_size

/-- Kernel-checked core `.wasm` binary provenance witness tying `shippedAriscaWasmBytes` directly
to `shippedAriscaWasmGuestPkg.wm`. -/
public theorem shippedAriscaWasm_coreBinaryProv :
    WasmCoreBinaryProv shippedAriscaWasmBytes shippedAriscaWasmGuestPkg.wm :=
  guestWmCoreBinaryProv

/-- Kernel-checked normalizing `.wasm` binary provenance witness tying `shippedAriscaWasmBytes`
directly to `shippedAriscaWasmGuestPkg.wm`. -/
public theorem shippedAriscaWasm_binaryProv :
    WasmBinaryGuestProv shippedAriscaWasmNormCfg shippedAriscaWasmBytes
      shippedAriscaWasmGuestPkg.wm :=
  guestWmBinaryProv

/-- Kernel-checked core `.wasm` decode equality (`decodeWasmBytes`). -/
public theorem shippedAriscaWasm_decodeWasmBytes :
    decodeWasmBytes shippedAriscaWasmBytes = .ok shippedAriscaWasmGuestPkg.wm :=
  guestWm_decodeWasmBytes

/-- Kernel-checked core `.wasm` decode+validate+lower equality (`decodeAndLowerWasm`). -/
public theorem shippedAriscaWasm_decodeAndLowerWasm :
    decodeAndLowerWasm shippedAriscaWasmBytes =
      .ok (shippedAriscaWasmGuestPkg.wm, shippedAriscaWasmGuestPkg.qm) :=
  guestWm_decodeAndLowerWasm

/-- Kernel-checked normalizing `.wasm` decode equality (`decodeNormalizeWasm`). -/
public theorem shippedAriscaWasm_decodeNormalizeWasm :
    decodeNormalizeWasm shippedAriscaWasmNormCfg shippedAriscaWasmBytes =
      .ok shippedAriscaWasmGuestPkg.wm :=
  guestWm_decodeNormalizeWasm

/-- Kernel-checked normalizing `.wasm` decode+validate+lower equality
(`decodeNormalizeAndLowerWasm`), eliminating `build_wasm.py` from the TCB for guest AST extraction.
-/
public theorem shippedAriscaWasm_decodeNormalizeAndLowerWasm :
    decodeNormalizeAndLowerWasm shippedAriscaWasmNormCfg shippedAriscaWasmBytes =
      .ok (shippedAriscaWasmGuestPkg.wm, shippedAriscaWasmGuestPkg.qm) :=
  guestWm_decodeNormalizeAndLowerWasm

/-- Universal `Env.semScc` SFI host-memory safety (`auxBytes = 0`) for `shippedAriscaWasmBytes`
instantiated via `decodeNormalizeAndLowerWasm_semScc`. -/
public theorem shippedAriscaWasm_decodeNormalizeAndLowerWasm_semScc (Γext : Env) :
    ∀ i, Env.le
      (Env.restrict (WasmSandboxEnv shippedAriscaWasmGuestPkg.wm i)
        (shippedAriscaWasmGuestPkg.qm.fns.map Fn.sig))
      (Env.semScc shippedAriscaWasmGuestPkg.qm Γext) :=
  guestWm_decodeNormalizeAndLowerWasm_semScc Γext

/-- Universal state-general `Env.semScc` SFI safety for `shippedAriscaWasmBytes` instantiated via
`decodeNormalizeAndLowerWasm_state_semScc`. -/
public theorem shippedAriscaWasm_decodeNormalizeAndLowerWasm_state_semScc (Γext : Env) :
    ∀ i, Env.le
      (Env.restrict (WasmSandboxStateEnv shippedAriscaWasmGuestPkg.wm i)
        (shippedAriscaWasmGuestPkg.qm.fns.map Fn.sig))
      (Env.semScc shippedAriscaWasmGuestPkg.qm Γext) :=
  shippedAriscaWasm_binaryProv.state_semScc Γext

end LeanQbe.T.Examples.Native.AriscaWasmShipped
