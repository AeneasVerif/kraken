/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.Claims.Core.WasmSfi
public import LeanQbe.T.Wasm.OrderAcyclic
public import LeanQbe.T.Examples.WasmShowcase.GuestBytes
public import LeanQbe.T.Examples.WasmShowcase.HostWrapper
public import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.WasmShowcase.WasmHostKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Universal Host-Memory & Aux-State Isolation Proofs (`WasmShowcase.Proofs`)

Proves (`<= std3`, `0` sorry, `0` warnings):
1. Universal bytes-in SFI memory safety via `LeanQbe.Claims.Core.WasmSfi`:
   - `lz4_bytes_semScc`: `decodeNormalizeAndLowerWasm_semScc` (`auxBytes = 0`).
   - `lz4_iso_bytes_state_semScc`: `decodeNormalizeAndLowerWasm_state_semScc` (`auxBytes = 8`).
2. Zero-hypothesis kernel-validated core & isolated-aux AST proofs:
   - `lz4CoreWm_valid`, `lz4IsoCoreWm_valid` (`validateModule = true` via `t_kernel_rfl`).
   - `lz4TopoMod_acyclic`, `lz4TopoAltMod_acyclic`, `lz4IsoTopoMod_acyclic` via
     `lowerModule_order_checkAcyclic` (zero kernel reduction of `lowerSeq`).
   - `lz4Core_preserves_host_mem`, `lz4IsoCore_preserves_host_mem_state`,
     `lz4Core_moduleOk`, `lz4IsoCore_state_moduleOk`.
3. Closed host-wrapper + guest `ModuleOk` (`lz4ClosedMod_moduleOk`, `lz4FiMod_moduleOk`),
   base-0 `Spec6At` (`lz4Fi_spec6At`), and `Verified6.ofSpec` (`lz4Fi_verified6`) for `FastInterp`
   (`Pack64`), proving `status ∈ {0, 1, 2, 3}` and host/input buffer preservation.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.WasmShowcase

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp

/-! ## 1. Universal Binary `.wasm` Decode+Normalize+Lower SFI Soundness -/

public theorem lz4_bytes_ok {wm : WModule} {mod : Module}
    (h : lz4LoweredRes = .ok (wm, mod)) :
    validateModule wm = true ∧ mod = lowerModule wm :=
  decodeNormalizeAndLowerWasm_ok h

public theorem lz4_bytes_auxBytes {wm : WModule} {mod : Module}
    (h : lz4LoweredRes = .ok (wm, mod)) : wm.auxBytes = 0 :=
  decodeNormalizeAndLowerWasm_auxBytes_of_false rfl h

public theorem lz4_bytes_semScc {wm : WModule} {mod : Module}
    (h : lz4LoweredRes = .ok (wm, mod)) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) (mod.fns.map Fn.sig))
      (Env.semScc mod Γext) :=
  LeanQbe.Claims.Core.WasmSfi.decodeNormalizeAndLowerWasm_semScc
    h (lz4_bytes_auxBytes h) Γext

public theorem lz4_iso_bytes_ok {wm : WModule} {mod : Module}
    (h : lz4IsoLoweredRes = .ok (wm, mod)) :
    validateModule wm = true ∧ mod = lowerModule wm :=
  decodeNormalizeAndLowerWasm_ok h

public theorem lz4_iso_bytes_state_semScc {wm : WModule} {mod : Module}
    (h : lz4IsoLoweredRes = .ok (wm, mod)) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxStateEnv wm i) (mod.fns.map Fn.sig))
      (Env.semScc mod Γext) :=
  LeanQbe.Claims.Core.WasmSfi.decodeNormalizeAndLowerWasm_state_semScc h Γext

/-! ## 2. Unconditional Validation, Topological Acyclicity, & Host/Aux Isolation -/

public theorem lz4CoreWm_valid : validateModule lz4CoreWm = true := by
  t_kernel_rfl

public theorem lz4IsoCoreWm_valid : validateModule lz4IsoCoreWm = true := by
  t_kernel_rfl

public theorem lz4CoreWm_auxBytes : lz4CoreWm.auxBytes = 0 := rfl

public theorem lz4IsoCoreWm_auxBytes_pos : 0 < lz4IsoCoreWm.auxBytes := by decide

public theorem lz4TopoOrder_nodup : lz4TopoOrder.Nodup := by decide

public theorem lz4TopoAltOrder_nodup : lz4TopoAltOrder.Nodup := by decide

public theorem lz4IsoTopoOrder_nodup : lz4IsoTopoOrder.Nodup := by decide

public theorem lz4TopoMod_acyclic : lz4TopoMod.checkAcyclic = true :=
  lowerModule_order_checkAcyclic lz4CoreWm_valid lz4TopoOrder_nodup (by t_kernel_rfl)

public theorem lz4TopoAltMod_acyclic :
    ({ fns := (lz4TopoAltOrder.filterMap (fun i => lz4CoreWm.funcs[i]?)).map
         (lowerFn lz4CoreWm),
       externs := [], exits := [] } : Module).checkAcyclic = true :=
  lowerModule_order_checkAcyclic lz4CoreWm_valid lz4TopoAltOrder_nodup (by t_kernel_rfl)

public theorem lz4IsoTopoMod_acyclic : lz4IsoTopoMod.checkAcyclic = true :=
  lowerModule_order_checkAcyclic lz4IsoCoreWm_valid lz4IsoTopoOrder_nodup (by t_kernel_rfl)

public theorem lz4CoreMod_acyclic : (lowerModule lz4CoreWm).checkAcyclic = true :=
  lowerModule_checkAcyclic lz4CoreWm_valid (by t_kernel_rfl)

public theorem lz4IsoCoreMod_acyclic : (lowerModule lz4IsoCoreWm).checkAcyclic = true :=
  lowerModule_checkAcyclic lz4IsoCoreWm_valid (by t_kernel_rfl)

public theorem lz4CoreMod_moduleOk :
    ModuleOk (WasmSandboxEnvAny lz4CoreWm) (lowerModule lz4CoreWm) :=
  LeanQbe.Claims.Core.WasmSfi.lowerModule_moduleOk lz4CoreWm_valid rfl lz4CoreMod_acyclic

public theorem lz4IsoCoreMod_state_moduleOk :
    ModuleOk (WasmSandboxStateEnvAny lz4IsoCoreWm) (lowerModule lz4IsoCoreWm) :=
  LeanQbe.Claims.Core.WasmSfi.lowerModule_state_moduleOk lz4IsoCoreWm_valid lz4IsoCoreMod_acyclic

/-- Universal host-memory isolation (`auxBytes = 0`) for every function in `lz4CoreWm`. -/
public theorem lz4Core_preserves_host_mem (Γext : Env) {f : WFunc} (hf : f ∈ lz4CoreWm.funcs)
    (vmCtx memBase memLen memCap fuel : BitVec 64)
    (args : Tup Val (((lz4CoreWm.types[f.typeIdx]?).getD {}).params.map WValTy.toTy))
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmem : WasmMemInv lz4CoreWm.memory.isSome vmCtx memBase memLen memCap R mem)
    (Q : Post (wasmAbiResults ((lz4CoreWm.types[f.typeIdx]?).getD {}))) (X : XPost)
    (hpost : ∀ ys mem', (ys.1 = 0#32 ∨ ys.1 = 1#32 ∨ ys.1 = 2#32) → ys.2.1.toNat ≤ fuel.toNat →
      (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
        WasmMemInv lz4CoreWm.memory.isSome vmCtx memBase memLen' memCap R mem') →
      Q ys mem') :
    Env.semScc (lowerModule lz4CoreWm) Γext f.name
      (wasmAbiParams ((lz4CoreWm.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((lz4CoreWm.types[f.typeIdx]?).getD {})) (vmCtx, fuel, args) mem Q X :=
  LeanQbe.Claims.Core.WasmSfi.wasm_preserves_host_mem
    lz4CoreWm_valid rfl Γext hf vmCtx memBase memLen memCap fuel args hmem Q X hpost

/-- Universal host-memory + isolated aux-buffer (`auxBytes = 8`) isolation for `lz4IsoCoreWm`. -/
public theorem lz4IsoCore_preserves_host_mem_state (Γext : Env) {f : WFunc}
    (hf : f ∈ lz4IsoCoreWm.funcs) (vmCtx memBase memLen memCap auxBase fuel : BitVec 64)
    (args : Tup Val (((lz4IsoCoreWm.types[f.typeIdx]?).getD {}).params.map WValTy.toTy))
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmem : WasmStateMemInv lz4IsoCoreWm.memory.isSome (decide (0 < lz4IsoCoreWm.auxBytes))
      vmCtx memBase memLen memCap auxBase lz4IsoCoreWm.auxBytes R mem)
    (Q : Post (wasmAbiResults ((lz4IsoCoreWm.types[f.typeIdx]?).getD {}))) (X : XPost)
    (hpost : ∀ ys mem', WasmStatePost lz4IsoCoreWm.memory.isSome
      (decide (0 < lz4IsoCoreWm.auxBytes)) vmCtx memBase memLen memCap auxBase fuel
      lz4IsoCoreWm.auxBytes ((lz4IsoCoreWm.types[f.typeIdx]?).getD {}).results R ys mem' →
      Q ys mem') :
    Env.semScc (lowerModule lz4IsoCoreWm) Γext f.name
      (wasmAbiParams ((lz4IsoCoreWm.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((lz4IsoCoreWm.types[f.typeIdx]?).getD {})) (vmCtx, fuel, args) mem Q X :=
  LeanQbe.Claims.Core.WasmSfi.wasm_preserves_host_mem_state
    lz4IsoCoreWm_valid Γext hf vmCtx memBase memLen memCap auxBase fuel args hmem Q X hpost

/-! ## 3. Closed Host Wrapper + Guest `ModuleOk` & `FastInterp` `Verified6` -/

@[expose] public def lz4SfiPackSpec (as : List Ty) : Spec as [i64] :=
  match as with
  | [.bits 64, .bits 64, .bits 32, .bits 32] => fun (vmCtx, _fuel, _, _, ()) m Q _ =>
      ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
        WasmMemInv true vmCtx memBase memLen memCap R m ∧
        ∀ (r : BitVec 64) m',
          (r >>> 32 = 0#64 ∨ r >>> 32 = 1#64 ∨ r >>> 32 = 2#64) →
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            WasmMemInv true vmCtx memBase memLen' memCap R m') →
          Q (r, ()) m'
  | [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32, .bits 32] =>
      fun (vmCtx, _fuel, _, _, _, _, ()) m Q _ =>
      ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
        WasmMemInv true vmCtx memBase memLen memCap R m ∧
        ∀ (r : BitVec 64) m',
          (r >>> 32 = 0#64 ∨ r >>> 32 = 1#64 ∨ r >>> 32 = 2#64) →
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            WasmMemInv true vmCtx memBase memLen' memCap R m') →
          Q (r, ()) m'
  | _ => fun _ _ _ _ => False

@[expose] public def lz4HostEnv : Env
  | "lz4_sfi_compress", [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32, .bits 32],
      [.bits 64] => lz4SfiPackSpec [i64, i64, i32, i32, i32, i32]
  | "lz4_sfi_decompress", [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32, .bits 32],
      [.bits 64] => lz4SfiPackSpec [i64, i64, i32, i32, i32, i32]
  | "lz4_sfi_decompress_hostile", [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32, .bits 32],
      [.bits 64] => lz4SfiPackSpec [i64, i64, i32, i32, i32, i32]
  | "lz4_sfi_crc32", [.bits 64, .bits 64, .bits 32, .bits 32],
      [.bits 64] => lz4SfiPackSpec [i64, i64, i32, i32]
  | "lz4_sfi_roundtrip", [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32, .bits 32],
      [.bits 64] => lz4SfiPackSpec [i64, i64, i32, i32, i32, i32]
  | nm, as, bs => WasmSandboxEnvAny lz4CoreWm nm as bs

@[expose] public def lz4FiPost (bs1 bs2 : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  (r >>> 32 = 0#64 ∨ r >>> 32 = 1#64 ∨ r >>> 32 = 2#64 ∨ r >>> 32 = 3#64) ∧
  (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
    region (fiPtrOut bs1.length bs2.length) n) m'

@[expose] public def lz4FiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, p2, len2, po, n, ()) m Q _ =>
    ∃ (bs1 bs2 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      p2 = fiPtr2 bs1.length ∧
      len2 = BitVec.ofNat 64 bs2.length ∧
      po = fiPtrOut bs1.length bs2.length ∧
      bs1.length + bs2.length + n.toNat < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆ region po n.toNat ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r >>> 32 = 0#64 ∨ r >>> 32 = 1#64 ∨ r >>> 32 = 2#64 ∨ r >>> 32 = 3#64) →
        (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆ region po n.toNat ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def lz4FiEnv : Env
  | "lz4_fi", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => lz4FiSpec
  | nm, as, bs => lz4HostEnv nm as bs

private theorem lz4_pack_ushr32 (st res : BitVec 32)
    (hst : st = 0#32 ∨ st = 1#32 ∨ st = 2#32) :
    ((st.setWidth 64 <<< 32) ||| res.setWidth 64) >>> 32 = 0#64 ∨
    ((st.setWidth 64 <<< 32) ||| res.setWidth 64) >>> 32 = 1#64 ∨
    ((st.setWidth 64 <<< 32) ||| res.setWidth 64) >>> 32 = 2#64 := by
  have hAux : ∀ (c : BitVec 32),
      ((c.setWidth 64 <<< 32) ||| res.setWidth 64) >>> 32 = c.setWidth 64 := by
    intro c
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · have hnot : ¬ (32 + i < 32) := by omega
      have hlt64 : 32 + i < 64 := by omega
      have hsub : 32 + i - 32 = i := by omega
      have hgeRes : res.getLsbD (32 + i) = false :=
        Bool.eq_false_iff.mpr fun h => absurd (BitVec.lt_of_getLsbD h) (by omega)
      simp only [hi, hnot, hlt64, hsub, hgeRes, decide_true, decide_false, Bool.not_false,
        Bool.true_and, Bool.or_false]
    · have hge : ¬ (32 + i < 64) := by omega
      have hgeC : c.getLsbD i = false :=
        Bool.eq_false_iff.mpr fun h => absurd (BitVec.lt_of_getLsbD h) (by omega)
      simp only [hge, hgeC, decide_false, Bool.false_and, Bool.false_or]
  rw [hAux]
  rcases hst with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem lz4TopoMod_fns_sub :
    ∀ f ∈ lz4TopoMod.fns, f ∈ (lowerModule lz4CoreWm).fns := by
  intro f hf
  obtain ⟨wf, hwf, rfl⟩ := List.mem_map.mp hf
  obtain ⟨i, _, hget⟩ := List.mem_filterMap.mp hwf
  exact List.mem_map.mpr ⟨wf, List.mem_of_getElem? hget, rfl⟩

private theorem lz4TopoMod_moduleOk :
    ModuleOk (WasmSandboxEnvAny lz4CoreWm) lz4TopoMod := by
  refine Module.moduleOk_of_checkAcyclic lz4TopoMod_acyclic ?_ ?_
  · intro f hf
    exact lowerModule_wf lz4CoreWm f (lz4TopoMod_fns_sub f hf)
  · intro f hf xs m Q X hsp
    have hmem := lz4TopoMod_fns_sub f hf
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
    exact (lz4CoreMod_moduleOk.fnsOk pre f post hsplit).2.2 xs m Q X hsp

private theorem lz4SfiCompress_wf : lz4SfiCompressFn.Wf := by t_wf_reify
private theorem lz4SfiDecompress_wf : lz4SfiDecompressFn.Wf := by t_wf_reify
private theorem lz4SfiHostile_wf : lz4SfiDecompressHostileFn.Wf := by t_wf_reify
private theorem lz4SfiCrc32_wf : lz4SfiCrc32Fn.Wf := by t_wf_reify
private theorem lz4SfiRoundtrip_wf : lz4SfiRoundtripFn.Wf := by t_wf_reify
private theorem lz4FiFn_wf : lz4FiFn.Wf := by t_wf_reify

private theorem lz4SfiWrapper6_wp {Γ : Env} {fnName : Sym}
    (hExt : ∀ xs m Q X,
      WasmSandboxEnvAny lz4CoreWm fnName [i64, i64, i32, i32, i32, i32] [i32, i64, i32]
        xs m Q X →
      Γ fnName [i64, i64, i32, i32, i32, i32] [i32, i64, i32] xs m Q X)
    (hwf : ∃ wf ∈ lz4CoreWm.funcs, wf.name = fnName ∧
      ((lz4CoreWm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32, .i32], [.i32]⟩)
    (xs : Tup Val [i64, i64, i32, i32, i32, i32]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hsp : lz4SfiPackSpec [i64, i64, i32, i32, i32, i32] xs m Q X) :
    Func.wp Γ
      (fun V L (xs' : Tup V [i64, i64, i32, i32, i32, i32]) =>
        Expr.call (V := V) (L := L) (rs := [i64])
          (as := [i64, i64, i32, i32, i32, i32]) (bs := [i32, i64, i32]) fnName
          (.var xs'.1, .var xs'.2.1, .var xs'.2.2.1, .var xs'.2.2.2.1,
            .var xs'.2.2.2.2.1, .var xs'.2.2.2.2.2.1, ()) fun resTup =>
          .let_ (Op.mk (.zext 32 64) (.var resTup.1, ())) fun stu =>
          .let_ (Op.mk (.shl i64) (.var stu.1, .imm 32#64, ())) fun hi =>
          .let_ (Op.mk (.zext 32 64) (.var resTup.2.2.1, ())) fun lo =>
          .let_ (Op.mk (.or i64) (.var hi.1, .var lo.1, ())) fun out =>
          .ret (.var out.1, ()))
      xs m Q X := by
  rcases xs with ⟨vmCtx, fuel, a0, a1, a2, a3, ⟨⟩⟩
  rcases hsp with ⟨memBase, memLen, memCap, R, hm, hQ⟩
  rcases hwf with ⟨wf, hwfMem, hname, hft⟩
  unfold Func.wp
  refine ⟨WasmPost true vmCtx memBase memLen memCap fuel [.i32] R, X,
    hExt _ m _ X (wasmSandboxEnvAny_call4 hwfMem hname hft rfl vmCtx fuel a0 a1 a2 a3
      memBase memLen memCap R m _ X hm fun _ _ x => x), ?_, fun _ _ _ _ h => h⟩
  rintro ⟨st, _rf, res, ⟨⟩⟩ m' ⟨hst, _, memLen', hlen', hm'⟩
  sym =>
    fsteps
    · tactic => exact lz4_pack_ushr32 st res hst
    · tactic => exact ⟨memLen', hlen', hm'⟩

private theorem lz4SfiCrc32_wp {Γ : Env}
    (hExt : ∀ xs m Q X,
      WasmSandboxEnvAny lz4CoreWm "lz4_crc32" [i64, i64, i32, i32] [i32, i64, i32] xs m Q X →
      Γ "lz4_crc32" [i64, i64, i32, i32] [i32, i64, i32] xs m Q X)
    (xs : Tup Val [i64, i64, i32, i32]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hsp : lz4SfiPackSpec [i64, i64, i32, i32] xs m Q X) :
    Func.wp Γ lz4SfiCrc32Fn.body xs m Q X := by
  rcases xs with ⟨vmCtx, fuel, a0, a1, ⟨⟩⟩
  rcases hsp with ⟨memBase, memLen, memCap, R, hm, hQ⟩
  unfold Func.wp lz4SfiCrc32Fn
  refine ⟨WasmPost true vmCtx memBase memLen memCap fuel [.i32] R, X, ?_, ?_, fun _ _ _ _ h => h⟩
  · refine hExt _ m _ X ⟨fuel.toNat, lz4CoreFn4, List.mem_of_getElem? (i := 4) rfl, ?_⟩
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, memBase, memLen, memCap, R, hm, fun _ _ x => x⟩
  · rintro ⟨st, _rf, res, ⟨⟩⟩ m' ⟨hst, _, memLen', hlen', hm'⟩
    sym =>
      fsteps
      · tactic => exact lz4_pack_ushr32 st res hst
      · tactic => exact ⟨memLen', hlen', hm'⟩

public theorem lz4HostMod_acyclic : lz4HostMod.checkAcyclic = true := by
  t_kernel_rfl

public theorem lz4HostMod_moduleOk : ModuleOk lz4HostEnv lz4HostMod := by
  refine Module.moduleOk_of_checkAcyclic lz4HostMod_acyclic ?_ ?_
  · intro f hf
    simp only [lz4HostMod, lz4HostFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact lz4SfiCompress_wf
    · exact lz4SfiDecompress_wf
    · exact lz4SfiHostile_wf
    · exact lz4SfiCrc32_wf
    · exact lz4SfiRoundtrip_wf
  · intro f hf xs m Q X hsp
    simp only [lz4HostMod, lz4HostFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact lz4SfiWrapper6_wp (fun _ _ _ _ h => h)
        ⟨lz4CoreFn1, List.mem_of_getElem? (i := 1) rfl, rfl, rfl⟩ xs m Q X hsp
    · exact lz4SfiWrapper6_wp (fun _ _ _ _ h => h)
        ⟨lz4CoreFn2, List.mem_of_getElem? (i := 2) rfl, rfl, rfl⟩ xs m Q X hsp
    · exact lz4SfiWrapper6_wp (fun _ _ _ _ h => h)
        ⟨lz4CoreFn3, List.mem_of_getElem? (i := 3) rfl, rfl, rfl⟩ xs m Q X hsp
    · exact lz4SfiCrc32_wp (fun _ _ _ _ h => h) xs m Q X hsp
    · exact lz4SfiWrapper6_wp (fun _ _ _ _ h => h)
        ⟨lz4CoreFn5, List.mem_of_getElem? (i := 5) rfl, rfl, rfl⟩ xs m Q X hsp

@[expose] public def lz4ClosedEnv : Env :=
  Env.linkUnion lz4TopoMod (WasmSandboxEnvAny lz4CoreWm) lz4HostMod lz4HostEnv

public theorem lz4ClosedMod_moduleOk : ModuleOk lz4ClosedEnv lz4ClosedMod := by
  change ModuleOk lz4ClosedEnv (lz4TopoMod.link lz4HostMod)
  refine ModuleOk.link lz4TopoMod_moduleOk lz4HostMod_moduleOk rfl rfl ?_ ?_ ?_
  · intro s hs
    have hchk : (lz4HostMod.fns.map Fn.name).all
        (fun nm => !lz4TopoMod.names.elem nm) = true := by t_kernel_rfl
    exact not_mem_of_elem_false (List.all_eq_true.mp hchk s hs)
  · intro s hs
    change s ∈ (lz4HostMod.externs.map Extern.sig) at hs
    have hchk : (lz4HostMod.externs.map Extern.sig).all
        (fun sg => lz4TopoMod.sigs.elem sg) = true := by t_kernel_rfl
    exact List.elem_iff.mp (List.all_eq_true.mp hchk s hs)
  · intro e he xs m Q X h
    simp only [lz4HostMod, lz4GuestExterns, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact h

@[expose] public def lz4HostExterns : List Extern :=
  [ ⟨"lz4_sfi_compress", [i64, i64, i32, i32, i32, i32], [i64]⟩,
    ⟨"lz4_sfi_decompress", [i64, i64, i32, i32, i32, i32], [i64]⟩,
    ⟨"lz4_sfi_decompress_hostile", [i64, i64, i32, i32, i32, i32], [i64]⟩,
    ⟨"lz4_sfi_crc32", [i64, i64, i32, i32], [i64]⟩,
    ⟨"lz4_sfi_roundtrip", [i64, i64, i32, i32, i32, i32], [i64]⟩ ]

@[expose] public def lz4FiWrapMod : Module where
  fns := [lz4FiFn]
  externs := lz4HostExterns
  exits := []

private theorem lz4_fi_callsOk : lz4FiFn.callsOk (lz4HostExterns.map Extern.sig) [] := by
  simp only [Fn.callsOk, lz4FiFn, Expr.callsOk, Blocks.callsOk, lz4HostExterns, Extern.sig,
    List.map_cons, List.map_nil, List.mem_cons, and_self, true_or, or_true]

private theorem lz4Fi_call_wp {Γ : Env}
    (hExt : ∀ fnName as,
      (fnName, as, [i64]) ∈ lz4HostExterns.map Extern.sig →
      ∀ xs m Q X,
        lz4SfiPackSpec as xs m Q X →
        Γ fnName as [i64] xs m Q X)
    {w mb mc : BitVec 64} {FrameRest : Mem 64 → Prop} {m' : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hAfter : ∀ m'' ml' (r : BitVec 64),
      (r >>> 32 = 0#64 ∨ r >>> 32 = 1#64 ∨ r >>> 32 = 2#64 ∨ r >>> 32 = 3#64) →
      WasmMemInv true w mb ml' mc FrameRest m'' → Q (r, ()) m'')
    {as : List Ty} (xs : Tup Val as)
    (fnName : Sym) (hMem : (fnName, as, [i64]) ∈ lz4HostExterns.map Extern.sig)
    (hsp : lz4SfiPackSpec as xs m'
      (fun r m'' =>
        (r.1 >>> 32 = 0#64 ∨ r.1 >>> 32 = 1#64 ∨ r.1 >>> 32 = 2#64) ∧
        ∃ ml', mc.toNat ≤ ml'.toNat ∧ WasmMemInv true w mb ml' mc FrameRest m'') X) :
    ∃ P E,
      Γ fnName as [i64] xs m' P E ∧
      (∀ r m'', P r m'' → Q (r.1, ()) m'') ∧
      (∀ g cs xs m'', E g cs xs m'' → X g cs xs m'') := by
  refine ⟨_, X, hExt fnName _ hMem _ m' _ X hsp, ?_, fun _ _ _ _ h => h⟩
  rintro ⟨r, ⟨⟩⟩ m'' ⟨hr, ml', _, hm''⟩
  have hr4 : r >>> 32 = 0#64 ∨ r >>> 32 = 1#64 ∨ r >>> 32 = 2#64 ∨ r >>> 32 = 3#64 :=
    hr.elim Or.inl fun h12 => h12.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl)
  exact hAfter m'' ml' r hr4 hm''

private theorem lz4_fi_wp (Γ : Env)
    (hExt : ∀ fnName as,
      (fnName, as, [i64]) ∈ lz4HostExterns.map Extern.sig →
      ∀ xs m Q X,
        lz4SfiPackSpec as xs m Q X →
        Γ fnName as [i64] xs m Q X) :
    ∀ xs m Q X, lz4FiSpec xs m Q X → Func.wp Γ lz4FiFn.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X
    ⟨bs1, bs2, R, rfl, rfl, rfl, rfl, rfl, hfit, hm, hQ⟩
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by wnf_omega
  have hpo_nat : (fiPtrOut bs1.length bs2.length).toNat = bs1.length + bs2.length := by
    unfold fiPtrOut; wnf_omega
  have hpo_fit : (fiPtrOut bs1.length bs2.length).toNat + n.toNat < 2 ^ 64 := by
    rw [hpo_nat]; exact hfit
  have h3_ushr : (0x300000000#64 : BitVec 64) >>> 32 = 3#64 := rfl
  have hEarly : Q (0x300000000#64, ()) m :=
    hQ 0x300000000#64 m (Or.inr (Or.inr (Or.inr h3_ushr))) hm
  let po0 := fiPtrOut bs1.length bs2.length
  let w := fiAlign64Bv po0
  let pad := fiAlign64PadNat po0.toNat
  let mb := w + 64#64
  generalize hP0 : (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
    region (fiPtrOut bs1.length bs2.length) n.toNat ⋆ R) = P0 at hm
  dsimp only [Func.wp, lz4FiFn]
  sym =>
    fsteps_nogrp
    · tactic => exact hEarly
    · tactic => exact hEarly
    · tactic => exact hEarly
    · tactic => exact hEarly
    · ftactic =>
        subst hP0
        have h48' : 48 ≤ bs1.length := by wnf_omega
        have hw_eq : (po0 + (63 : BitVec 64)) &&& (-64 : BitVec 64) = w := rfl
        have hle_pad : (w - po0).toNat ≤ n.toNat := by
          rw [← hw_eq]; dsimp only [po0]; wnf_omega
        have hpad := (fiAlign64Bv_sub_le_iff hpo_fit).mp hle_pad
        have havail_eq : (n - (w - po0)).toNat = n.toNat - pad := by
          dsimp only [w, pad, po0]
          rw [bv64_sub_pad_of_le hpo_fit hle_pad]; wnf_omega
        have havail_ge : 65600 ≤ n.toNat - pad := by
          have hsm : 65600 ≤ (n - (w - po0)).toNat := by
            rw [← hw_eq]; dsimp only [po0]; wnf_omega
          omega
        have havail64 : 64 ≤ n.toNat - pad := by omega
        let mc0 := n - (w - fiPtrOut bs1.length bs2.length) - 64#64
        let mc := if BitVec.ult 0x10000000#64 mc0 then 0x10000000#64 else mc0
        have hmc0_nat : mc0.toNat = n.toNat - pad - 64 := by
          have h64 : (64#64 : BitVec 64) ≤ n - (w - fiPtrOut bs1.length bs2.length) :=
            BitVec.le_def.mpr (by dsimp only [po0] at havail_eq; rw [havail_eq]; exact havail64)
          dsimp only [mc0]; rw [BitVec.toNat_sub_of_le h64]; exact congrArg (· - 64) havail_eq
        have hmc_le : mc.toNat ≤ n.toNat - pad - 64 := by dsimp only [mc]; split <;> wnf_omega
        let Rhost : Mem 64 → Prop := bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆ R
        have hm_po : (region po0 n.toNat ⋆ Rhost) m := by dsimp only [po0, Rhost]; fperm hm
        obtain ⟨hok1, hok2, hok3, hm_inv3⟩ :=
          wasm_init_vmctx hpad havail64 hpo_fit hm_po mc hmc_le
        let FrameRest := wasmHostFrame po0 mc n.toNat Rhost
        rw [hw_eq]
        refine FC.C0Stepper.wp_store_of _ _ _ _ _ _ _ _ hok1
          (FC.C0Stepper.wp_store_of _ _ _ _ _ _ _ _ hok2
            (FC.C0Stepper.wp_store_of _ _ _ _ _ _ _ _ hok3 ?_))
        let m3 := storeMem (storeMem (storeMem m i64 w mb) i64 (w + 8#64) mc)
          i64 (w + 16#64) mc
        have hm3_bs1 : (bytes 0#64 bs1 ⋆ (cell64 w mb ⋆ cell64 (w + 8#64) mc ⋆
            cell64 (w + 16#64) mc ⋆ region mb mc.toNat ⋆
            region po0 pad ⋆ region (w + 24#64) 40 ⋆
            region (mb + mc) (n.toNat - pad - 64 - mc.toNat) ⋆
            bytes (fiPtr2 bs1.length) bs2 ⋆ R)) m3 := by
          have hs := hm_inv3.2
          dsimp only [FrameRest, wasmHostFrame, Rhost, w, pad, mb] at hs ⊢
          fperm hs
        have hl0 := loadVal_bytes_u64_zero_readU64LE (by omega) (by omega) hm3_bs1
        have hl8 := loadVal_bytes_u64_readU64LE (off := 8) (by omega) (by omega) hm3_bs1
        have hl16 := loadVal_bytes_u64_readU64LE (off := 16) (by omega) (by omega) hm3_bs1
        have hl24 := loadVal_bytes_u64_readU64LE (off := 24) (by omega) (by omega) hm3_bs1
        have hl32 := loadVal_bytes_u64_readU64LE (off := 32) (by omega) (by omega) hm3_bs1
        have hl40 := loadVal_bytes_u64_readU64LE (off := 40) (by omega) (by omega) hm3_bs1
        clear hm3_bs1
        have hAfter : ∀ m' ml' (r : BitVec 64),
            (r >>> 32 = 0#64 ∨ r >>> 32 = 1#64 ∨ r >>> 32 = 2#64 ∨ r >>> 32 = 3#64) →
            WasmMemInv true w mb ml' mc FrameRest m' → Q (r, ()) m' := by
          intro m' ml' r hr hwm
          have hres := wasm_restore_region hpad havail64 hpo_fit mc ml' hmc_le hwm
          exact hQ r m' hr (by dsimp only [Rhost, po0] at hres; fperm hres)
        have hTrap3 : Q (0x300000000#64, ()) m3 :=
          hAfter m3 mc 0x300000000#64 (Or.inr (Or.inr (Or.inr h3_ushr))) hm_inv3
        refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hl0 ?_
        sym => fsteps_nogrp; ftactic =>
          refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hl8 ?_
          sym => fsteps_nogrp; ftactic =>
            refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hl16 ?_
            sym => fsteps_nogrp; ftactic =>
              refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hl24 ?_
              sym => fsteps_nogrp; ftactic =>
                refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hl32 ?_
                sym => fsteps_nogrp; ftactic =>
                  refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hl40 ?_
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hTrap3
                    · tactic => exact hTrap3
                    · tactic => exact hTrap3
                    · ftactic =>
                        rename_i _ hcpy1
                        let plen := BitVec.ofNat 64 bs1.length - 48#64
                        let cpy0 := readU64LE bs1 40
                        let cpy := if cpy0 = 0#64 then 65536#64 else cpy0
                        have hplen_nat : plen.toNat = bs1.length - 48 := by
                          dsimp only [plen]; wnf_omega
                        have hmc_fold :
                            (if (268435456 : BitVec 64).toNat <
                                (2 ^ 64 - (64 : BitVec 64).toNat +
                                  (2 ^ 64 - (2 ^ 64 - (fiPtrOut bs1.length bs2.length).toNat +
                                    w.toNat) % 2 ^ 64 + n.toNat)) % 2 ^ 64 then
                              (268435456 : BitVec 64)
                            else n - (w - fiPtrOut bs1.length bs2.length) - 64) = mc := by
                          dsimp only [mc, mc0]
                          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub,
                            Nat.add_mod_mod]
                          rfl
                        have hcpy_fold :
                            (if readU64LE bs1 40 = 0 then (65536 : BitVec 64)
                             else readU64LE bs1 40) = cpy := rfl
                        have hcpy2 := hc
                        rw [hmc_fold, hcpy_fold] at hcpy1 hcpy2
                        have hcpy_le : cpy.toNat ≤ mc.toNat := Nat.le_of_not_lt hcpy1
                        have hplen_rem : plen.toNat ≤ mc.toNat - cpy.toNat := by
                          have hsub : (2 ^ 64 - cpy.toNat + mc.toNat) % 2 ^ 64 =
                              mc.toNat - cpy.toNat := by
                            have := mc.isLt; omega
                          have hpl : (2 ^ 64 - (48 : BitVec 64).toNat + bs1.length) % 2 ^ 64 =
                              plen.toNat := by
                            rw [hplen_nat, show (48 : BitVec 64).toNat = 48 from rfl]
                            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                            omega
                          rw [hsub, hpl] at hcpy2
                          exact Nat.le_of_not_lt hcpy2
                        refine wp_while_state1 (fun i : BitVec 64 => i)
                          (fun i => plen.toNat - i.toNat)
                          (fun i m' => i.toNat ≤ plen.toNat ∧
                            WasmMemInv true w mb mc mc FrameRest m')
                          (fun J hJ => by
                            sym =>
                              fsteps
                              tactic => exact ⟨Nat.zero_le _, hm_inv3⟩)
                          (fun J i m' ⟨_, hm'_inv⟩ ih => ?_)
                        dsimp only [Blocks.get_here]
                        have hTrapM' : Q (0x300000000#64, ()) m' :=
                          hAfter m' mc 0x300000000#64
                            (Or.inr (Or.inr (Or.inr h3_ushr))) hm'_inv
                        let Qcall : Post [i64] := fun r m'' =>
                          (r.1 >>> 32 = 0#64 ∨ r.1 >>> 32 = 1#64 ∨ r.1 >>> 32 = 2#64) ∧
                          ∃ ml', mc.toNat ≤ ml'.toNat ∧
                            WasmMemInv true w mb ml' mc FrameRest m''
                        have hPack6 : ∀ {a0 a1 a2 a3 : BitVec 32},
                            lz4SfiPackSpec [i64, i64, i32, i32, i32, i32]
                              (w, readU64LE bs1 8, a0, a1, a2, a3, ()) m' Qcall X :=
                          ⟨mb, mc, mc, FrameRest, hm'_inv, fun _ _ hr hm'' => ⟨hr, hm''⟩⟩
                        have hPack4 : ∀ {a0 a1 : BitVec 32},
                            lz4SfiPackSpec [i64, i64, i32, i32]
                              (w, readU64LE bs1 8, a0, a1, ()) m' Qcall X :=
                          ⟨mb, mc, mc, FrameRest, hm'_inv, fun _ _ hr hm'' => ⟨hr, hm''⟩⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact lz4Fi_call_wp hExt hAfter _ "lz4_sfi_compress"
                                (List.mem_of_getElem? (i := 0) rfl) hPack6
                          · ftactic =>
                              exact lz4Fi_call_wp hExt hAfter _ "lz4_sfi_decompress"
                                (List.mem_of_getElem? (i := 1) rfl) hPack6
                          · ftactic =>
                              exact lz4Fi_call_wp hExt hAfter _ "lz4_sfi_decompress_hostile"
                                (List.mem_of_getElem? (i := 2) rfl) hPack6
                          · ftactic =>
                              exact lz4Fi_call_wp hExt hAfter _ "lz4_sfi_crc32"
                                (List.mem_of_getElem? (i := 3) rfl) hPack4
                          · ftactic =>
                              exact lz4Fi_call_wp hExt hAfter _ "lz4_sfi_roundtrip"
                                (List.mem_of_getElem? (i := 4) rfl) hPack6
                          · tactic => exact hTrapM'
                          · ftactic =>
                              have hi_lt : i.toNat < plen.toNat := by dsimp only [plen]; wnf_omega
                              have hm'_src : (Eq (bs1.At 0#64) ⋆
                                  (cell64 w mb ⋆ cell64 (w + 8#64) mc ⋆
                                    cell64 (w + 16#64) mc ⋆ region mb mc.toNat ⋆
                                    region po0 pad ⋆ region (w + 24#64) 40 ⋆
                                    region (mb + mc) (n.toNat - pad - 64 - mc.toNat) ⋆
                                    bytes (fiPtr2 bs1.length) bs2 ⋆ R)) m' := by
                                have hs := hm'_inv.2
                                dsimp only [FrameRest, wasmHostFrame, Rhost, bytes, w,
                                  pad, mb] at hs ⊢
                                fperm hs
                              exact wasm_copy_u8_wp (srcOff := 48) (dstOff := cpy)
                                hi_lt (by omega) (by omega)
                                (by change (0#64 : BitVec 64) + 48#64 + i = _
                                    rw [BitVec.zero_add, BitVec.zero_add, BitVec.ofNat_add,
                                      BitVec.ofNat_toNat, BitVec.setWidth_eq])
                                (by simp only [mb, cpy, cpy0, beq_iff_eq]; rfl)
                                (by omega) hm'_src hm'_inv ih

private theorem lz4FiWrapMod_acyclic : lz4FiWrapMod.checkAcyclic = true := by
  t_kernel_rfl

private theorem lz4FiWrapMod_moduleOk : ModuleOk lz4FiEnv lz4FiWrapMod := by
  refine Module.moduleOk_of_checkAcyclic lz4FiWrapMod_acyclic ?_ ?_
  · intro f hf
    simp only [lz4FiWrapMod, List.mem_singleton] at hf; subst hf
    exact lz4FiFn_wf
  · intro f hf xs m Q X hsp
    simp only [lz4FiWrapMod, List.mem_singleton] at hf; subst hf
    refine lz4_fi_wp lz4FiEnv (fun fnName as hmem ys m' Q' X' hy => ?_) xs m Q X hsp
    simp only [lz4HostExterns, Extern.sig, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
      ⟨rfl, rfl, _⟩ <;> exact hy

@[expose] public def lz4FiFullEnv : Env :=
  Env.linkUnion lz4ClosedMod lz4ClosedEnv lz4FiWrapMod lz4FiEnv

public theorem lz4FiMod_moduleOk : ModuleOk lz4FiFullEnv lz4FiMod := by
  change ModuleOk lz4FiFullEnv (lz4ClosedMod.link lz4FiWrapMod)
  refine ModuleOk.link lz4ClosedMod_moduleOk lz4FiWrapMod_moduleOk rfl rfl ?_ ?_ ?_
  · intro s hs
    have hchk : (lz4FiWrapMod.fns.map Fn.name).all
        (fun nm => !lz4ClosedMod.names.elem nm) = true := by t_kernel_rfl
    exact not_mem_of_elem_false (List.all_eq_true.mp hchk s hs)
  · intro s hs
    change s ∈ (lz4FiWrapMod.externs.map Extern.sig) at hs
    have hchk : (lz4FiWrapMod.externs.map Extern.sig).all
        (fun sg => lz4ClosedMod.sigs.elem sg) = true := by t_kernel_rfl
    exact List.elem_iff.mp (List.all_eq_true.mp hchk s hs)
  · intro e he xs m Q X h
    simp only [lz4FiWrapMod, lz4HostExterns, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact Env.linkUnion_inr (M₁ := lz4TopoMod) (Γ₁ := WasmSandboxEnvAny lz4CoreWm)
        (M₂ := lz4HostMod) (Γ₂ := lz4HostEnv) (List.mem_of_getElem? (i := 0) rfl) h
    · exact Env.linkUnion_inr (M₁ := lz4TopoMod) (Γ₁ := WasmSandboxEnvAny lz4CoreWm)
        (M₂ := lz4HostMod) (Γ₂ := lz4HostEnv) (List.mem_of_getElem? (i := 1) rfl) h
    · exact Env.linkUnion_inr (M₁ := lz4TopoMod) (Γ₁ := WasmSandboxEnvAny lz4CoreWm)
        (M₂ := lz4HostMod) (Γ₂ := lz4HostEnv) (List.mem_of_getElem? (i := 2) rfl) h
    · exact Env.linkUnion_inr (M₁ := lz4TopoMod) (Γ₁ := WasmSandboxEnvAny lz4CoreWm)
        (M₂ := lz4HostMod) (Γ₂ := lz4HostEnv) (List.mem_of_getElem? (i := 3) rfl) h
    · exact Env.linkUnion_inr (M₁ := lz4TopoMod) (Γ₁ := WasmSandboxEnvAny lz4CoreWm)
        (M₂ := lz4HostMod) (Γ₂ := lz4HostEnv) (List.mem_of_getElem? (i := 4) rfl) h

private theorem lz4FiSpec_base0 (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    lz4FiSpec (canonArgs bs1.length bs2.length n)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
      (fun r m' => lz4FiPost bs1 bs2 n r.1 m') (fun _ _ _ _ => False) := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  refine ⟨bs1, bs2, emp, rfl, rfl, rfl, rfl, rfl, by rw [hn]; exact hfit, ?_, ?_⟩
  · rw [hn, Std.ExtHashMap.sep_emp]; exact hm
  · intro r m' hst hm'
    rw [hn, Std.ExtHashMap.sep_emp] at hm'
    exact ⟨hst, hm'⟩

public theorem lz4FiMod_entry_mem : lz4FiFn ∈ lz4FiMod.fns := by
  exact List.mem_append_right _ List.mem_cons_self

public theorem lz4Fi_spec6At :
    Spec6At lz4FiFullEnv lz4FiMod lz4FiFn (fun _ _ _ => True)
      (fun bs1 bs2 n rc m' => lz4FiPost bs1 bs2 n rc m') := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact lz4FiMod_moduleOk.ofModule.wp_mem lz4FiMod_entry_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem lz4FiMod_entry_mem),
      Env.linkUnion_inr (M₁ := lz4ClosedMod) (Γ₁ := lz4ClosedEnv) (M₂ := lz4FiWrapMod)
        (Γ₂ := lz4FiEnv) (List.mem_of_getElem? (i := 0) rfl)
        (lz4FiSpec_base0 bs1 bs2 n hfit)⟩

@[expose] public def lz4Fi_verified6 {P : Prog}
    (hc : FastInterp.compile lz4FiMod = .ok P) : Verified6 :=
  Verified6.ofSpec lz4FiMod_moduleOk rfl lz4FiMod_entry_mem lz4Fi_spec6At hc

public instance lz4FiMod_noStackAlloc : ModuleNoStackAlloc lz4FiMod :=
  ModuleNoStackAlloc.of_opsDet
    (Module.opsDet_of_exprOpsDet (fun _ hf => lz4FiMod_moduleOk.wf_mem hf) (by t_kernel_rfl))

/-- Level-A `detOutcome` soundness at base-0 for `lz4FiMod`: every `lz4_fi` call terminates
and satisfies `lz4FiPost` (`status ∈ {0, 1, 2, 3}` and restored input/workspace separation). -/
public theorem lz4Fi_detOutcome_post (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome lz4FiMod lz4FiFn
      (canonArgs bs1.length bs2.length n) ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
    lz4FiPost bs1 bs2 n out.1.1 out.2 ∧
      ∃ fuel, interpFn lz4FiMod fuel lz4FiFn
        (canonArgs bs1.length bs2.length n) ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) =
        .ok out.1 out.2 :=
  detOutcome_spec (Q := fun r m' => lz4FiPost bs1 bs2 n r.1 m')
    lz4FiMod_moduleOk rfl lz4FiMod_entry_mem
    (Env.linkUnion_inr (M₁ := lz4ClosedMod) (Γ₁ := lz4ClosedEnv) (M₂ := lz4FiWrapMod)
      (Γ₂ := lz4FiEnv) (List.mem_of_getElem? (i := 0) rfl)
      (lz4FiSpec_base0 bs1 bs2 n hfit))

/-- Fused `Pack64` execution corollary (`<= std3`): `runFastInterpPackedWith` on
`(lz4Fi_verified6 hc).fuse` terminates safely, preserves base-0 input/workspace memory,
and guarantees `rc >>> 32 ∈ {0, 1, 2, 3}`. -/
public theorem lz4Fi_packed_sound {α : Type} {P : Prog}
    (hc : FastInterp.compile lz4FiMod = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hfit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    let V := lz4Fi_verified6 hc
    let pp := V.pack64
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpPackedWith V pp bs1 bs2 n trivial hfit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      MemRefines mem' m' ∧
      lz4FiPost bs1.data.toList bs2.data.toList n rc.toBitVec m' :=
  runFastInterpPackedWith_sound (lz4Fi_verified6 hc) (lz4Fi_verified6 hc).pack64
    bs1 bs2 n trivial hfit k

end LeanQbe.T.Examples.WasmShowcase
