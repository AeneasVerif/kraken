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
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Rules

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

private theorem wasmFnSpec_cast {hasMem : Bool} {ft : WFuncTy} {i : Nat}
    (hft : ft = ⟨[.i32, .i32, .i32, .i32], [.i32]⟩)
    (ha : [i64, i64, i32, i32, i32, i32] = wasmAbiParams ft)
    (hb : [i32, i64, i32] = wasmAbiResults ft)
    {xs : Tup Val [i64, i64, i32, i32, i32, i32]} {m : Mem 64}
    {Q : Post [i32, i64, i32]} {X : XPost}
    (hsp : WasmFnSpec hasMem ⟨[.i32, .i32, .i32, .i32], [.i32]⟩ i xs m Q X) :
    WasmFnSpec hasMem ft i (ha ▸ xs) m (hb ▸ Q) X := by
  subst hft; cases ha; cases hb; exact hsp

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
  refine ⟨WasmPost true vmCtx memBase memLen memCap fuel [.i32] R, X, ?_, ?_, fun _ _ _ _ h => h⟩
  · refine hExt _ m _ X ⟨fuel.toNat, wf, hwfMem, ?_⟩
    have ha : [i64, i64, i32, i32, i32, i32] =
        wasmAbiParams ((lz4CoreWm.types[wf.typeIdx]?).getD {}) := by
      rw [hft]; rfl
    have hb : [i32, i64, i32] =
        wasmAbiResults ((lz4CoreWm.types[wf.typeIdx]?).getD {}) := by
      rw [hft]; rfl
    refine ⟨ha, hb, hname.symm, ?_⟩
    have hftEq : (lz4CoreWm.types[wf.typeIdx]?).getD {} =
        ⟨[.i32, .i32, .i32, .i32], [.i32]⟩ := hft
    exact wasmFnSpec_cast hftEq ha hb
      ⟨Nat.le_refl _, memBase, memLen, memCap, R, hm, fun _ _ x => x⟩
  · rintro ⟨st, _rf, res, ⟨⟩⟩ m' ⟨hst, _, memLen', hlen', hm'⟩
    t_wp_unfold
    exact hQ _ m' (lz4_pack_ushr32 st res hst) ⟨memLen', hlen', hm'⟩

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
    t_wp_unfold
    exact hQ _ m' (lz4_pack_ushr32 st res hst) ⟨memLen', hlen', hm'⟩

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

private theorem i8_bytes_le64 : i8.bytes ≤ 2 ^ 64 := by decide
private theorem nat_le64_16 : 16 ≤ 2 ^ 64 := by decide
private theorem nat_le64_24 : 24 ≤ 2 ^ 64 := by decide
private theorem nat_le64_48 : 48 ≤ 2 ^ 64 := by decide
private theorem nat_le64_56 : 56 ≤ 2 ^ 64 := by decide
private theorem nat_le64_64 : 64 ≤ 2 ^ 64 := by decide
private theorem sep_lc {A B C : Mem 64 → Prop} : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem region_pop_cell64 {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h8 : 8 ≤ n) (hfit : n ≤ 2 ^ 64) (hm : (region a n ⋆ R) m) :
    ∃ v : BitVec 64, (cell64 a v ⋆ region (a + 8#64) (n - 8) ⋆ R) m := by
  have heq : n = 8 + (n - 8) := by omega
  have hsp : region a n = (region a 8 ⋆ region (a + 8#64) (n - 8)) := by
    conv => lhs; rw [heq]
    exact region_split (a := a) (n1 := 8) (n2 := n - 8) (by omega)
  rw [hsp, sep_assoc] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨v, hv⟩ := region_to_cell_bits (b := 8) h1
  have hv64 : cell64 a v m1 := hv
  have hm' := sep_iff.mpr ⟨m1, m2, hu, hd, hv64, h2⟩
  rw [← sep_assoc] at hm'
  exact ⟨v, hm'⟩

private theorem store_region_u8 {a : BitVec 64} {n i : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < n) (hfit : n ≤ 2 ^ 64) (hm : (region a n ⋆ R) m) :
    storeOk m i8 (a + BitVec.ofNat 64 i) ∧
      (region a n ⋆ R) (storeMem m i8 (a + BitVec.ofNat 64 i) v) := by
  have heq1 : n = i + (n - i) := by omega
  have heq2 : n - i = 1 + (n - (i + 1)) := by omega
  have hsp1 : region a n = (region a i ⋆ region (a + BitVec.ofNat 64 i) (n - i)) := by
    conv => lhs; rw [heq1]
    exact region_split (a := a) (n1 := i) (n2 := n - i) (by omega)
  have hsp2 : region (a + BitVec.ofNat 64 i) (n - i) =
      (region (a + BitVec.ofNat 64 i) 1 ⋆
        region (a + BitVec.ofNat 64 (i + 1)) (n - (i + 1))) := by
    conv => lhs; rw [heq2]
    rw [region_split (a := a + BitVec.ofNat 64 i) (n1 := 1) (n2 := n - (i + 1)) (by omega),
      BitVec.add_assoc, ← BitVec.ofNat_add]
  have hm2 : (region (a + BitVec.ofNat 64 i) 1 ⋆
      (region a i ⋆ region (a + BitVec.ofNat 64 (i + 1)) (n - (i + 1)) ⋆ R)) m := by
    rw [hsp1, hsp2, sep_assoc, sep_assoc, sep_lc, ← sep_assoc (region a i)] at hm
    exact hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm2
  obtain ⟨v0, hv0⟩ := region_to_cell_bits (b := 1) h1
  have hm3 : (cell (t := i8) (a + BitVec.ofNat 64 i) v0 ⋆
      (region a i ⋆ region (a + BitVec.ofNat 64 (i + 1)) (n - (i + 1)) ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hv0, h2⟩
  obtain ⟨hok, hst⟩ := store_cell (t := i8) v i8_bytes_le64 hm3
  refine ⟨hok, ?_⟩
  have hst' : (region (a + BitVec.ofNat 64 i) 1 ⋆
      (region a i ⋆ region (a + BitVec.ofNat 64 (i + 1)) (n - (i + 1)) ⋆ R))
      (storeMem m i8 (a + BitVec.ofNat 64 i) v) :=
    sep_mono (fun _ hc => cell_to_region (b := 1) hc) hst
  rw [hsp1, hsp2, sep_assoc, sep_assoc, sep_lc, ← sep_assoc (region a i)]
  exact hst'

private theorem lz4Fi_setup_vmctx {po : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hpad : fiAlign64PadNat po.toNat ≤ n) (havail : 64 ≤ n - fiAlign64PadNat po.toNat)
    (hfit : po.toNat + n < 2 ^ 64)
    (hm : (region po n ⋆ R) m) (mc : BitVec 64)
    (hmc : mc.toNat ≤ n - fiAlign64PadNat po.toNat - 64) :
    let w := fiAlign64Bv po
    let mb := w + 64#64
    ∃ v0 v1 v2 : BitVec 64,
      (cell64 w v0 ⋆ cell64 (w + 8#64) v1 ⋆ cell64 (w + 16#64) v2 ⋆
        region mb mc.toNat ⋆
        (region po (fiAlign64PadNat po.toNat) ⋆ region (w + 24#64) 40 ⋆
          region (mb + mc) (n - fiAlign64PadNat po.toNat - 64 - mc.toNat) ⋆ R)) m := by
  intro w mb
  let pad := fiAlign64PadNat po.toNat
  let avail := n - pad
  have hfit_av : avail ≤ 2 ^ 64 := by omega
  have hsp1 := region_align64_split hfit hpad
  rw [hsp1] at hm
  have hsp2 : region w avail = (region w 64 ⋆ region (w + 64#64) (avail - 64)) := by
    have h : avail = 64 + (avail - 64) := by omega
    conv => lhs; rw [h]
    exact region_split (a := w) (n1 := 64) (n2 := avail - 64) (by omega)
  have hm2 : (region w 64 ⋆ (region (w + 64#64) (avail - 64) ⋆
      (region po pad ⋆ R))) m := by
    rw [hsp2] at hm
    exact sep_cast hm (by ac_rfl)
  obtain ⟨v0, hm3⟩ := region_pop_cell64 (a := w) (n := 64) (Nat.le_add_right 8 56) nat_le64_64 hm2
  have hm3' : (region (w + 8#64) 56 ⋆
      (cell64 w v0 ⋆ region (w + 64#64) (avail - 64) ⋆ region po pad ⋆ R)) m :=
    sep_cast hm3 (by ac_rfl)
  obtain ⟨v1, hm4⟩ := region_pop_cell64 (a := w + 8#64) (n := 56)
    (Nat.le_add_right 8 48) nat_le64_56 hm3'
  have h16 : (w + 8#64 + 8#64) = w + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h16] at hm4
  have hm4' : (region (w + 16#64) 48 ⋆
      (cell64 w v0 ⋆ cell64 (w + 8#64) v1 ⋆ region (w + 64#64) (avail - 64) ⋆
        region po pad ⋆ R)) m :=
    sep_cast hm4 (by ac_rfl)
  obtain ⟨v2, hm5⟩ := region_pop_cell64 (a := w + 16#64) (n := 48)
    (Nat.le_add_right 8 40) nat_le64_48 hm4'
  have h24 : (w + 16#64 + 8#64) = w + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [h24, show (48 - 8 : Nat) = 40 from rfl] at hm5
  have hsp3 : region mb (avail - 64) =
      (region mb mc.toNat ⋆ region (mb + mc) (avail - 64 - mc.toNat)) := by
    have h : avail - 64 = mc.toNat + (avail - 64 - mc.toNat) := by omega
    conv => lhs; rw [h]
    rw [region_split (a := mb) (n1 := mc.toNat) (n2 := avail - 64 - mc.toNat) (by omega),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hm6 : (region (w + 64#64) (avail - 64) ⋆
      (cell64 w v0 ⋆ cell64 (w + 8#64) v1 ⋆ cell64 (w + 16#64) v2 ⋆
        region po pad ⋆ region (w + 24#64) 40 ⋆ R)) m :=
    sep_cast hm5 (by ac_rfl)
  dsimp only [mb] at hsp3
  rw [hsp3] at hm6
  exact ⟨v0, v1, v2, sep_cast hm6 (by dsimp only [mb, pad, avail]; ac_rfl)⟩

private theorem lz4Fi_restore_region {po : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hpad : fiAlign64PadNat po.toNat ≤ n) (havail : 64 ≤ n - fiAlign64PadNat po.toNat)
    (hfit : po.toNat + n < 2 ^ 64) (mc ml' : BitVec 64)
    (hmc : mc.toNat ≤ n - fiAlign64PadNat po.toNat - 64)
    (hwm : WasmMemInv true (fiAlign64Bv po) (fiAlign64Bv po + 64#64) ml' mc
      (region po (fiAlign64PadNat po.toNat) ⋆ region (fiAlign64Bv po + 24#64) 40 ⋆
        region (fiAlign64Bv po + 64#64 + mc) (n - fiAlign64PadNat po.toNat - 64 - mc.toNat) ⋆ R)
      m) :
    (region po n ⋆ R) m := by
  let w := fiAlign64Bv po
  let pad := fiAlign64PadNat po.toNat
  let avail := n - pad
  obtain ⟨_, hsep⟩ := hwm
  change (cell64 w (w + 64#64) ⋆ cell64 (w + 8#64) ml' ⋆ cell64 (w + 16#64) mc ⋆
      region (w + 64#64) mc.toNat ⋆
      (region po pad ⋆ region (w + 24#64) 40 ⋆
        region (w + 64#64 + mc) (avail - 64 - mc.toNat) ⋆ R)) m at hsep
  have hfit_av : avail ≤ 2 ^ 64 := by omega
  have hcell_reg : ∀ {a v : BitVec 64} {m0 : Mem 64}, cell64 a v m0 → region a 8 m0 :=
    fun hc => cell_to_region (b := 8) hc
  have hsep0 : (cell64 w (w + 64#64) ⋆ (cell64 (w + 8#64) ml' ⋆ cell64 (w + 16#64) mc ⋆
      region (w + 64#64) mc.toNat ⋆ region po pad ⋆ region (w + 24#64) 40 ⋆
      region (w + 64#64 + mc) (avail - 64 - mc.toNat) ⋆ R)) m :=
    sep_cast hsep (by ac_rfl)
  have h0 := sep_mono (P' := region w 8) (fun _ (hc : cell64 w (w + 64#64) _) => hcell_reg hc) hsep0
  have h0' : (cell64 (w + 8#64) ml' ⋆ (region w 8 ⋆ cell64 (w + 16#64) mc ⋆
      region (w + 64#64) mc.toNat ⋆ region po pad ⋆ region (w + 24#64) 40 ⋆
      region (w + 64#64 + mc) (avail - 64 - mc.toNat) ⋆ R)) m :=
    sep_cast h0 (by ac_rfl)
  have h1 := sep_mono (P' := region (w + 8#64) 8)
    (fun _ (hc : cell64 (w + 8#64) ml' _) => hcell_reg hc) h0'
  have h1' : (cell64 (w + 16#64) mc ⋆ (region w 8 ⋆ region (w + 8#64) 8 ⋆
      region (w + 64#64) mc.toNat ⋆ region po pad ⋆ region (w + 24#64) 40 ⋆
      region (w + 64#64 + mc) (avail - 64 - mc.toNat) ⋆ R)) m :=
    sep_cast h1 (by ac_rfl)
  have h2 := sep_mono (P' := region (w + 16#64) 8)
    (fun _ (hc : cell64 (w + 16#64) mc _) => hcell_reg hc) h1'
  have hsep1 : ((region w 8 ⋆ region (w + 8#64) 8 ⋆ region (w + 16#64) 8 ⋆ region (w + 24#64) 40) ⋆
      (region (w + 64#64) mc.toNat ⋆
        region (w + 64#64 + mc) (avail - 64 - mc.toNat)) ⋆
      region po pad ⋆ R) m :=
    sep_cast h2 (by ac_rfl)
  have hw64 : (region w 8 ⋆ region (w + 8#64) 8 ⋆ region (w + 16#64) 8 ⋆
      region (w + 24#64) 40) = region w 64 := by
    rw [region_merge_eq (n1 := 8) (n2 := 8) (n := 16) rfl nat_le64_16,
      show w + 16#64 = w + BitVec.ofNat 64 16 from rfl,
      region_merge_eq (n1 := 16) (n2 := 8) (n := 24) rfl nat_le64_24,
      show w + 24#64 = w + BitVec.ofNat 64 24 from rfl,
      region_merge_eq (n1 := 24) (n2 := 40) (n := 64) rfl nat_le64_64]
  have hmavail : (region (w + 64#64) mc.toNat ⋆
      region (w + 64#64 + mc) (avail - 64 - mc.toNat)) = region (w + 64#64) (avail - 64) := by
    have hmc' : mc = BitVec.ofNat 64 mc.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    conv => lhs; rhs; arg 1; rw [hmc']
    exact region_merge_eq (n1 := mc.toNat) (n2 := avail - 64 - mc.toNat) (n := avail - 64)
      (by omega) (by omega)
  rw [hw64, hmavail] at hsep1
  have hw_all : (region w 64 ⋆ region (w + 64#64) (avail - 64)) = region w avail :=
    region_merge_eq (n1 := 64) (n2 := avail - 64) (n := avail) (by omega) hfit_av
  have hsep2 : ((region po pad ⋆ region w avail) ⋆ R) m := by
    have ht : ((region w 64 ⋆ region (w + 64#64) (avail - 64)) ⋆ region po pad ⋆ R) m :=
      sep_cast hsep1 (by ac_rfl)
    rw [hw_all] at ht
    exact sep_cast ht (by ac_rfl)
  rw [← region_align64_split hfit hpad] at hsep2
  exact hsep2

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

private theorem lz4Fi_copy_step {bs1 bs2 : List UInt8} {R : Mem 64 → Prop}
    {po0 w mb mc plen cpy n i : BitVec 64} {m' : Mem 64}
    {J : BitVec 64 → Mem 64 → Prop}
    {ih : ∀ i' m'', plen.toNat - i'.toNat < plen.toNat - i.toNat →
      i'.toNat ≤ plen.toNat ∧ WasmMemInv true w mb mc mc
        (region po0 (fiAlign64PadNat po0.toNat) ⋆ region (w + 24#64) 40 ⋆
          region (mb + mc) (n.toNat - fiAlign64PadNat po0.toNat - 64 - mc.toNat) ⋆
          (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆ R)) m'' →
      J i' m''}
    (h48 : 48 ≤ bs1.length) (hplen_nat : plen.toNat = bs1.length - 48)
    (hpo_nat : po0.toNat = bs1.length + bs2.length)
    (hmc_le : mc.toNat ≤ n.toNat - fiAlign64PadNat po0.toNat - 64)
    (hcpy_le : cpy.toNat ≤ mc.toNat) (hplen_rem : plen.toNat ≤ mc.toNat - cpy.toNat)
    (hm'_inv : WasmMemInv true w mb mc mc
      (region po0 (fiAlign64PadNat po0.toNat) ⋆ region (w + 24#64) 40 ⋆
        region (mb + mc) (n.toNat - fiAlign64PadNat po0.toNat - 64 - mc.toNat) ⋆
        (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆ R)) m')
    (hcont : BitVec.ule plen i = false) :
    ∃ v, loadVal m' i8 ((0#64 : BitVec 64) + 48#64 + i) = some v ∧
      storeOk m' i8 (mb + cpy + i) ∧
      J (i + 1#64) (storeMem m' i8 (mb + cpy + i) v) := by
  let FrameRest := region po0 (fiAlign64PadNat po0.toNat) ⋆ region (w + 24#64) 40 ⋆
    region (mb + mc) (n.toNat - fiAlign64PadNat po0.toNat - 64 - mc.toNat) ⋆
    (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆ R)
  have hi_lt : i.toNat < plen.toNat := by
    rw [BitVec.ule, decide_eq_false_iff_not] at hcont
    change ¬ plen.toNat ≤ i.toNat at hcont; omega
  have hlt_bs1 : 48 + i.toNat < bs1.length := by omega
  have hda_lt : cpy.toNat + i.toNat < mc.toNat := by omega
  have hm'_bs1 : (bytes 0#64 bs1 ⋆ (cell64 w mb ⋆ cell64 (w + 8#64) mc ⋆
      cell64 (w + 16#64) mc ⋆ region mb mc.toNat ⋆
      region po0 (fiAlign64PadNat po0.toNat) ⋆ region (w + 24#64) 40 ⋆
      region (mb + mc) (n.toNat - fiAlign64PadNat po0.toNat - 64 - mc.toNat) ⋆
      bytes (fiPtr2 bs1.length) bs2 ⋆ R)) m' :=
    sep_cast hm'_inv.2 (by ac_rfl)
  have hsa : ((0#64 : BitVec 64) + 48#64 + i) =
      (0#64 : BitVec 64) + BitVec.ofNat 64 (48 + i.toNat) := by
    rw [BitVec.zero_add, BitVec.zero_add, BitVec.ofNat_add, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hb_load : loadVal m' i8 ((0#64 : BitVec 64) + 48#64 + i) =
      some (BitVec.ofNat 8 bs1[48 + i.toNat].toNat) := by
    rw [hsa]; exact loadu8_At hlt_bs1 (by omega) hm'_bs1
  have hda : (mb + cpy + i) = mb + BitVec.ofNat 64 (cpy.toNat + i.toNat) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_eq]
  have hm'_mb : (region mb mc.toNat ⋆ (cell64 w mb ⋆ cell64 (w + 8#64) mc ⋆
      cell64 (w + 16#64) mc ⋆ FrameRest)) m' :=
    sep_cast hm'_inv.2 (by dsimp only [FrameRest]; ac_rfl)
  obtain ⟨hok_st, hm''_mb⟩ := store_region_u8 (BitVec.ofNat 8 bs1[48 + i.toNat].toNat)
    hda_lt (by omega) hm'_mb
  rw [← hda] at hok_st hm''_mb
  have hm''_inv : WasmMemInv true w mb mc mc FrameRest
      (storeMem m' i8 (mb + cpy + i) (BitVec.ofNat 8 bs1[48 + i.toNat].toNat)) :=
    ⟨hm'_inv.1, sep_cast hm''_mb (by ac_rfl)⟩
  have hi1_eq : (i + 1#64).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hi1_le : (i + 1#64).toNat ≤ plen.toNat := by rw [hi1_eq]; omega
  have hdec : plen.toNat - (i + 1#64).toNat < plen.toNat - i.toNat := by
    rw [hi1_eq]; omega
  exact ⟨_, hb_load, hok_st, ih (i + 1#64) _ hdec ⟨hi1_le, hm''_inv⟩⟩

private theorem lz4_fi_wp (Γ : Env)
    (hExt : ∀ fnName as,
      (fnName, as, [i64]) ∈ lz4HostExterns.map Extern.sig →
      ∀ xs m Q X,
        lz4SfiPackSpec as xs m Q X →
        Γ fnName as [i64] xs m Q X) :
    ∀ xs m Q X, lz4FiSpec xs m Q X → Func.wp Γ lz4FiFn.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X
    ⟨bs1, bs2, R, rfl, rfl, rfl, rfl, rfl, hfit, hm, hQ⟩
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpo_nat : (fiPtrOut bs1.length bs2.length).toNat = bs1.length + bs2.length := by
    unfold fiPtrOut; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpo_fit : (fiPtrOut bs1.length bs2.length).toNat + n.toNat < 2 ^ 64 := by
    rw [hpo_nat]; exact hfit
  have h3_ushr : (0x300000000#64 : BitVec 64) >>> 32 = 3#64 := rfl
  have hEarly : Q (0x300000000#64, ()) m :=
    hQ 0x300000000#64 m (Or.inr (Or.inr (Or.inr h3_ushr))) hm
  dsimp only [Func.wp, lz4FiFn]; t_wp_unfold
  refine ⟨fun _ => hEarly, fun h48 => ?_⟩
  have h48' : 48 ≤ bs1.length := by
    change BitVec.ult (BitVec.ofNat 64 bs1.length) 48#64 = false at h48
    rw [BitVec.ult, decide_eq_false_iff_not, hlen1,
      show (48#64 : BitVec 64).toNat = 48 from rfl] at h48
    omega
  have hw_eq :
      (fiPtrOut bs1.length bs2.length + (63 : BitVec 64)) &&& (-64 : BitVec 64) =
      fiAlign64Bv (fiPtrOut bs1.length bs2.length) := rfl
  refine ⟨fun _ => hEarly, fun _ => ?_⟩
  refine ⟨fun _ => hEarly, fun hbadpad => ?_⟩
  have hle_pad :
      (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
        fiPtrOut bs1.length bs2.length).toNat ≤ n.toNat := by
    rw [hw_eq] at hbadpad
    change BitVec.ult n (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
      fiPtrOut bs1.length bs2.length) = false at hbadpad
    rw [BitVec.ult, decide_eq_false_iff_not] at hbadpad
    omega
  have hpad := (fiAlign64Bv_sub_le_iff hpo_fit).mp hle_pad
  have havail_eq :
      (n - (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
        fiPtrOut bs1.length bs2.length)).toNat =
      n.toNat - fiAlign64PadNat (fiPtrOut bs1.length bs2.length).toNat := by
    rw [bv64_sub_pad_of_le hpo_fit hle_pad, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := n.isLt; omega)]
  refine ⟨fun _ => hEarly, fun hsmall => ?_⟩
  have havail_ge : 65600 ≤ n.toNat - fiAlign64PadNat (fiPtrOut bs1.length bs2.length).toNat := by
    rw [hw_eq] at hsmall
    change BitVec.ult (n - (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
      fiPtrOut bs1.length bs2.length)) 65600#64 = false at hsmall
    rw [BitVec.ult, decide_eq_false_iff_not, havail_eq,
      show (65600#64 : BitVec 64).toNat = 65600 from rfl] at hsmall
    omega
  have havail64 : 64 ≤ n.toNat - fiAlign64PadNat (fiPtrOut bs1.length bs2.length).toNat := by
    omega
  let po0 := fiPtrOut bs1.length bs2.length
  let w := fiAlign64Bv po0
  let pad := fiAlign64PadNat po0.toNat
  let mb := w + 64#64
  let mc0 := n - (w - po0) - 64#64
  let mc := if BitVec.ult 0x10000000#64 mc0 then 0x10000000#64 else mc0
  have havail_bv : (n - (w - po0)).toNat = n.toNat - pad := havail_eq
  have hmc0_nat : mc0.toNat = n.toNat - pad - 64 := by
    have h64 : (64#64 : BitVec 64) ≤ n - (w - po0) :=
      BitVec.le_def.mpr (by rw [havail_bv]; exact havail64)
    dsimp only [mc0]
    rw [BitVec.toNat_sub_of_le h64, havail_bv]; rfl
  have hmc_le : mc.toNat ≤ n.toNat - pad - 64 := by
    dsimp only [mc]; split
    · rename_i hlt
      rw [BitVec.ult, decide_eq_true_eq] at hlt
      rw [← hmc0_nat]; omega
    · omega
  have hm_po : (region po0 n.toNat ⋆ (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨v0, v1, v2, hm_setup⟩ :=
    lz4Fi_setup_vmctx hpad havail64 hpo_fit hm_po mc hmc_le
  let FrameRest : Mem 64 → Prop :=
    region po0 pad ⋆ region (w + 24#64) 40 ⋆
      region (mb + mc) (n.toNat - pad - 64 - mc.toNat) ⋆
      (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆ R)
  have hm_setup' :
      (cell64 w v0 ⋆ (cell64 (w + 8#64) v1 ⋆ cell64 (w + 16#64) v2 ⋆
        region mb mc.toNat ⋆ FrameRest)) m :=
    sep_cast hm_setup (by dsimp only [FrameRest, w, pad, mb, po0]; ac_rfl)
  obtain ⟨hok1, hm1⟩ := store_cell64 mb hm_setup'
  let m1 := storeMem m i64 w mb
  have hm1' :
      (cell64 (w + 8#64) v1 ⋆ (cell64 w mb ⋆ cell64 (w + 16#64) v2 ⋆
        region mb mc.toNat ⋆ FrameRest)) m1 :=
    sep_cast hm1 (by ac_rfl)
  obtain ⟨hok2, hm2⟩ := store_cell64 mc hm1'
  let m2 := storeMem m1 i64 (w + 8#64) mc
  have hm2_cast :
      (cell64 (w + 16#64) v2 ⋆ (cell64 w mb ⋆ cell64 (w + 8#64) mc ⋆
        region mb mc.toNat ⋆ FrameRest)) m2 :=
    sep_cast hm2 (by ac_rfl)
  obtain ⟨hok3, hm3⟩ := store_cell64 mc hm2_cast
  let m3 := storeMem m2 i64 (w + 16#64) mc
  have hm2' :
      (cell64 (w + 16#64) mc ⋆ (cell64 w mb ⋆ cell64 (w + 8#64) mc ⋆
        region mb mc.toNat ⋆ FrameRest)) m3 := hm3
  rw [show (po0 + (63 : BitVec 64) &&& (-64 : BitVec 64)) = w from hw_eq]
  refine ⟨hok1, hok2, hok3, ?_⟩
  have hm_inv3 : WasmMemInv true w mb mc mc FrameRest m3 :=
    ⟨Nat.le_refl _, sep_cast hm2' (by ac_rfl)⟩
  have hm3_bs1 : (bytes 0#64 bs1 ⋆ (cell64 w mb ⋆ cell64 (w + 8#64) mc ⋆
      cell64 (w + 16#64) mc ⋆ region mb mc.toNat ⋆
      region po0 pad ⋆ region (w + 24#64) 40 ⋆
      region (mb + mc) (n.toNat - pad - 64 - mc.toNat) ⋆
      bytes (fiPtr2 bs1.length) bs2 ⋆ R)) m3 :=
    sep_cast hm2' (by dsimp only [FrameRest]; ac_rfl)
  have hl0 := loadVal_bytes_u64_zero_readU64LE (by omega) (by omega) hm3_bs1
  have hl8 := loadVal_bytes_u64_readU64LE (off := 8) (by omega) (by omega) hm3_bs1
  have hl16 := loadVal_bytes_u64_readU64LE (off := 16) (by omega) (by omega) hm3_bs1
  have hl24 := loadVal_bytes_u64_readU64LE (off := 24) (by omega) (by omega) hm3_bs1
  have hl32 := loadVal_bytes_u64_readU64LE (off := 32) (by omega) (by omega) hm3_bs1
  have hl40 := loadVal_bytes_u64_readU64LE (off := 40) (by omega) (by omega) hm3_bs1
  refine ⟨_, hl0, _, hl8, _, hl16, _, hl24, _, hl32, _, hl40, ?_⟩
  have hAfter : ∀ m' ml' (r : BitVec 64),
      (r >>> 32 = 0#64 ∨ r >>> 32 = 1#64 ∨ r >>> 32 = 2#64 ∨ r >>> 32 = 3#64) →
      WasmMemInv true w mb ml' mc FrameRest m' → Q (r, ()) m' := by
    intro m' ml' r hr hwm
    have hwm' : WasmMemInv true (fiAlign64Bv po0) (fiAlign64Bv po0 + 64#64) ml' mc
        (region po0 (fiAlign64PadNat po0.toNat) ⋆ region (fiAlign64Bv po0 + 24#64) 40 ⋆
          region (fiAlign64Bv po0 + 64#64 + mc)
            (n.toNat - fiAlign64PadNat po0.toNat - 64 - mc.toNat) ⋆
          (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆ R)) m' := by
      obtain ⟨hl, hs⟩ := hwm
      exact ⟨hl, sep_cast hs (by dsimp only [FrameRest, w, pad, mb])⟩
    have hres := lz4Fi_restore_region hpad havail64 hpo_fit mc ml' hmc_le hwm'
    exact hQ r m' hr (sep_cast hres (by ac_rfl))
  have hTrap3 : Q (0x300000000#64, ()) m3 :=
    hAfter m3 mc 0x300000000#64 (Or.inr (Or.inr (Or.inr h3_ushr))) hm_inv3
  refine ⟨fun _ => hTrap3, fun hpbig => ?_⟩
  have h48_bv : (48#64 : BitVec 64) ≤ BitVec.ofNat 64 bs1.length :=
    BitVec.le_def.mpr (by rw [hlen1]; exact h48')
  have hplen_nat : (BitVec.ofNat 64 bs1.length - 48#64).toNat = bs1.length - 48 := by
    rw [BitVec.toNat_sub_of_le h48_bv, hlen1]; rfl
  let plen := BitVec.ofNat 64 bs1.length - 48#64
  have hplen_le : plen.toNat ≤ 0x10000000 := by
    change BitVec.ult 0x10000000#64 plen = false at hpbig
    rw [BitVec.ult, decide_eq_false_iff_not] at hpbig
    change ¬ 0x10000000 < plen.toNat at hpbig
    omega
  refine ⟨fun _ => hTrap3, fun hcpy1 => ?_⟩
  let cpy0 := readU64LE bs1 40
  let cpy := if cpy0 = 0#64 then 65536#64 else cpy0
  have hcpy_le : cpy.toNat ≤ mc.toNat := by
    change BitVec.ult mc cpy = false at hcpy1
    rw [BitVec.ult, decide_eq_false_iff_not] at hcpy1
    omega
  refine ⟨fun _ => hTrap3, fun hcpy2 => ?_⟩
  have hcpy_le_bv : cpy ≤ mc := BitVec.le_def.mpr hcpy_le
  have hplen_rem : plen.toNat ≤ mc.toNat - cpy.toNat := by
    change BitVec.ult (mc - cpy) plen = false at hcpy2
    rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub_of_le hcpy_le_bv] at hcpy2
    omega
  let op := readU64LE bs1 0
  let fuel := readU64LE bs1 8
  let src0 := readU64LE bs1 16
  let dst0 := readU64LE bs1 24
  let dcap0 := readU64LE bs1 32
  let src := if src0 = 0#64 then 65536#64 else src0
  let dst := if dst0 = 0#64 then 196608#64 else dst0
  let defcap := if op = 4#64 then 200000#64 else 70000#64
  let dcap := if dcap0 = 0#64 then defcap else dcap0
  refine wp_while_state1 (fun i : BitVec 64 => i) (fun i => plen.toNat - i.toNat)
    (fun i m' => i.toNat ≤ plen.toNat ∧ WasmMemInv true w mb mc mc FrameRest m')
    (fun J hJ => by t_wp_unfold; exact hJ 0#64 m3 ⟨Nat.zero_le _, hm_inv3⟩)
    (fun J i m' ⟨hi_le, hm'_inv⟩ ih => ?_)
  dsimp only [Blocks.get_here]; t_wp_unfold
  refine ⟨fun hdone => ?_, fun hcont => ?_⟩
  · have hTrapM' : Q (0x300000000#64, ()) m' :=
      hAfter m' mc 0x300000000#64 (Or.inr (Or.inr (Or.inr h3_ushr))) hm'_inv
    let Qcall : Post [i64] := fun r m'' =>
      (r.1 >>> 32 = 0#64 ∨ r.1 >>> 32 = 1#64 ∨ r.1 >>> 32 = 2#64) ∧
      ∃ ml', mc.toNat ≤ ml'.toNat ∧ WasmMemInv true w mb ml' mc FrameRest m''
    have hPack6 : ∀ {a0 a1 a2 a3 : BitVec 32}, lz4SfiPackSpec [i64, i64, i32, i32, i32, i32]
        (w, fuel, a0, a1, a2, a3, ()) m' Qcall X :=
      ⟨mb, mc, mc, FrameRest, hm'_inv, fun _ _ hr hm'' => ⟨hr, hm''⟩⟩
    have hPack4 : ∀ {a0 a1 : BitVec 32}, lz4SfiPackSpec [i64, i64, i32, i32]
        (w, fuel, a0, a1, ()) m' Qcall X :=
      ⟨mb, mc, mc, FrameRest, hm'_inv, fun _ _ hr hm'' => ⟨hr, hm''⟩⟩
    refine ⟨fun _ => lz4Fi_call_wp hExt hAfter _ "lz4_sfi_compress"
        (List.mem_of_getElem? (i := 0) rfl) hPack6,
      fun _ => ⟨fun _ => lz4Fi_call_wp hExt hAfter _ "lz4_sfi_decompress"
        (List.mem_of_getElem? (i := 1) rfl) hPack6,
      fun _ => ⟨fun _ => lz4Fi_call_wp hExt hAfter _ "lz4_sfi_decompress_hostile"
        (List.mem_of_getElem? (i := 2) rfl) hPack6,
      fun _ => ⟨fun _ => lz4Fi_call_wp hExt hAfter _ "lz4_sfi_crc32"
        (List.mem_of_getElem? (i := 3) rfl) hPack4,
      fun _ => ⟨fun _ => lz4Fi_call_wp hExt hAfter _ "lz4_sfi_roundtrip"
        (List.mem_of_getElem? (i := 4) rfl) hPack6,
      fun _ => hTrapM'⟩⟩⟩⟩⟩
  · exact lz4Fi_copy_step (po0 := po0) (w := w) (mb := mb) (mc := mc) (plen := plen) (cpy := cpy)
      (n := n) (ih := ih) h48' hplen_nat hpo_nat hmc_le hcpy_le hplen_rem hm'_inv hcont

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
    let V := (lz4Fi_verified6 hc).fuse
    let pp := V.pack64
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpPackedWith V pp bs1 bs2 n trivial hfit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      MemRefines mem' m' ∧
      lz4FiPost bs1.data.toList bs2.data.toList n rc.toBitVec m' :=
  runFastInterpPackedWith_sound (lz4Fi_verified6 hc).fuse (lz4Fi_verified6 hc).fuse.pack64
    bs1 bs2 n trivial hfit k

end LeanQbe.T.Examples.WasmShowcase
