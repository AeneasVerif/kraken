/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Notation
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.Wasm.BinaryProv
public import LeanQbe.T.Examples.Cec.IndInv.Model
public import LeanQbe.T.Examples.Cec.IndInv.Link
public import LeanQbe.T.Examples.Cec.IndInv.WasmPdr.WasmBytes
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.IndInv.Src.Module
import LeanQbe.T.Examples.Cec.IndInv.Spec.Core
import LeanQbe.T.Examples.Cec.IndInv.Proofs.Full
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Proofs.Full
import LeanQbe.T.Examples.Bitblast.Src.Split
import LeanQbe.T.Examples.Cec.Src.Module

/-!
# Paradigm-C Self-Certifying Wasm-SFI IC3/PDR Unbounded Model Checker (`WasmPdr.Bridge`)

Composes the kernel-verified `35`-function Wasm-SFI C++20 IC3/PDR guest (`pdrWasmMod`,
`ModuleOk` FREE from `LeanQbe.T.Wasm.BinaryProv`, `0` solver WP LOC) with the closed
`547`-function verified C0 inductive-invariant checker (`aigIndInvLinkedMod`) into:

1. **`aigPdrLinkedMod` (`583` fns, `0` externs, `0` exits) & `aiger_pdr_prove_safe`:**
   Single zero-hint self-certifying unbounded safety entrypoint. Given ONLY raw AIGER 1.9 bytes
   (no human-supplied invariant!), carves a 64-byte-aligned 1 MiB Wasm-SFI sandbox inside the
   workspace, copies the circuit unidirectionally into guest linear memory, invokes the untrusted
   lowered Wasm-SFI IC3/PDR solver `pdr_wasm_solve` to synthesize a candidate `INV1` invariant,
   and passes the untouched host circuit + candidate `INV1` bytes to verified
   `aiger_indinv_check_bytes`. Whenever `aiger_pdr_prove_safe` returns `20`, Lean proves
   unbounded safety `∀ k : Nat, ¬ g.BadReachableAt ci.prop k` (`<= std3`, `0` solver WP LOC).
2. **`pdrWasmFiMod` (`36` fns) & `paradigmC_wasmPdr_certify_sound`:**
   Standalone Wasm-SFI PDR sandbox FastInterp oracle (`pdrWasmSynthesizeInv`) + public
   Paradigm-C certification combinator plugging any Wasm-SFI PDR oracle directly into
   `aigIndInvLinkedMod` (`<= std3`, `0` solver WP LOC).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.IndInv.WasmPdr

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Spec
open LeanQbe.T.Examples.Cec.IndInv.Src.Module
open LeanQbe.T.Examples.Cec.IndInv.Proofs.Full
open LeanQbe.T.Examples.Cec.IndInv.Link

/-! ## 1. Host Wrapper IR, Modules, & Specs -/

@[expose] public section

/-- Wasm linear memory sandbox size (1 MiB = 16 pages) carved from `work_ptr`. -/
def pdrWasmMemBytes : Nat := 1048576

/-- Total Wasm sandbox slice (64-byte aligned `WasmVmCtx` header + 1 MiB linear memory). -/
def pdrWasmSliceBytes : Nat := 1048640

/-- Offset in Wasm linear memory where raw AIGER 1.9 input bytes are copied (`64 KiB`). -/
def pdrWasmAigOff : Nat := 65536

/-- Offset in Wasm linear memory where synthesized `INV1` bytes are written (`128 KiB`). -/
def pdrWasmInvOff : Nat := 131072

/-- Maximum `INV1` byte buffer capacity inside Wasm linear memory (`64 KiB`). -/
def pdrWasmMaxInv : Nat := 65536

/-- Default Wasm-SFI execution fuel passed to `pdr_wasm_solve` (`100M` steps). -/
def pdrWasmDefaultFuel : Nat := 100000000

/-- Unified zero-hint Paradigm-C entrypoint: synthesizes an `INV1` invariant via Wasm-SFI
`pdr_wasm_solve` and certifies it on untouched host AIGER bytes via `aiger_indinv_check_bytes`. -/
def aigerPdrProveSafeFn : Fn :=
  tqbe $aiger_pdr_prove_safe(%aig:l, %alen:l, %cfg:l, %clen:l, %wp:l, %wcap:l) -> l {
    %abig =b cugtl %alen, 65536
    jnz %abig, { ret 0 }, {
      %wp63 =l add %wp, 63
      %w =l and %wp63, -64
      %ovw =b cultl %w, %wp
      jnz %ovw, { ret 0 }, {
        %pad =l sub %w, %wp
        %badpad =b cugtl %pad, %wcap
        jnz %badpad, { ret 0 }, {
          %avail =l sub %wcap, %pad
          %small =b cultl %avail, 1048640
          jnz %small, { ret 0 }, {
            %mb =l add %w, 64
            store l %mb, %w
            %w8 =l add %w, 8
            store l 1048576, %w8
            %w16 =l add %w, 16
            store l 1048576, %w16
            %dst_base =l add %mb, 65536
            loop @cp(%i:l = 0) {
              %done =b cugel %i, %alen
              jnz %done, {
                %alen32 =w trunc %alen
                %st:w, %rf:l, %ilen:w = call $pdr_wasm_solve(
                  %w, 100000000:l, 65536:w, %alen32, 131072:w, 65536:w)
                %okst =b ceqw %st, 0
                jnz %okst, {
                  %short =b cultw %ilen, 16
                  jnz %short, { ret 0 }, {
                    %big =b cugtw %ilen, 65536
                    jnz %big, { ret 0 }, {
                      %ilen64 =l extuw %ilen
                      %inv_ptr =l add %mb, 131072
                      %chk_ptr =l add %mb, 1048576
                      %chk_cap =l sub %avail, 1048640
                      %rc =l call $aiger_indinv_check_bytes(
                        %aig, %alen, %inv_ptr, %ilen64, %chk_ptr, %chk_cap)
                      ret %rc
                    }
                  }
                }, { ret 0 }
              }, {
                %sa =l add %aig, %i
                %b =i8 load %sa
                %da =l add %dst_base, %i
                store i8 %b, %da
                %i1 =l add %i, 1
                continue @cp(%i1)
              }
            }
          }
        }
      }
    }
  }

/-- Standalone base-0 FastInterp wrapper executing only the lowered Wasm-SFI IC3/PDR guest and
returning the synthesized `INV1` byte length (`0` on failure/CEX/trap; bytes reside at
`((wp + 63) & ~63) + 64 + 131072`). -/
def pdrWasmFiFn : Fn :=
  tqbe $pdr_wasm_fi(%aig:l, %alen:l, %cfg:l, %clen:l, %wp:l, %wcap:l) -> l {
    %abig =b cugtl %alen, 65536
    jnz %abig, { ret 0 }, {
      %wp63 =l add %wp, 63
      %w =l and %wp63, -64
      %ovw =b cultl %w, %wp
      jnz %ovw, { ret 0 }, {
        %pad =l sub %w, %wp
        %badpad =b cugtl %pad, %wcap
        jnz %badpad, { ret 0 }, {
          %avail =l sub %wcap, %pad
          %small =b cultl %avail, 1048640
          jnz %small, { ret 0 }, {
            %mb =l add %w, 64
            store l %mb, %w
            %w8 =l add %w, 8
            store l 1048576, %w8
            %w16 =l add %w, 16
            store l 1048576, %w16
            %dst_base =l add %mb, 65536
            loop @cp(%i:l = 0) {
              %done =b cugel %i, %alen
              jnz %done, {
                %alen32 =w trunc %alen
                %st:w, %rf:l, %ilen:w = call $pdr_wasm_solve(
                  %w, 100000000:l, 65536:w, %alen32, 131072:w, 65536:w)
                %okst =b ceqw %st, 0
                jnz %okst, {
                  %short =b cultw %ilen, 16
                  jnz %short, { ret 0 }, {
                    %big =b cugtw %ilen, 65536
                    jnz %big, { ret 0 }, {
                      %ilen64 =l extuw %ilen
                      ret %ilen64
                    }
                  }
                }, { ret 0 }
              }, {
                %sa =l add %aig, %i
                %b =i8 load %sa
                %da =l add %dst_base, %i
                store i8 %b, %da
                %i1 =l add %i, 1
                continue @cp(%i1)
              }
            }
          }
        }
      }
    }
  }

/-- Extern declarations referenced by `aigPdrHostMod`. -/
def aigPdrHostExterns : List Extern :=
  [ ⟨"pdr_wasm_solve", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]⟩,
    ⟨"aiger_indinv_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩ ]

/-- Open `1`-fn host wrapper module for `aiger_pdr_prove_safe`. -/
def aigPdrHostMod : Module where
  fns := [aigerPdrProveSafeFn]
  externs := aigPdrHostExterns
  exits := []

/-- Intermediate `582`-fn module linking verified `aigIndInvLinkedMod` (`547` fns) with lowered
Wasm-SFI PDR guest `pdrWasmMod` (`35` fns). -/
def aigPdrBaseMod : Module :=
  aigIndInvLinkedMod.link pdrWasmMod

/-- Closed `583`-fn Paradigm-C self-certifying unbounded model checker module
(`547` verified checker + `35` Wasm-SFI PDR + `1` host wrapper, `0` externs, `0` exits). -/
def aigPdrLinkedMod : Module :=
  aigPdrBaseMod.link aigPdrHostMod

/-- Open `1`-fn standalone FastInterp wrapper module for `pdr_wasm_fi`. -/
def pdrWasmFiWrapMod : Module where
  fns := [pdrWasmFiFn]
  externs := [⟨"pdr_wasm_solve", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]⟩]
  exits := []

/-- Closed `36`-fn standalone Wasm-SFI PDR sandbox module for `FastInterp` (`35` Wasm + `1` host).
-/
def pdrWasmFiMod : Module :=
  pdrWasmMod.link pdrWasmFiWrapMod

/-- Top-level zero-hint contract for `aiger_pdr_prove_safe`: preserves host AIGER bytes and
restores workspace; returning `20#64` proves Initiation, Consecution, Safety, and unbounded
safety `g.Safe ci.prop` (`∀ k : Nat, ¬ g.BadReachableAt ci.prop k`). -/
def aigerPdrProveSafeSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aigPtr, aigLen, cfgPtr, cfgLen, workPtr, workCap, ()) m Q _ =>
    ∃ (aigBs cfgBs : List UInt8) (R : Mem 64 → Prop),
      aigBs.length = aigLen.toNat ∧
      cfgBs.length = cfgLen.toNat ∧
      aigPtr.toNat + aigBs.length < 2 ^ 64 ∧
      workPtr.toNat + workCap.toNat < 2 ^ 64 ∧
      (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ region workPtr workCap.toNat ⋆ R) m ∧
      ∀ (res : BitVec 64) m',
        (res = indInvAccept64 ∨ res = indInvReject64) →
        (res = indInvAccept64 →
          ∃ (g : Aiger19) (ci : IndInv),
            parseAiger19 aigBs = some g ∧
            ci.prop < g.badLits.size ∧
            IndInvInit g ci ∧ IndInvConsec g ci ∧ IndInvSafety g ci ∧
            g.Safe ci.prop) →
        (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ region workPtr workCap.toNat ⋆ R) m' →
        Q (res, ()) m'

/-- Top-level memory-safety contract for standalone Wasm-SFI PDR wrapper `pdr_wasm_fi`. -/
def pdrWasmFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aigPtr, aigLen, cfgPtr, cfgLen, workPtr, workCap, ()) m Q _ =>
    ∃ (aigBs cfgBs : List UInt8) (R : Mem 64 → Prop),
      aigBs.length = aigLen.toNat ∧
      cfgBs.length = cfgLen.toNat ∧
      aigPtr.toNat + aigBs.length < 2 ^ 64 ∧
      workPtr.toNat + workCap.toNat < 2 ^ 64 ∧
      (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ region workPtr workCap.toNat ⋆ R) m ∧
      ∀ (res : BitVec 64) m',
        res.toNat ≤ pdrWasmMaxInv →
        (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ region workPtr workCap.toNat ⋆ R) m' →
        Q (res, ()) m'

/-- Linked environment for `aigPdrBaseMod` (`aigIndInvLinkedMod` + `pdrWasmMod`). -/
def aigPdrBaseEnv : Env :=
  Env.linkUnion aigIndInvLinkedMod aigIndInvLinkedEnv pdrWasmMod (WasmSandboxEnvAny pdrWasmWm)

/-- Host environment for `aigPdrHostMod` (`aiger_pdr_prove_safe` + its 2 externs). -/
def aigPdrHostEnv : Env
  | "aiger_pdr_prove_safe", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => aigerPdrProveSafeSpec
  | "pdr_wasm_solve", [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32, .bits 32],
      [.bits 32, .bits 64, .bits 32] =>
      WasmSandboxEnvAny pdrWasmWm "pdr_wasm_solve"
        [i64, i64, i32, i32, i32, i32] [i32, i64, i32]
  | "aiger_indinv_check_bytes", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => aigerIndInvCheckBytesSpec
  | _, _, _ => fun _ _ _ _ => False

/-- Closed linked environment for `aigPdrLinkedMod` (`583` fns). -/
def aigPdrLinkedEnv : Env :=
  Env.linkUnion aigPdrBaseMod aigPdrBaseEnv aigPdrHostMod aigPdrHostEnv

/-- Host environment for standalone `pdrWasmFiWrapMod`. -/
def pdrWasmFiEnv : Env
  | "pdr_wasm_fi", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => pdrWasmFiSpec
  | "pdr_wasm_solve", [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32, .bits 32],
      [.bits 32, .bits 64, .bits 32] =>
      WasmSandboxEnvAny pdrWasmWm "pdr_wasm_solve"
        [i64, i64, i32, i32, i32, i32] [i32, i64, i32]
  | _, _, _ => fun _ _ _ _ => False

/-- Closed linked environment for standalone `pdrWasmFiMod` (`36` fns). -/
def pdrWasmFiFullEnv : Env :=
  Env.linkUnion pdrWasmMod (WasmSandboxEnvAny pdrWasmWm) pdrWasmFiWrapMod pdrWasmFiEnv

end

/-! ## 2. Separation-Logic Helpers for Sandbox Carve, Copy, & Restore -/

private theorem pdr_region_pop_cell64 {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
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
  exact ⟨v, sep_cast (sep_iff.mpr ⟨m1, m2, hu, hd, hv64, h2⟩) (by ac_rfl)⟩

private theorem pdr_store_region_u8 {a : BitVec 64} {n i : Nat} (v : BitVec 8)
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
    rw [hsp1, hsp2] at hm
    exact sep_cast hm (by ac_rfl)
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm2
  obtain ⟨v0, hv0⟩ := region_to_cell_bits (b := 1) h1
  have hm3 : (cell (t := i8) (a + BitVec.ofNat 64 i) v0 ⋆
      (region a i ⋆ region (a + BitVec.ofNat 64 (i + 1)) (n - (i + 1)) ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hv0, h2⟩
  obtain ⟨hok, hst⟩ := store_cell (t := i8) v (by decide) hm3
  refine ⟨hok, ?_⟩
  have hst' : (region (a + BitVec.ofNat 64 i) 1 ⋆
      (region a i ⋆ region (a + BitVec.ofNat 64 (i + 1)) (n - (i + 1)) ⋆ R))
      (storeMem m i8 (a + BitVec.ofNat 64 i) v) :=
    sep_mono (fun _ hc => cell_to_region (b := 1) hc) hst
  rw [hsp1, hsp2]
  exact sep_cast hst' (by ac_rfl)

private theorem pdr_setup_vmctx {wp : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hpad : fiAlign64PadNat wp.toNat ≤ n)
    (havail : 1048640 ≤ n - fiAlign64PadNat wp.toNat)
    (hfit : wp.toNat + n < 2 ^ 64)
    (hm : (region wp n ⋆ R) m) :
    let w := fiAlign64Bv wp
    let mb := w + 64#64
    ∃ v0 v1 v2 : BitVec 64,
      (cell64 w v0 ⋆ cell64 (w + 8#64) v1 ⋆ cell64 (w + 16#64) v2 ⋆
        region mb 1048576 ⋆
        (region wp (fiAlign64PadNat wp.toNat) ⋆ region (w + 24#64) 40 ⋆
          region (mb + 1048576#64) (n - fiAlign64PadNat wp.toNat - 1048640) ⋆ R)) m := by
  intro w mb
  let pad := fiAlign64PadNat wp.toNat
  let avail := n - pad
  have hsp1 := region_align64_split hfit hpad
  rw [hsp1] at hm
  have hsp2 : region w avail = (region w 64 ⋆ region (w + 64#64) (avail - 64)) := by
    have h : avail = 64 + (avail - 64) := by omega
    conv => lhs; rw [h]
    exact region_split (a := w) (n1 := 64) (n2 := avail - 64) (by omega)
  have hm2 : (region w 64 ⋆ (region (w + 64#64) (avail - 64) ⋆ (region wp pad ⋆ R))) m := by
    rw [hsp2] at hm; exact sep_cast hm (by ac_rfl)
  obtain ⟨v0, hm3⟩ := pdr_region_pop_cell64 (a := w) (n := 64) (by decide) (by decide) hm2
  have hm3' : (region (w + 8#64) 56 ⋆
      (cell64 w v0 ⋆ region (w + 64#64) (avail - 64) ⋆ region wp pad ⋆ R)) m :=
    sep_cast hm3 (by ac_rfl)
  obtain ⟨v1, hm4⟩ := pdr_region_pop_cell64 (a := w + 8#64) (n := 56) (by decide) (by decide) hm3'
  have h16 : (w + 8#64 + 8#64) = w + 16#64 := by simp only [BitVec.add_assoc]; rfl
  rw [h16] at hm4
  have hm4' : (region (w + 16#64) 48 ⋆
      (cell64 w v0 ⋆ cell64 (w + 8#64) v1 ⋆ region (w + 64#64) (avail - 64) ⋆
        region wp pad ⋆ R)) m := sep_cast hm4 (by ac_rfl)
  obtain ⟨v2, hm5⟩ := pdr_region_pop_cell64 (a := w + 16#64) (n := 48) (by decide) (by decide) hm4'
  have h24 : (w + 16#64 + 8#64) = w + 24#64 := by simp only [BitVec.add_assoc]; rfl
  rw [h24, show (48 - 8 : Nat) = 40 from rfl] at hm5
  have hsp3 : region mb (avail - 64) =
      (region mb 1048576 ⋆ region (mb + 1048576#64) (avail - 1048640)) := by
    have h : avail - 64 = 1048576 + (avail - 1048640) := by omega
    conv => lhs; rw [h]
    exact region_split (a := mb) (n1 := 1048576) (n2 := avail - 1048640) (by omega)
  have hm6 : (region (w + 64#64) (avail - 64) ⋆
      (cell64 w v0 ⋆ cell64 (w + 8#64) v1 ⋆ cell64 (w + 16#64) v2 ⋆
        region wp pad ⋆ region (w + 24#64) 40 ⋆ R)) m := sep_cast hm5 (by ac_rfl)
  dsimp only [mb] at hsp3
  rw [hsp3] at hm6
  exact ⟨v0, v1, v2, sep_cast hm6 (by dsimp only [mb, pad, avail]; ac_rfl)⟩

private theorem pdr_restore_region {wp : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hpad : fiAlign64PadNat wp.toNat ≤ n)
    (havail : 1048640 ≤ n - fiAlign64PadNat wp.toNat)
    (hfit : wp.toNat + n < 2 ^ 64) (ml' : BitVec 64)
    (hwm : WasmMemInv true (fiAlign64Bv wp) (fiAlign64Bv wp + 64#64) ml' 1048576#64
      (region wp (fiAlign64PadNat wp.toNat) ⋆ region (fiAlign64Bv wp + 24#64) 40 ⋆
        region (fiAlign64Bv wp + 64#64 + 1048576#64) (n - fiAlign64PadNat wp.toNat - 1048640) ⋆ R)
      m) :
    (region wp n ⋆ R) m := by
  let w := fiAlign64Bv wp
  let pad := fiAlign64PadNat wp.toNat
  let avail := n - pad
  obtain ⟨_, hsep⟩ := hwm
  change (cell64 w (w + 64#64) ⋆ cell64 (w + 8#64) ml' ⋆ cell64 (w + 16#64) 1048576#64 ⋆
      region (w + 64#64) 1048576 ⋆
      (region wp pad ⋆ region (w + 24#64) 40 ⋆
        region (w + 64#64 + 1048576#64) (avail - 1048640) ⋆ R)) m at hsep
  have hcell_reg : ∀ {a v : BitVec 64} {m0 : Mem 64}, cell64 a v m0 → region a 8 m0 :=
    fun hc => cell_to_region (b := 8) hc
  have hsep0 : (cell64 w (w + 64#64) ⋆ (cell64 (w + 8#64) ml' ⋆ cell64 (w + 16#64) 1048576#64 ⋆
      region (w + 64#64) 1048576 ⋆ region wp pad ⋆ region (w + 24#64) 40 ⋆
      region (w + 64#64 + 1048576#64) (avail - 1048640) ⋆ R)) m :=
    sep_cast hsep (by ac_rfl)
  have h0 := sep_mono (P' := region w 8) (fun _ (hc : cell64 w (w + 64#64) _) => hcell_reg hc) hsep0
  have h0' : (cell64 (w + 8#64) ml' ⋆ (region w 8 ⋆ cell64 (w + 16#64) 1048576#64 ⋆
      region (w + 64#64) 1048576 ⋆ region wp pad ⋆ region (w + 24#64) 40 ⋆
      region (w + 64#64 + 1048576#64) (avail - 1048640) ⋆ R)) m :=
    sep_cast h0 (by ac_rfl)
  have h1 := sep_mono (P' := region (w + 8#64) 8)
    (fun _ (hc : cell64 (w + 8#64) ml' _) => hcell_reg hc) h0'
  have h1' : (cell64 (w + 16#64) 1048576#64 ⋆ (region w 8 ⋆ region (w + 8#64) 8 ⋆
      region (w + 64#64) 1048576 ⋆ region wp pad ⋆ region (w + 24#64) 40 ⋆
      region (w + 64#64 + 1048576#64) (avail - 1048640) ⋆ R)) m :=
    sep_cast h1 (by ac_rfl)
  have h2 := sep_mono (P' := region (w + 16#64) 8)
    (fun _ (hc : cell64 (w + 16#64) 1048576#64 _) => hcell_reg hc) h1'
  have hsep1 : ((region w 8 ⋆ region (w + 8#64) 8 ⋆ region (w + 16#64) 8 ⋆ region (w + 24#64) 40) ⋆
      (region (w + 64#64) 1048576 ⋆ region (w + 64#64 + 1048576#64) (avail - 1048640)) ⋆
      region wp pad ⋆ R) m := sep_cast h2 (by ac_rfl)
  have hw64 : (region w 8 ⋆ region (w + 8#64) 8 ⋆ region (w + 16#64) 8 ⋆
      region (w + 24#64) 40) = region w 64 := by
    rw [show (region w 8 ⋆ region (w + 8#64) 8 ⋆ region (w + 16#64) 8 ⋆ region (w + 24#64) 40) =
      (((region w 8 ⋆ region (w + 8#64) 8) ⋆ region (w + 16#64) 8) ⋆ region (w + 24#64) 40) by
      ac_rfl]
    rw [region_merge_eq (n1 := 8) (n2 := 8) (n := 16) rfl (by decide),
      show w + 16#64 = w + BitVec.ofNat 64 16 from rfl,
      region_merge_eq (n1 := 16) (n2 := 8) (n := 24) rfl (by decide),
      show w + 24#64 = w + BitVec.ofNat 64 24 from rfl,
      region_merge_eq (n1 := 24) (n2 := 40) (n := 64) rfl (by decide)]
  have hmavail : (region (w + 64#64) 1048576 ⋆
      region (w + 64#64 + 1048576#64) (avail - 1048640)) = region (w + 64#64) (avail - 64) :=
    region_merge_of_sum rfl (by omega) (by omega)
  rw [hw64, hmavail] at hsep1
  have hwa : (region w 64 ⋆ region (w + 64#64) (avail - 64)) = region w avail :=
    region_merge_of_sum rfl (by omega) (by omega)
  have hsep2 : ((region wp pad ⋆ (region w 64 ⋆ region (w + 64#64) (avail - 64))) ⋆ R) m :=
    sep_cast hsep1 (by ac_rfl)
  rw [hwa, ← region_align64_split hfit hpad] at hsep2
  exact hsep2

private theorem pdr_wasm_region_split_inv (mb : BitVec 64) {ilen : Nat} (hle : ilen ≤ 65536) :
    region mb 1048576 =
      (region mb 131072 ⋆ region (mb + 131072#64) ilen ⋆
        region (mb + 131072#64 + BitVec.ofNat 64 ilen) (1048576 - 131072 - ilen)) := by
  have h1 := region_split_eq (a := mb) (n1 := 131072) (n2 := 1048576 - 131072) (n := 1048576)
    (by omega) (by decide)
  have h2 := region_split_eq (a := mb + 131072#64) (n1 := ilen) (n2 := 1048576 - 131072 - ilen)
    (n := 1048576 - 131072) (by omega) (by decide)
  rw [h1, show (BitVec.ofNat 64 131072 : BitVec 64) = 131072#64 from rfl, h2, sep_assoc]

private theorem wasmFnSpec_pdr_cast {hasMem : Bool} {ft : WFuncTy} {i : Nat}
    (hft : ft = ⟨[.i32, .i32, .i32, .i32], [.i32]⟩)
    (ha : [i64, i64, i32, i32, i32, i32] = wasmAbiParams ft)
    (hb : [i32, i64, i32] = wasmAbiResults ft)
    {xs : Tup Val [i64, i64, i32, i32, i32, i32]} {m : Mem 64}
    {Q : Post [i32, i64, i32]} {X : XPost}
    (hsp : WasmFnSpec hasMem ⟨[.i32, .i32, .i32, .i32], [.i32]⟩ i xs m Q X) :
    WasmFnSpec hasMem ft i (ha ▸ xs) m (hb ▸ Q) X := by
  subst hft; cases ha; cases hb; exact hsp

private theorem pdrWasmSolve_mem_wm :
    pdrWf_34 ∈ pdrWasmWm.funcs ∧
    pdrWf_34.name = "pdr_wasm_solve" ∧
    ((pdrWasmWm.types[pdrWf_34.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32, .i32], [.i32]⟩ ∧
    pdrWasmWm.memory.isSome = true := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · exact List.mem_of_getElem? (i := 34) (by rfl)
  · rfl

private theorem pdrWasmSolve_sandboxEnv (w fuel : BitVec 64) (a0 a1 a2 a3 : BitVec 32)
    (mb ml mc : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i32, i64, i32]) (X : XPost)
    (hm : WasmMemInv true w mb ml mc R m)
    (hpost : ∀ ys m', WasmPost true w mb ml mc fuel [.i32] R ys m' → Q ys m') :
    WasmSandboxEnvAny pdrWasmWm "pdr_wasm_solve"
      [i64, i64, i32, i32, i32, i32] [i32, i64, i32] (w, fuel, a0, a1, a2, a3, ()) m Q X := by
  obtain ⟨hmem, hnm, hft, hhas⟩ := pdrWasmSolve_mem_wm
  refine ⟨fuel.toNat, pdrWf_34, hmem, ?_, ?_, hnm.symm, ?_⟩
  · simp [wasmAbiParams, hft]
  · simp [wasmAbiResults, hft]
  · have hsp : WasmFnSpec pdrWasmWm.memory.isSome ⟨[.i32, .i32, .i32, .i32], [.i32]⟩ fuel.toNat
        (w, fuel, a0, a1, a2, a3, ()) m Q X := by
      rw [hhas]
      exact ⟨Nat.le_refl _, mb, ml, mc, R, hm, hpost⟩
    exact wasmFnSpec_pdr_cast hft (by simp [wasmAbiParams, hft]) (by simp [wasmAbiResults, hft]) hsp

/-! ## 3. Host Wrapper WP Proofs & Closed `ModuleOk` Certificates -/

private theorem aigerPdrProveSafeFn_wf : aigerPdrProveSafeFn.Wf := by t_wf_reify
private theorem pdrWasmFiFn_wf : pdrWasmFiFn.Wf := by t_wf_reify

private theorem aigerPdrProveSafe_wp (Γ : Env)
    (hWasm : ∀ xs m Q X,
      WasmSandboxEnvAny pdrWasmWm "pdr_wasm_solve"
        [i64, i64, i32, i32, i32, i32] [i32, i64, i32] xs m Q X →
      Γ "pdr_wasm_solve" [i64, i64, i32, i32, i32, i32] [i32, i64, i32] xs m Q X)
    (hChk : Γ.Has "aiger_indinv_check_bytes" aigerIndInvCheckBytesSpec) :
    ∀ xs m Q X, aigerPdrProveSafeSpec xs m Q X →
      Func.wp Γ aigerPdrProveSafeFn.body xs m Q X := by
  rintro ⟨aigPtr, aigLen, cfgPtr, cfgLen, workPtr, workCap, ⟨⟩⟩ m Q X
    ⟨aigBs, cfgBs, R, hA, hC, hAfit, hWfit, hm, hQ⟩
  have hRejM : Q (indInvReject64, ()) m :=
    hQ indInvReject64 m (Or.inr rfl) (fun h => absurd h (by decide)) hm
  unfold Func.wp aigerPdrProveSafeFn
  dsimp only [Fn.body]; t_wp_unfold
  refine ⟨fun _ => hRejM, fun habig => ?_⟩
  have hAlen_le : aigLen.toNat ≤ 65536 := by
    change BitVec.ult 65536#64 aigLen = false at habig
    rw [BitVec.ult, decide_eq_false_iff_not] at habig
    change ¬ 65536 < aigLen.toNat at habig; omega
  refine ⟨fun _ => hRejM, fun hovw => ?_⟩
  have hw_eq : (workPtr + (63 : BitVec 64) &&& (-64 : BitVec 64)) = fiAlign64Bv workPtr := rfl
  let w := fiAlign64Bv workPtr
  let pad := fiAlign64PadNat workPtr.toNat
  refine ⟨fun _ => hRejM, fun hbadpad => ?_⟩
  have hsub_le : (w - workPtr).toNat ≤ workCap.toNat := by
    change BitVec.ult workCap (w - workPtr) = false at hbadpad
    rw [BitVec.ult, decide_eq_false_iff_not] at hbadpad; omega
  have h63 : workPtr.toNat + 63 < 2 ^ 64 := fiAlign64Bv_no_wrap_of_sub_le hWfit hsub_le
  have hge : workPtr.toNat ≤ w.toNat := by
    change BitVec.ult w workPtr = false at hovw
    rw [BitVec.ult, decide_eq_false_iff_not] at hovw; omega
  have hpad_sub : (w - workPtr).toNat = pad := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge), fiAlign64Bv_toNat workPtr h63]
    rfl
  have hpad : pad ≤ workCap.toNat := by omega
  have hpad_le_bv : w - workPtr ≤ workCap := BitVec.le_def.mpr (by rw [hpad_sub]; exact hpad)
  have havail_eq : (workCap - (w - workPtr)).toNat = workCap.toNat - pad := by
    rw [BitVec.toNat_sub_of_le hpad_le_bv, hpad_sub]
  refine ⟨fun _ => hRejM, fun hsmall => ?_⟩
  have havail : 1048640 ≤ workCap.toNat - pad := by
    change BitVec.ult (workCap - (w - workPtr)) 1048640#64 = false at hsmall
    rw [BitVec.ult, decide_eq_false_iff_not, havail_eq] at hsmall
    change ¬ workCap.toNat - pad < 1048640 at hsmall; omega
  let mb := w + 64#64
  have hm_wp :
      (region workPtr workCap.toNat ⋆ (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨v0, v1, v2, hm_setup⟩ := pdr_setup_vmctx hpad havail hWfit hm_wp
  let FrameRest : Mem 64 → Prop :=
    region workPtr pad ⋆ region (w + 24#64) 40 ⋆
      region (mb + 1048576#64) (workCap.toNat - pad - 1048640) ⋆
      (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ R)
  have hm_s0 : (cell64 w v0 ⋆ (cell64 (w + 8#64) v1 ⋆ cell64 (w + 16#64) v2 ⋆
      region mb 1048576 ⋆ FrameRest)) m :=
    sep_cast hm_setup (by dsimp only [FrameRest, w, pad, mb]; ac_rfl)
  obtain ⟨hok1, hm1⟩ := store_cell64 mb hm_s0
  let m1 := storeMem m i64 w mb
  obtain ⟨hok2, hm2⟩ := store_cell64 1048576#64
    (sep_cast hm1 (by ac_rfl) : (cell64 (w + 8#64) v1 ⋆ (cell64 w mb ⋆
      cell64 (w + 16#64) v2 ⋆ region mb 1048576 ⋆ FrameRest)) m1)
  let m2 := storeMem m1 i64 (w + 8#64) 1048576#64
  obtain ⟨hok3, hm3⟩ := store_cell64 1048576#64
    (sep_cast hm2 (by ac_rfl) : (cell64 (w + 16#64) v2 ⋆ (cell64 w mb ⋆
      cell64 (w + 8#64) 1048576#64 ⋆ region mb 1048576 ⋆ FrameRest)) m2)
  let m3 := storeMem m2 i64 (w + 16#64) 1048576#64
  rw [hw_eq]
  refine ⟨hok1, hok2, hok3, ?_⟩
  have hm_inv3 : WasmMemInv true w mb 1048576#64 1048576#64 FrameRest m3 :=
    ⟨Nat.le_refl _, sep_cast hm3 (by ac_rfl)⟩
  have hRestore : ∀ m' ml',
      WasmMemInv true w mb ml' 1048576#64 FrameRest m' →
      (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ region workPtr workCap.toNat ⋆ R) m' := by
    intro m' ml' hwm
    have hwm' : WasmMemInv true (fiAlign64Bv workPtr) (fiAlign64Bv workPtr + 64#64) ml' 1048576#64
        (region workPtr (fiAlign64PadNat workPtr.toNat) ⋆ region (fiAlign64Bv workPtr + 24#64) 40 ⋆
          region (fiAlign64Bv workPtr + 64#64 + 1048576#64)
            (workCap.toNat - fiAlign64PadNat workPtr.toNat - 1048640) ⋆
          (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ R)) m' := by
      obtain ⟨hl, hs⟩ := hwm; exact ⟨hl, sep_cast hs (by dsimp only [FrameRest, w, pad, mb])⟩
    exact sep_cast (pdr_restore_region hpad havail hWfit ml' hwm') (by ac_rfl)
  refine wp_while_state1 (fun i : BitVec 64 => i) (fun i => aigLen.toNat - i.toNat)
    (fun i m' => i.toNat ≤ aigLen.toNat ∧ WasmMemInv true w mb 1048576#64 1048576#64 FrameRest m')
    (fun J hJ => by t_wp_unfold; exact hJ 0#64 m3 ⟨Nat.zero_le _, hm_inv3⟩)
    (fun J i m' ⟨hi_le, hm'_inv⟩ ih => ?_)
  dsimp only [Blocks.get_here]; t_wp_unfold
  refine ⟨fun _ => ?_, fun hcont => ?_⟩
  · -- Loop done: call lowered Wasm-SFI `pdr_wasm_solve`
    refine ⟨WasmPost true w mb 1048576#64 1048576#64 100000000#64 [.i32] FrameRest, X, ?_, ?_,
      fun _ _ _ _ h => h⟩
    · exact hWasm _ m' _ X
        (pdrWasmSolve_sandboxEnv w 100000000#64 65536#32 (aigLen.setWidth 32) 131072#32 65536#32
          mb 1048576#64 1048576#64 FrameRest m' _ X hm'_inv (fun _ _ h => h))
    · rintro ⟨st, _rf, ilen, ⟨⟩⟩ mW ⟨_, _, ml', _, hmW⟩
      have hRejW : Q (indInvReject64, ()) mW :=
        hQ indInvReject64 mW (Or.inr rfl) (fun h => absurd h (by decide)) (hRestore mW ml' hmW)
      t_wp_unfold
      refine ⟨fun _ => ?_, fun _ => hRejW⟩
      refine ⟨fun _ => hRejW, fun _ => ?_⟩
      refine ⟨fun _ => hRejW, fun hbig => ?_⟩
      have hilen_le : ilen.toNat ≤ 65536 := by
        change BitVec.ult 65536#32 ilen = false at hbig
        rw [BitVec.ult, decide_eq_false_iff_not] at hbig
        change ¬ 65536 < ilen.toNat at hbig; omega
      have hilen64 : (ilen.setWidth 64).toNat = ilen.toNat := by
        rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
      have hchk_cap : (workCap - (fiAlign64Bv workPtr - workPtr) - 1048640).toNat =
          workCap.toNat - pad - 1048640 := by
        have hle : (1048640#64 : BitVec 64) ≤ workCap - (w - workPtr) :=
          BitVec.le_def.mpr (by rw [havail_eq]; exact havail)
        change (workCap - (w - workPtr) - 1048640#64).toNat = _
        rw [BitVec.toNat_sub_of_le hle, havail_eq]; rfl
      -- Split guest linear memory into `[0..131072) ⋆ invBs ⋆ tail` and checker workspace `chkBs`
      have hmW_sep : (cell64 w mb ⋆ cell64 (w + 8#64) ml' ⋆ cell64 (w + 16#64) 1048576#64 ⋆
          region mb 1048576 ⋆ FrameRest) mW := hmW.2
      rw [pdr_wasm_region_split_inv mb hilen_le] at hmW_sep
      let R_after_inv : Mem 64 → Prop :=
        cell64 w mb ⋆ cell64 (w + 8#64) ml' ⋆ cell64 (w + 16#64) 1048576#64 ⋆
        region mb 131072 ⋆
        region (mb + 131072#64 + BitVec.ofNat 64 ilen.toNat) (1048576 - 131072 - ilen.toNat) ⋆
        region workPtr pad ⋆ region (w + 24#64) 40 ⋆
        region (mb + 1048576#64) (workCap.toNat - pad - 1048640) ⋆
        bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ R
      have hmW_inv_reg : (region (mb + 131072#64) ilen.toNat ⋆ R_after_inv) mW :=
        sep_cast hmW_sep (by dsimp only [R_after_inv, FrameRest]; ac_rfl)
      obtain ⟨invBs, hInvLen, hmW_inv⟩ := region_to_bytesMem_frame (by omega) hmW_inv_reg
      let R_chk : Mem 64 → Prop :=
        cell64 w mb ⋆ cell64 (w + 8#64) ml' ⋆ cell64 (w + 16#64) 1048576#64 ⋆
        region mb 131072 ⋆
        region (mb + 131072#64 + BitVec.ofNat 64 ilen.toNat) (1048576 - 131072 - ilen.toNat) ⋆
        region workPtr pad ⋆ region (w + 24#64) 40 ⋆ bytesMem cfgPtr cfgBs ⋆ R
      have hmW_chk_reg : (region (mb + 1048576#64) (workCap.toNat - pad - 1048640) ⋆
          (bytesMem aigPtr aigBs ⋆ bytesMem (mb + 131072#64) invBs ⋆ R_chk)) mW :=
        sep_cast hmW_inv (by dsimp only [R_after_inv, R_chk]; ac_rfl)
      obtain ⟨chkBs, hChkLen, hmW_chk⟩ := region_to_bytesMem_frame (by omega) hmW_chk_reg
      have hmW_call : (bytesMem aigPtr aigBs ⋆ bytesMem (mb + 131072#64) invBs ⋆
          bytesMem (mb + 1048576#64) chkBs ⋆ R_chk) mW := sep_cast hmW_chk (by ac_rfl)
      -- Invoke verified `aiger_indinv_check_bytes` on untouched host AIGER + Wasm INV1
      apply wp_call_of_spec; apply hChk
      dsimp only [vals, Arg.val]
      refine ⟨aigBs, invBs, chkBs, R_chk, hA, by rw [hilen64]; exact hInvLen,
        by rw [hchk_cap]; exact hChkLen, hmW_call, ?_⟩
      intro rc chkBs' mF hChkLen' hRes hAcc hmF
      have hmF' : (bytesMem aigPtr aigBs ⋆ bytesMem (mb + 131072#64) invBs ⋆
          bytesMem (mb + 1048576#64) chkBs' ⋆ R_chk) mF := hmF
      have hInvReg : (region (mb + 131072#64) ilen.toNat ⋆
          (bytesMem aigPtr aigBs ⋆ bytesMem (mb + 1048576#64) chkBs' ⋆ R_chk)) mF := by
        have h1 := bytesMem_to_region_frame (by omega : invBs.length ≤ 2 ^ 64)
          (sep_cast hmF' (by ac_rfl) : (bytesMem (mb + 131072#64) invBs ⋆
            (bytesMem aigPtr aigBs ⋆ bytesMem (mb + 1048576#64) chkBs' ⋆ R_chk)) mF)
        rwa [hInvLen] at h1
      have hChkReg : (region (mb + 1048576#64) (workCap.toNat - pad - 1048640) ⋆
          (region (mb + 131072#64) ilen.toNat ⋆ bytesMem aigPtr aigBs ⋆ R_chk)) mF := by
        have h1 := bytesMem_to_region_frame (by omega : chkBs'.length ≤ 2 ^ 64)
          (sep_cast hInvReg (by ac_rfl) : (bytesMem (mb + 1048576#64) chkBs' ⋆
            (region (mb + 131072#64) ilen.toNat ⋆ bytesMem aigPtr aigBs ⋆ R_chk)) mF)
        rw [hChkLen', hchk_cap] at h1; exact h1
      have hmF_wm : WasmMemInv true w mb ml' 1048576#64 FrameRest mF := by
        refine ⟨hmW.1, ?_⟩
        change (cell64 w mb ⋆ cell64 (w + 8#64) ml' ⋆ cell64 (w + 16#64) 1048576#64 ⋆
          region mb 1048576 ⋆ FrameRest) mF
        rw [pdr_wasm_region_split_inv mb hilen_le]
        exact sep_cast hChkReg (by dsimp only [R_chk, FrameRest]; ac_rfl)
      t_wp_unfold
      refine hQ rc mF hRes (fun hEq => ?_) (hRestore mF ml' hmF_wm)
      obtain ⟨g, ci, p, hP, hCi, hProb, hMeq⟩ := hAcc hEq
      have hwf := parseAiger19_wf hP
      have hCiWf := parseIndInv_wf hCi
      have hProp := (IndInv.ok_iff.mp (IndInv.indInvProb_eq hProb).1).1
      obtain ⟨hI, hCo, hS, hSafe⟩ := IndInv.indInvProb_miterEquiv_implies_all hwf hCiWf hProb hMeq
      exact ⟨g, ci, hP, hProp, hI, hCo, hS, hSafe⟩
  · -- Loop body: copy byte `aigPtr[i]` into `mb + 65536 + i`
    have hi_lt : i.toNat < aigLen.toNat := by
      change BitVec.ule aigLen i = false at hcont
      rw [BitVec.ule, decide_eq_false_iff_not] at hcont
      change ¬ aigLen.toNat ≤ i.toNat at hcont; omega
    have hlt_aig : i.toNat < aigBs.length := by omega
    have hda_lt : 65536 + i.toNat < 1048576 := by omega
    have hm'_aig : (Eq (aigBs.At aigPtr) ⋆ (cell64 w mb ⋆ cell64 (w + 8#64) 1048576#64 ⋆
        cell64 (w + 16#64) 1048576#64 ⋆ region mb 1048576 ⋆
        region workPtr pad ⋆ region (w + 24#64) 40 ⋆
        region (mb + 1048576#64) (workCap.toNat - pad - 1048640) ⋆
        bytesMem cfgPtr cfgBs ⋆ R)) m' := by
      rw [← bytesMem_eq_At aigPtr aigBs (by omega)]
      exact sep_cast hm'_inv.2 (by dsimp only [FrameRest]; ac_rfl)
    have hsa : aigPtr + i = aigPtr + BitVec.ofNat 64 i.toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hb_load : loadVal m' i8 (aigPtr + i) = some (BitVec.ofNat 8 aigBs[i.toNat].toNat) := by
      rw [hsa]; exact loadu8_At hlt_aig (by omega) hm'_aig
    have hda : mb + 65536#64 + i = mb + BitVec.ofNat 64 (65536 + i.toNat) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hm'_mb : (region mb 1048576 ⋆ (cell64 w mb ⋆ cell64 (w + 8#64) 1048576#64 ⋆
        cell64 (w + 16#64) 1048576#64 ⋆ FrameRest)) m' := sep_cast hm'_inv.2 (by ac_rfl)
    obtain ⟨hok_st, hm''_mb⟩ := pdr_store_region_u8 (BitVec.ofNat 8 aigBs[i.toNat].toNat)
      hda_lt (by decide) hm'_mb
    rw [← hda] at hok_st hm''_mb
    have hm''_inv : WasmMemInv true w mb 1048576#64 1048576#64 FrameRest
        (storeMem m' i8 (mb + 65536#64 + i) (BitVec.ofNat 8 aigBs[i.toNat].toNat)) :=
      ⟨hm'_inv.1, sep_cast hm''_mb (by ac_rfl)⟩
    have hi1_eq : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    exact ⟨_, hb_load, hok_st,
      ih (i + 1#64) _ (by rw [hi1_eq]; omega) ⟨by rw [hi1_eq]; omega, hm''_inv⟩⟩

private theorem pdrWasmFi_wp (Γ : Env)
    (hWasm : ∀ xs m Q X,
      WasmSandboxEnvAny pdrWasmWm "pdr_wasm_solve"
        [i64, i64, i32, i32, i32, i32] [i32, i64, i32] xs m Q X →
      Γ "pdr_wasm_solve" [i64, i64, i32, i32, i32, i32] [i32, i64, i32] xs m Q X) :
    ∀ xs m Q X, pdrWasmFiSpec xs m Q X →
      Func.wp Γ pdrWasmFiFn.body xs m Q X := by
  rintro ⟨aigPtr, aigLen, cfgPtr, cfgLen, workPtr, workCap, ⟨⟩⟩ m Q X
    ⟨aigBs, cfgBs, R, hA, hC, hAfit, hWfit, hm, hQ⟩
  have hZeroM : Q (0#64, ()) m := hQ 0#64 m (by decide) hm
  unfold Func.wp pdrWasmFiFn
  dsimp only [Fn.body]; t_wp_unfold
  refine ⟨fun _ => hZeroM, fun habig => ?_⟩
  have hAlen_le : aigLen.toNat ≤ 65536 := by
    change BitVec.ult 65536#64 aigLen = false at habig
    rw [BitVec.ult, decide_eq_false_iff_not] at habig
    change ¬ 65536 < aigLen.toNat at habig; omega
  refine ⟨fun _ => hZeroM, fun hovw => ?_⟩
  have hw_eq : (workPtr + (63 : BitVec 64) &&& (-64 : BitVec 64)) = fiAlign64Bv workPtr := rfl
  let w := fiAlign64Bv workPtr
  let pad := fiAlign64PadNat workPtr.toNat
  refine ⟨fun _ => hZeroM, fun hbadpad => ?_⟩
  have hsub_le : (w - workPtr).toNat ≤ workCap.toNat := by
    change BitVec.ult workCap (w - workPtr) = false at hbadpad
    rw [BitVec.ult, decide_eq_false_iff_not] at hbadpad; omega
  have h63 : workPtr.toNat + 63 < 2 ^ 64 := fiAlign64Bv_no_wrap_of_sub_le hWfit hsub_le
  have hge : workPtr.toNat ≤ w.toNat := by
    change BitVec.ult w workPtr = false at hovw
    rw [BitVec.ult, decide_eq_false_iff_not] at hovw; omega
  have hpad_sub : (w - workPtr).toNat = pad := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge), fiAlign64Bv_toNat workPtr h63]
    rfl
  have hpad : pad ≤ workCap.toNat := by omega
  have hpad_le_bv : w - workPtr ≤ workCap := BitVec.le_def.mpr (by rw [hpad_sub]; exact hpad)
  have havail_eq : (workCap - (w - workPtr)).toNat = workCap.toNat - pad := by
    rw [BitVec.toNat_sub_of_le hpad_le_bv, hpad_sub]
  refine ⟨fun _ => hZeroM, fun hsmall => ?_⟩
  have havail : 1048640 ≤ workCap.toNat - pad := by
    change BitVec.ult (workCap - (w - workPtr)) 1048640#64 = false at hsmall
    rw [BitVec.ult, decide_eq_false_iff_not, havail_eq] at hsmall
    change ¬ workCap.toNat - pad < 1048640 at hsmall; omega
  let mb := w + 64#64
  have hm_wp :
      (region workPtr workCap.toNat ⋆ (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨v0, v1, v2, hm_setup⟩ := pdr_setup_vmctx hpad havail hWfit hm_wp
  let FrameRest : Mem 64 → Prop :=
    region workPtr pad ⋆ region (w + 24#64) 40 ⋆
      region (mb + 1048576#64) (workCap.toNat - pad - 1048640) ⋆
      (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ R)
  have hm_s0 : (cell64 w v0 ⋆ (cell64 (w + 8#64) v1 ⋆ cell64 (w + 16#64) v2 ⋆
      region mb 1048576 ⋆ FrameRest)) m :=
    sep_cast hm_setup (by dsimp only [FrameRest, w, pad, mb]; ac_rfl)
  obtain ⟨hok1, hm1⟩ := store_cell64 mb hm_s0
  let m1 := storeMem m i64 w mb
  obtain ⟨hok2, hm2⟩ := store_cell64 1048576#64
    (sep_cast hm1 (by ac_rfl) : (cell64 (w + 8#64) v1 ⋆ (cell64 w mb ⋆
      cell64 (w + 16#64) v2 ⋆ region mb 1048576 ⋆ FrameRest)) m1)
  let m2 := storeMem m1 i64 (w + 8#64) 1048576#64
  obtain ⟨hok3, hm3⟩ := store_cell64 1048576#64
    (sep_cast hm2 (by ac_rfl) : (cell64 (w + 16#64) v2 ⋆ (cell64 w mb ⋆
      cell64 (w + 8#64) 1048576#64 ⋆ region mb 1048576 ⋆ FrameRest)) m2)
  let m3 := storeMem m2 i64 (w + 16#64) 1048576#64
  rw [hw_eq]
  refine ⟨hok1, hok2, hok3, ?_⟩
  have hm_inv3 : WasmMemInv true w mb 1048576#64 1048576#64 FrameRest m3 :=
    ⟨Nat.le_refl _, sep_cast hm3 (by ac_rfl)⟩
  have hRestore : ∀ m' ml',
      WasmMemInv true w mb ml' 1048576#64 FrameRest m' →
      (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ region workPtr workCap.toNat ⋆ R) m' := by
    intro m' ml' hwm
    have hwm' : WasmMemInv true (fiAlign64Bv workPtr) (fiAlign64Bv workPtr + 64#64) ml' 1048576#64
        (region workPtr (fiAlign64PadNat workPtr.toNat) ⋆ region (fiAlign64Bv workPtr + 24#64) 40 ⋆
          region (fiAlign64Bv workPtr + 64#64 + 1048576#64)
            (workCap.toNat - fiAlign64PadNat workPtr.toNat - 1048640) ⋆
          (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ R)) m' := by
      obtain ⟨hl, hs⟩ := hwm; exact ⟨hl, sep_cast hs (by dsimp only [FrameRest, w, pad, mb])⟩
    exact sep_cast (pdr_restore_region hpad havail hWfit ml' hwm') (by ac_rfl)
  refine wp_while_state1 (fun i : BitVec 64 => i) (fun i => aigLen.toNat - i.toNat)
    (fun i m' => i.toNat ≤ aigLen.toNat ∧ WasmMemInv true w mb 1048576#64 1048576#64 FrameRest m')
    (fun J hJ => by t_wp_unfold; exact hJ 0#64 m3 ⟨Nat.zero_le _, hm_inv3⟩)
    (fun J i m' ⟨hi_le, hm'_inv⟩ ih => ?_)
  dsimp only [Blocks.get_here]; t_wp_unfold
  refine ⟨fun _ => ?_, fun hcont => ?_⟩
  · refine ⟨WasmPost true w mb 1048576#64 1048576#64 100000000#64 [.i32] FrameRest, X, ?_, ?_,
      fun _ _ _ _ h => h⟩
    · exact hWasm _ m' _ X
        (pdrWasmSolve_sandboxEnv w 100000000#64 65536#32 (aigLen.setWidth 32) 131072#32 65536#32
          mb 1048576#64 1048576#64 FrameRest m' _ X hm'_inv (fun _ _ h => h))
    · rintro ⟨st, _rf, ilen, ⟨⟩⟩ mW ⟨_, _, ml', _, hmW⟩
      have hZeroW : Q (0#64, ()) mW := hQ 0#64 mW (by decide) (hRestore mW ml' hmW)
      t_wp_unfold
      refine ⟨fun _ => ?_, fun _ => hZeroW⟩
      refine ⟨fun _ => hZeroW, fun _ => ?_⟩
      refine ⟨fun _ => hZeroW, fun hbig => ?_⟩
      have hilen_le : ilen.toNat ≤ 65536 := by
        change BitVec.ult 65536#32 ilen = false at hbig
        rw [BitVec.ult, decide_eq_false_iff_not] at hbig
        change ¬ 65536 < ilen.toNat at hbig; omega
      have hilen64 : (ilen.setWidth 64).toNat = ilen.toNat := by
        rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
      exact hQ (ilen.setWidth 64) mW (by rw [hilen64]; exact hilen_le) (hRestore mW ml' hmW)
  · have hi_lt : i.toNat < aigLen.toNat := by
      change BitVec.ule aigLen i = false at hcont
      rw [BitVec.ule, decide_eq_false_iff_not] at hcont
      change ¬ aigLen.toNat ≤ i.toNat at hcont; omega
    have hlt_aig : i.toNat < aigBs.length := by omega
    have hda_lt : 65536 + i.toNat < 1048576 := by omega
    have hm'_aig : (Eq (aigBs.At aigPtr) ⋆ (cell64 w mb ⋆ cell64 (w + 8#64) 1048576#64 ⋆
        cell64 (w + 16#64) 1048576#64 ⋆ region mb 1048576 ⋆
        region workPtr pad ⋆ region (w + 24#64) 40 ⋆
        region (mb + 1048576#64) (workCap.toNat - pad - 1048640) ⋆
        bytesMem cfgPtr cfgBs ⋆ R)) m' := by
      rw [← bytesMem_eq_At aigPtr aigBs (by omega)]
      exact sep_cast hm'_inv.2 (by dsimp only [FrameRest]; ac_rfl)
    have hsa : aigPtr + i = aigPtr + BitVec.ofNat 64 i.toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hb_load : loadVal m' i8 (aigPtr + i) = some (BitVec.ofNat 8 aigBs[i.toNat].toNat) := by
      rw [hsa]; exact loadu8_At hlt_aig (by omega) hm'_aig
    have hda : mb + 65536#64 + i = mb + BitVec.ofNat 64 (65536 + i.toNat) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hm'_mb : (region mb 1048576 ⋆ (cell64 w mb ⋆ cell64 (w + 8#64) 1048576#64 ⋆
        cell64 (w + 16#64) 1048576#64 ⋆ FrameRest)) m' := sep_cast hm'_inv.2 (by ac_rfl)
    obtain ⟨hok_st, hm''_mb⟩ := pdr_store_region_u8 (BitVec.ofNat 8 aigBs[i.toNat].toNat)
      hda_lt (by decide) hm'_mb
    rw [← hda] at hok_st hm''_mb
    have hm''_inv : WasmMemInv true w mb 1048576#64 1048576#64 FrameRest
        (storeMem m' i8 (mb + 65536#64 + i) (BitVec.ofNat 8 aigBs[i.toNat].toNat)) :=
      ⟨hm'_inv.1, sep_cast hm''_mb (by ac_rfl)⟩
    have hi1_eq : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    exact ⟨_, hb_load, hok_st,
      ih (i + 1#64) _ (by rw [hi1_eq]; omega) ⟨by rw [hi1_eq]; omega, hm''_inv⟩⟩

/-! ### Module Disjointness & Linking (`aigPdrLinked_moduleOk`, `pdrWasmFiMod_moduleOk`) -/

private def isPdrName (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | b0 :: b1 :: b2 :: b3 :: _ =>
    b0.toBitVec.toNat == 112 && b1.toBitVec.toNat == 100 &&
    b2.toBitVec.toNat == 114 && b3.toBitVec.toNat == 95
  | _ => false

private theorem pdrWasm_all_pdr :
    (pdrWasmFuncs.map WFunc.name).all isPdrName = true := by
  t_kernel_rfl

private theorem kissat_no_pdr :
    (Kissat.Proofs.Full.fullSpecs.map SpecEntry.name).all (fun s => !isPdrName s) = true := by
  t_kernel_rfl

private theorem bb_no_pdr :
    (Bitblast.Src.Split.bbCoreModule.fns.map Fn.name).all (fun s => !isPdrName s) = true := by
  t_kernel_rfl

private theorem cec_no_pdr :
    (Cec.Src.Module.cecCoreModule.fns.map Fn.name).all (fun s => !isPdrName s) = true := by
  t_kernel_rfl

private theorem indInv_no_pdr :
    (aigIndInvModule.fns.map Fn.name).all (fun s => !isPdrName s) = true := by
  t_kernel_rfl

private theorem pdrWasmMod_names_eq :
    pdrWasmMod.fns.map Fn.name = pdrWasmFuncs.map WFunc.name := by
  simp [pdrWasmMod, lowerModule, pdrWasmWm, List.map_map, Function.comp_def, lowerFn]

private theorem pdrWasm_disj_indInv :
    ∀ s ∈ pdrWasmMod.fns.map Fn.name, s ∉ aigIndInvLinkedMod.names := by
  intro s hs hmem
  rw [pdrWasmMod_names_eq] at hs
  have hp := List.all_eq_true.mp pdrWasm_all_pdr s hs
  simp only [aigIndInvLinkedMod, indInvBaseMod, indInvKbMod, Module.link, Module.names,
    Kissat.Src.Full.kissatModule, List.map_nil, List.append_nil, List.map_append,
    List.mem_append] at hmem
  rcases hmem with ((hK | hB) | hC) | hI
  · change s ∈ Kissat.Src.Full.kissatModule.fns.map Fn.name at hK
    rw [← Kissat.Proofs.Full.fullSpecs_names] at hK
    have h0 := List.all_eq_true.mp kissat_no_pdr s hK
    rw [hp] at h0; cases h0
  · have h0 := List.all_eq_true.mp bb_no_pdr s hB
    rw [hp] at h0; cases h0
  · have h0 := List.all_eq_true.mp cec_no_pdr s hC
    rw [hp] at h0; cases h0
  · have h0 := List.all_eq_true.mp indInv_no_pdr s hI
    rw [hp] at h0; cases h0

private theorem aigPdrBase_moduleOk : ModuleOk aigPdrBaseEnv aigPdrBaseMod :=
  ModuleOk.link aigIndInvLinked_moduleOk pdrWasmMod_moduleOk rfl rfl
    pdrWasm_disj_indInv (fun _ h => nomatch h) (fun _ h => nomatch h)

private theorem aigPdrHostMod_acyclic : aigPdrHostMod.checkAcyclic = true := by t_kernel_rfl

private theorem aigPdrHostMod_moduleOk : ModuleOk aigPdrHostEnv aigPdrHostMod := by
  refine Module.moduleOk_of_checkAcyclic aigPdrHostMod_acyclic ?_ ?_
  · intro f hf
    simp only [aigPdrHostMod, List.mem_singleton] at hf; subst hf
    exact aigerPdrProveSafeFn_wf
  · intro f hf xs m Q X hsp
    simp only [aigPdrHostMod, List.mem_singleton] at hf; subst hf
    exact aigerPdrProveSafe_wp aigPdrHostEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hsp

private theorem aigPdrHost_not_in_base :
    ∀ s ∈ aigPdrHostMod.fns.map Fn.name, s ∉ aigPdrBaseMod.names := by
  intro s hs hmem
  simp only [aigPdrHostMod, aigerPdrProveSafeFn, List.map_cons, List.map_nil,
    List.mem_singleton] at hs
  subst hs
  simp only [aigPdrBaseMod, aigIndInvLinkedMod, indInvBaseMod, indInvKbMod, Module.link,
    Module.names, Kissat.Src.Full.kissatModule, List.map_nil, List.append_nil, List.map_append,
    List.mem_append, pdrWasmMod_names_eq] at hmem
  rcases hmem with (((hK | hB) | hC) | hI) | hP
  · change "aiger_pdr_prove_safe" ∈ Kissat.Src.Full.kissatModule.fns.map Fn.name at hK
    rw [← Kissat.Proofs.Full.fullSpecs_names] at hK
    have hchk : !(Kissat.Proofs.Full.fullSpecs.map SpecEntry.name).elem "aiger_pdr_prove_safe" =
        true := by t_kernel_rfl
    rw [List.elem_eq_true_of_mem hK] at hchk; cases hchk
  · have hchk : !(Bitblast.Src.Split.bbCoreModule.fns.map Fn.name).elem "aiger_pdr_prove_safe" =
        true := by t_kernel_rfl
    rw [List.elem_eq_true_of_mem hB] at hchk; cases hchk
  · have hchk : !(Cec.Src.Module.cecCoreModule.fns.map Fn.name).elem "aiger_pdr_prove_safe" =
        true := by t_kernel_rfl
    rw [List.elem_eq_true_of_mem hC] at hchk; cases hchk
  · have hchk : !(aigIndInvModule.fns.map Fn.name).elem "aiger_pdr_prove_safe" = true := by
      t_kernel_rfl
    rw [List.elem_eq_true_of_mem hI] at hchk; cases hchk
  · have h0 := List.all_eq_true.mp pdrWasm_all_pdr "aiger_pdr_prove_safe" hP
    cases h0

private theorem pdrWasmSolve_sig_mem :
    ("pdr_wasm_solve", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]) ∈
      pdrWasmMod.fns.map Fn.sig := by
  have hmem : lowerFn pdrWasmWm pdrWf_34 ∈ pdrWasmMod.fns :=
    List.mem_map.mpr ⟨pdrWf_34, pdrWasmSolve_mem_wm.1, rfl⟩
  have hsig : (lowerFn pdrWasmWm pdrWf_34).sig =
      ("pdr_wasm_solve", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]) := by
    simp [Fn.sig, lowerFn, pdrWasmSolve_mem_wm.2.1, pdrWasmSolve_mem_wm.2.2.1, wasmAbiResults]
  exact hsig ▸ List.mem_map_of_mem hmem

private theorem aigIndInv_sig_mem :
    ("aiger_indinv_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]) ∈
      aigIndInvLinkedMod.fns.map Fn.sig :=
  List.mem_map.mpr ⟨aigIndInvFn, aigIndInvLinkedMod_fn_mem, rfl⟩

private theorem aigPdrHost_extern_sub :
    ∀ s ∈ aigPdrHostMod.externs.map Extern.sig, s ∈ aigPdrBaseMod.sigs := by
  intro s hs
  simp only [aigPdrHostMod, aigPdrHostExterns, Extern.sig, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact List.mem_append_left _ (by
      rw [aigPdrBaseMod, Module.link, List.map_append]
      exact List.mem_append_right _ pdrWasmSolve_sig_mem)
  · exact List.mem_append_left _ (by
      rw [aigPdrBaseMod, Module.link, List.map_append]
      exact List.mem_append_left _ aigIndInv_sig_mem)

private theorem aigPdrHost_extern_ref :
    ∀ e ∈ aigPdrHostMod.externs, ∀ xs m Q X,
      aigPdrHostEnv e.name e.as e.rs xs m Q X →
      aigPdrBaseEnv e.name e.as e.rs xs m Q X := by
  intro e he xs m Q X h
  simp only [aigPdrHostMod, aigPdrHostExterns, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact Env.linkUnion_inr pdrWasmSolve_sig_mem h
  · change aigerIndInvCheckBytesSpec xs m Q X at h
    let row : SpecEntry :=
      ⟨"aiger_indinv_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
        aigerIndInvCheckBytesSpec, true⟩
    have hTop : aigIndInvEnv "aiger_indinv_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
        xs m Q X :=
      Env.ofTable_of_mem (e := row) (List.mem_of_getElem? (i := 26) (by rfl))
        aigIndInvSpecs_nodup h
    have hTopSig : aigIndInvFn.sig ∈ aigIndInvModule.fns.map Fn.sig :=
      List.mem_map_of_mem aigIndInvFn_mem
    have hInInd : aigIndInvLinkedEnv "aiger_indinv_check_bytes"
        [i64, i64, i64, i64, i64, i64] [i64] xs m Q X :=
      Env.linkUnion_inr hTopSig hTop
    exact Env.linkUnion_inl (List.mem_append_left _ aigIndInv_sig_mem) hInInd

/-- Closed `ModuleOk` for `aigPdrLinkedMod` (`583` fns, `0` externs, `0` exits,
`0` solver WP LOC). -/
public theorem aigPdrLinked_moduleOk : ModuleOk aigPdrLinkedEnv aigPdrLinkedMod :=
  ModuleOk.link aigPdrBase_moduleOk aigPdrHostMod_moduleOk rfl rfl
    aigPdrHost_not_in_base aigPdrHost_extern_sub aigPdrHost_extern_ref

/-- `aigPdrLinkedMod` contains exactly `583` functions (`547 + 35 + 1`). -/
public theorem aigPdrLinkedMod_fns_length : aigPdrLinkedMod.fns.length = 583 := by
  have h1 : aigIndInvLinkedMod.fns.length = 547 := aigIndInvLinkedMod_fns_length
  have h2 : pdrWasmMod.fns.length = 35 := rfl
  simp only [aigPdrLinkedMod, aigPdrBaseMod, aigPdrHostMod, Module.link, List.length_append,
    List.length_singleton, h1, h2]

public theorem aigPdrLinkedMod_noExterns : aigPdrLinkedMod.externs = [] := rfl
public theorem aigPdrLinkedMod_noExits : aigPdrLinkedMod.exits = [] := rfl

public theorem aigPdrLinkedMod_fn_mem : aigerPdrProveSafeFn ∈ aigPdrLinkedMod.fns :=
  List.mem_append_right _ List.mem_cons_self

private theorem pdrWasmFiWrapMod_acyclic : pdrWasmFiWrapMod.checkAcyclic = true := by t_kernel_rfl

private theorem pdrWasmFiWrapMod_moduleOk : ModuleOk pdrWasmFiEnv pdrWasmFiWrapMod := by
  refine Module.moduleOk_of_checkAcyclic pdrWasmFiWrapMod_acyclic ?_ ?_
  · intro f hf
    simp only [pdrWasmFiWrapMod, List.mem_singleton] at hf; subst hf
    exact pdrWasmFiFn_wf
  · intro f hf xs m Q X hsp
    simp only [pdrWasmFiWrapMod, List.mem_singleton] at hf; subst hf
    exact pdrWasmFi_wp pdrWasmFiEnv (fun _ _ _ _ h => h) xs m Q X hsp

/-- Closed `ModuleOk` for standalone `36`-fn `pdrWasmFiMod` (`0` solver WP LOC). -/
public theorem pdrWasmFiMod_moduleOk : ModuleOk pdrWasmFiFullEnv pdrWasmFiMod := by
  refine ModuleOk.link pdrWasmMod_moduleOk pdrWasmFiWrapMod_moduleOk rfl rfl ?_ ?_ ?_
  · intro s hs hmem
    simp only [pdrWasmFiWrapMod, pdrWasmFiFn, List.map_cons, List.map_nil,
      List.mem_singleton] at hs
    subst hs
    simp only [Module.names, pdrWasmMod, lowerModule, pdrWasmWm, List.map_nil, List.append_nil,
      List.map_map] at hmem
    have hchk : !(pdrWasmFuncs.map WFunc.name).elem "pdr_wasm_fi" = true := by t_kernel_rfl
    have hmem' : "pdr_wasm_fi" ∈ pdrWasmFuncs.map WFunc.name := by
      simpa [Function.comp_def, lowerFn] using hmem
    rw [List.elem_eq_true_of_mem hmem'] at hchk; cases hchk
  · intro s hs
    simp only [pdrWasmFiWrapMod, Extern.sig, List.map_cons, List.map_nil,
      List.mem_singleton] at hs
    subst hs
    exact List.mem_append_left _ pdrWasmSolve_sig_mem
  · intro e he xs m Q X h
    simp only [pdrWasmFiWrapMod, List.mem_singleton] at he
    subst he
    exact h

public theorem pdrWasmFiMod_noExterns : pdrWasmFiMod.externs = [] := rfl
public theorem pdrWasmFiMod_fn_mem : pdrWasmFiFn ∈ pdrWasmFiMod.fns :=
  List.mem_append_right _ List.mem_cons_self

/-! ## 4. Top-Level Zero-Hint Unbounded Safety Theorems & `FastInterp` Bundles -/

/-- Closed top-level WP soundness for zero-hint `aiger_pdr_prove_safe` (`583` fns, `0` externs,
`0` exits, `0` solver WP LOC, `<= std3`): returning `20#64` proves Initiation, Consecution,
Safety, and unbounded sequential safety `g.Safe ci.prop` (`∀ k : Nat, ¬ g.BadReachableAt ci.prop k`)
directly from raw AIGER 1.9 bytes with zero human-supplied invariants. -/
public theorem aiger_pdr_prove_safe_linked_sound
    (aigPtr aigLen cfgPtr cfgLen workPtr workCap : BitVec 64)
    (aigBs cfgBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hA : aigBs.length = aigLen.toNat)
    (hC : cfgBs.length = cfgLen.toNat)
    (hAfit : aigPtr.toNat + aigBs.length < 2 ^ 64)
    (hWfit : workPtr.toNat + workCap.toNat < 2 ^ 64)
    (hm : (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ region workPtr workCap.toNat ⋆ R) m) :
    Func.wp (Env.ofModule aigPdrLinkedMod aigPdrLinkedEnv)
      aigerPdrProveSafeFn.body
      (aigPtr, aigLen, cfgPtr, cfgLen, workPtr, workCap, ()) m
      (fun (res, ()) m' =>
        (res = indInvAccept64 ∨ res = indInvReject64) ∧
        (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ region workPtr workCap.toNat ⋆ R) m' ∧
        (res = indInvAccept64 →
          ∃ (g : Aiger19) (ci : IndInv),
            parseAiger19 aigBs = some g ∧
            ci.prop < g.badLits.size ∧
            IndInvInit g ci ∧ IndInvConsec g ci ∧ IndInvSafety g ci ∧
            g.Safe ci.prop))
      (fun _ _ _ _ => False) := by
  have hMod := aigPdrLinked_moduleOk.ofModule
  have hmem := aigPdrLinkedMod_fn_mem
  have hsig : aigerPdrProveSafeFn.sig ∈ aigPdrLinkedMod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem hmem)
  have hTopSig : aigerPdrProveSafeFn.sig ∈ aigPdrHostMod.fns.map Fn.sig :=
    List.mem_map_of_mem List.mem_cons_self
  have hSp : aigPdrHostEnv "aiger_pdr_prove_safe" [i64, i64, i64, i64, i64, i64] [i64]
      (aigPtr, aigLen, cfgPtr, cfgLen, workPtr, workCap, ()) m
      (fun (res, ()) m' =>
        (res = indInvAccept64 ∨ res = indInvReject64) ∧
        (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ region workPtr workCap.toNat ⋆ R) m' ∧
        (res = indInvAccept64 →
          ∃ (g : Aiger19) (ci : IndInv),
            parseAiger19 aigBs = some g ∧
            ci.prop < g.badLits.size ∧
            IndInvInit g ci ∧ IndInvConsec g ci ∧ IndInvSafety g ci ∧
            g.Safe ci.prop))
      (fun _ _ _ _ => False) :=
    ⟨aigBs, cfgBs, R, hA, hC, hAfit, hWfit, hm,
      fun res m' hRes hAcc hm' => ⟨hRes, hm', hAcc⟩⟩
  exact hMod.wp_mem hmem ⟨hsig, Env.linkUnion_inr hTopSig hSp⟩

/-- Corollary: `aiger_pdr_prove_safe = 20#64` also yields the `k = 1` `k`-induction monitor
`TraceEquiv (g.monitor ci.prop) (zeroCirc g.base.I)`. -/
public theorem aiger_pdr_prove_safe_kInduction
    (aigPtr aigLen cfgPtr cfgLen workPtr workCap : BitVec 64)
    (aigBs cfgBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hA : aigBs.length = aigLen.toNat)
    (hC : cfgBs.length = cfgLen.toNat)
    (hAfit : aigPtr.toNat + aigBs.length < 2 ^ 64)
    (hWfit : workPtr.toNat + workCap.toNat < 2 ^ 64)
    (hm : (bytesMem aigPtr aigBs ⋆ bytesMem cfgPtr cfgBs ⋆ region workPtr workCap.toNat ⋆ R) m) :
    Func.wp (Env.ofModule aigPdrLinkedMod aigPdrLinkedEnv)
      aigerPdrProveSafeFn.body
      (aigPtr, aigLen, cfgPtr, cfgLen, workPtr, workCap, ()) m
      (fun (res, ()) _ =>
        res = indInvAccept64 →
          ∃ (g : Aiger19) (ci : IndInv),
            parseAiger19 aigBs = some g ∧
            TraceEquiv (g.monitor ci.prop) (zeroCirc g.base.I) rfl rfl (fun _ _ => True))
      (fun _ _ _ _ => False) := by
  refine wp_mono (fun (res, ()) _ ⟨_, _, hAcc⟩ hEq => ?_) (fun _ _ _ _ h => h) _ m
    (aiger_pdr_prove_safe_linked_sound aigPtr aigLen cfgPtr cfgLen workPtr workCap
      aigBs cfgBs R m hA hC hAfit hWfit hm)
  obtain ⟨g, ci, hP, hProp, hI, hCo, hS, _⟩ := hAcc hEq
  exact ⟨g, ci, hP, (indInv_implies_kInduction_monitor hProp hI hCo hS).2.2⟩

/-- Canonical base-0 postcondition for zero-hint `aiger_pdr_prove_safe`. -/
@[expose] public def AigPdrBase0Post (aigBs cfgBs : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  (r = indInvAccept64 ∨ r = indInvReject64) ∧
  (r = indInvAccept64 →
    ∃ (g : Aiger19) (ci : IndInv),
      parseAiger19 aigBs = some g ∧
      ci.prop < g.badLits.size ∧
      IndInvInit g ci ∧ IndInvConsec g ci ∧ IndInvSafety g ci ∧
      g.Safe ci.prop) ∧
  (bytesMem p1 aigBs ⋆ bytesMem (p2 aigBs.length) cfgBs ⋆
    region (po aigBs.length cfgBs.length) n) m'

/-- Direct zero-wrapper base-0 `Spec6At` contract for `aigPdrLinkedMod` (`583` fns). -/
public theorem aigPdr_spec6At :
    Spec6At aigPdrLinkedEnv aigPdrLinkedMod aigerPdrProveSafeFn
      (fun _ _ _ => True) AigPdrBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun aigBs cfgBs n _ hfit => ?_⟩
  have hAt : bytesMem 0#64 (aigBs ++ cfgBs ++ List.replicate n 0)
      ((aigBs ++ cfgBs ++ List.replicate n 0).At 0#64) := by
    rw [bytesMem_eq_At _ _ (by simp; omega)]
  rw [bytesMem_append, bytesMem_append] at hAt
  have h1 : (0#64 : BitVec 64) + BitVec.ofNat 64 aigBs.length = p2 aigBs.length :=
    BitVec.zero_add _
  have h2 : (0#64 : BitVec 64) + BitVec.ofNat 64 (aigBs ++ cfgBs).length =
      po aigBs.length cfgBs.length := by
    rw [BitVec.zero_add, List.length_append]; rfl
  rw [h1, h2] at hAt
  have hreg0 : (bytesMem p1 aigBs ⋆ bytesMem (p2 aigBs.length) cfgBs ⋆
      region (po aigBs.length cfgBs.length) n ⋆ emp)
      ((aigBs ++ cfgBs ++ List.replicate n 0).At 0#64) := by
    have hr := bytesMem_to_region_frame (by simp; omega)
      (sep_cast hAt (by ac_rfl) : (bytesMem (po aigBs.length cfgBs.length) (List.replicate n 0) ⋆
        (bytesMem 0#64 aigBs ⋆ bytesMem (p2 aigBs.length) cfgBs)) _)
    rw [List.length_replicate] at hr
    simpa [p1, sep_emp] using sep_cast hr (by ac_rfl)
  have hA : aigBs.length = (p2 aigBs.length).toNat := by
    rw [p2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hC : cfgBs.length = (BitVec.ofNat 64 cfgBs.length).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hN : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hPo : (po aigBs.length cfgBs.length).toNat = aigBs.length + cfgBs.length := by
    rw [po, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hwp := aiger_pdr_prove_safe_linked_sound p1 (p2 aigBs.length) (p2 aigBs.length)
    (BitVec.ofNat 64 cfgBs.length) (po aigBs.length cfgBs.length) (BitVec.ofNat 64 n)
    aigBs cfgBs emp ((aigBs ++ cfgBs ++ List.replicate n 0).At 0#64)
    hA hC (by change 0 + aigBs.length < 2 ^ 64; omega) (by rw [hPo, hN]; omega)
    (by rw [hN]; exact hreg0)
  refine wp_mono (fun (r, ()) m' ⟨hRes, hm', hAcc⟩ => ?_) (fun _ _ _ _ h => h) _ _ hwp
  rw [hN, sep_emp] at hm'
  exact ⟨hRes, hAcc, hm'⟩

/-- Runtime-compiled `Verified6` bundle for zero-hint `aigPdrLinkedMod` (`583` fns). -/
@[expose] public def aigPdr_verified6 {P : Prog}
    (hc : FastInterp.compile aigPdrLinkedMod = .ok P) : Verified6 :=
  Verified6.ofSpec aigPdrLinked_moduleOk aigPdrLinkedMod_noExterns
    aigPdrLinkedMod_fn_mem aigPdr_spec6At hc

/-- End-to-end zero-hint unbounded safety soundness of `runFastInterpRc` on `aigPdr_verified6 hc`:
given ONLY raw AIGER 1.9 bytes `aig` (zero human-supplied invariant!), returning `20` proves
`∀ k : Nat, ¬ g.BadReachableAt ci.prop k` (`<= std3`, `0` solver WP LOC). -/
public theorem aiger_pdr_prove_safe_runFastInterpRc_sound {P : Prog}
    (hc : FastInterp.compile aigPdrLinkedMod = .ok P)
    (aig : ByteArray) (workCap : Nat)
    (hFit : aig.size + ByteArray.empty.size + workCap < USize.size)
    (h20 : runFastInterpRc (aigPdr_verified6 hc) aig ByteArray.empty workCap trivial hFit = 20) :
    ∃ (g : Aiger19) (ci : IndInv),
      parseAiger19 aig.data.toList = some g ∧
      ci.prop < g.badLits.size ∧
      IndInvInit g ci ∧ IndInvConsec g ci ∧ IndInvSafety g ci ∧
      ∀ k : Nat, ¬ g.BadReachableAt ci.prop k := by
  obtain ⟨_, _, _, _, _, hAcc, _⟩ :=
    runFastInterpRc_post (aigPdr_verified6 hc) aig ByteArray.empty workCap trivial hFit
  exact hAcc (congrArg UInt64.toBitVec h20)

/-- End-to-end zero-hint unbounded safety soundness of fused `Pack64` `runFastInterpPackedRc` on
`aigPdr_verified6 hc`: given ONLY raw AIGER 1.9 bytes `aig` (zero human-supplied invariant!),
returning `20` certifies `∀ k : Nat, ¬ g.BadReachableAt ci.prop k` (`<= std3`, `0` solver WP LOC).
-/
public theorem aiger_pdr_prove_safe_runFastInterpPackedRc_sound {P : Prog}
    (hc : FastInterp.compile aigPdrLinkedMod = .ok P)
    (pp : PackedProg) (aig : ByteArray) (workCap : Nat)
    (hFit : aig.size + ByteArray.empty.size + workCap < USize.size)
    (h20 : runFastInterpPackedRc (aigPdr_verified6 hc).fuse pp aig ByteArray.empty
      workCap trivial hFit = 20) :
    ∃ (g : Aiger19) (ci : IndInv),
      parseAiger19 aig.data.toList = some g ∧
      ci.prop < g.badLits.size ∧
      IndInvInit g ci ∧ IndInvConsec g ci ∧ IndInvSafety g ci ∧
      ∀ k : Nat, ¬ g.BadReachableAt ci.prop k := by
  obtain ⟨_, _, _, _, _, hAcc, _⟩ :=
    runFastInterpPackedRc_post (aigPdr_verified6 hc).fuse pp aig ByteArray.empty workCap
      trivial hFit
  exact hAcc (congrArg UInt64.toBitVec h20)

/-! ## 5. Standalone Wasm-SFI PDR Oracle & `paradigmC_wasmPdr_certify_sound` -/

/-- Canonical base-0 postcondition for standalone Wasm-SFI PDR sandbox `pdr_wasm_fi`. -/
@[expose] public def PdrWasmFiBase0Post (aigBs cfgBs : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  r.toNat ≤ pdrWasmMaxInv ∧
  (bytesMem p1 aigBs ⋆ bytesMem (p2 aigBs.length) cfgBs ⋆
    region (po aigBs.length cfgBs.length) n) m'

/-- Direct base-0 `Spec6At` contract for standalone `36`-fn `pdrWasmFiMod`. -/
public theorem pdrWasmFi_spec6At :
    Spec6At pdrWasmFiFullEnv pdrWasmFiMod pdrWasmFiFn
      (fun _ _ _ => True) PdrWasmFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun aigBs cfgBs n _ hfit => ?_⟩
  have hAt : bytesMem 0#64 (aigBs ++ cfgBs ++ List.replicate n 0)
      ((aigBs ++ cfgBs ++ List.replicate n 0).At 0#64) := by
    rw [bytesMem_eq_At _ _ (by simp; omega)]
  rw [bytesMem_append, bytesMem_append] at hAt
  have h1 : (0#64 : BitVec 64) + BitVec.ofNat 64 aigBs.length = p2 aigBs.length :=
    BitVec.zero_add _
  have h2 : (0#64 : BitVec 64) + BitVec.ofNat 64 (aigBs ++ cfgBs).length =
      po aigBs.length cfgBs.length := by
    rw [BitVec.zero_add, List.length_append]; rfl
  rw [h1, h2] at hAt
  have hreg0 : (bytesMem p1 aigBs ⋆ bytesMem (p2 aigBs.length) cfgBs ⋆
      region (po aigBs.length cfgBs.length) n ⋆ emp)
      ((aigBs ++ cfgBs ++ List.replicate n 0).At 0#64) := by
    have hr := bytesMem_to_region_frame (by simp; omega)
      (sep_cast hAt (by ac_rfl) : (bytesMem (po aigBs.length cfgBs.length) (List.replicate n 0) ⋆
        (bytesMem 0#64 aigBs ⋆ bytesMem (p2 aigBs.length) cfgBs)) _)
    rw [List.length_replicate] at hr
    simpa [p1, sep_emp] using sep_cast hr (by ac_rfl)
  have hA : aigBs.length = (p2 aigBs.length).toNat := by
    rw [p2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hC : cfgBs.length = (BitVec.ofNat 64 cfgBs.length).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hN : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hPo : (po aigBs.length cfgBs.length).toNat = aigBs.length + cfgBs.length := by
    rw [po, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hMod := pdrWasmFiMod_moduleOk.ofModule
  have hmem := pdrWasmFiMod_fn_mem
  have hsig : pdrWasmFiFn.sig ∈ pdrWasmFiMod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem hmem)
  have hTopSig : pdrWasmFiFn.sig ∈ pdrWasmFiWrapMod.fns.map Fn.sig :=
    List.mem_map_of_mem List.mem_cons_self
  have hSp : pdrWasmFiEnv "pdr_wasm_fi" [i64, i64, i64, i64, i64, i64] [i64]
      (p1, p2 aigBs.length, p2 aigBs.length, BitVec.ofNat 64 cfgBs.length,
        po aigBs.length cfgBs.length, BitVec.ofNat 64 n, ())
      ((aigBs ++ cfgBs ++ List.replicate n 0).At 0#64)
      (fun (r, ()) m' => PdrWasmFiBase0Post aigBs cfgBs n r m') (fun _ _ _ _ => False) :=
    ⟨aigBs, cfgBs, emp, hA, hC, by change 0 + aigBs.length < 2 ^ 64; omega,
      by rw [hPo, hN]; omega, by rw [hN]; exact hreg0,
      fun r m' hle hm' => ⟨hle, by rw [hN, sep_emp] at hm'; exact hm'⟩⟩
  exact hMod.wp_mem hmem ⟨hsig, Env.linkUnion_inr hTopSig hSp⟩

/-- Runtime-compiled `Verified6` bundle for standalone `36`-fn Wasm-SFI PDR guest `pdrWasmFiMod`. -/
@[expose] public def pdrWasmFi_verified6 {P : Prog}
    (hc : FastInterp.compile pdrWasmFiMod = .ok P) : Verified6 :=
  Verified6.ofSpec pdrWasmFiMod_moduleOk pdrWasmFiMod_noExterns
    pdrWasmFiMod_fn_mem pdrWasmFi_spec6At hc

/-- Execute the lowered Wasm-SFI IC3/PDR guest inside `FastInterp` (`Pack64`) on raw AIGER 1.9
bytes `aig`, returning the synthesized `INV1` `ByteArray` (or `ByteArray.empty` on unsafe/error). -/
@[expose] public def pdrWasmSynthesizeInv (V : Verified6) (hPre : ∀ a b n, V.Pre a b n)
    (pp : PackedProg) (aig : ByteArray) (workCap : Nat := 1179648) : ByteArray :=
  if hFit : aig.size + ByteArray.empty.size + workCap < USize.size then
    runFastInterpPackedWith V pp aig ByteArray.empty workCap (hPre _ _ _) hFit fun rc mem' =>
      let len := rc.toNat
      if len == 0 then ByteArray.empty
      else
        let wp := aig.size
        let w := ((wp + 63) / 64) * 64
        let invStart := w + 64 + pdrWasmInvOff
        mem'.extract invStart (invStart + len)
  else ByteArray.empty

/-- Public Paradigm-C certification combinator: given any untrusted Wasm-SFI PDR/IC3 oracle
`pdrOracle : ByteArray → ByteArray` (`0` solver proof LOC — e.g. `pdrWasmSynthesizeInv`),
certifying its `INV1` output with verified `aigIndInvLinkedMod` yields unbounded sequential safety
`∀ k : Nat, ¬ g.BadReachableAt ci.prop k` (`<= std3`) whenever the checker returns `20`. -/
public theorem paradigmC_wasmPdr_certify_sound {P : Prog}
    (hc : FastInterp.compile aigIndInvLinkedMod = .ok P)
    (pp : PackedProg) (pdrOracle : ByteArray → ByteArray)
    (aig : ByteArray) (workCap : Nat)
    (hFit : aig.size + (pdrOracle aig).size + workCap < USize.size)
    (h20 : runFastInterpPackedRc (aigIndInv_verified6 hc).fuse pp aig (pdrOracle aig)
      workCap trivial hFit = 20) :
    ∃ (g : Aiger19) (ci : IndInv),
      parseAiger19 aig.data.toList = some g ∧
      parseIndInv (pdrOracle aig).data.toList g.base.L = some ci ∧
      IndInvInit g ci ∧ IndInvConsec g ci ∧ IndInvSafety g ci ∧
      ∀ k : Nat, ¬ g.BadReachableAt ci.prop k := by
  obtain ⟨g, ci, hP, hCi, hI, hCo, hS, hSafe⟩ :=
    aigIndInv_runFastInterpPackedRc_sound hc pp aig (pdrOracle aig) workCap hFit h20
  exact ⟨g, ci, hP, hCi, hI, hCo, hS, hSafe⟩

end LeanQbe.T.Examples.Cec.IndInv.WasmPdr
