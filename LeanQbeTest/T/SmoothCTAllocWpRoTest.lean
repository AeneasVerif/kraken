/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.WP
import LeanQbe.T.Rodata
import LeanQbe.T.RodataLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.CT.SmoothCT
import LeanQbe.T.CT.SmoothCTAlloc
import LeanQbe.T.StepSimp
import LeanQbe.T.LegalCheck1a
import LeanQbe.T.LegalPassKit
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# SmoothCT-Alloc (`BSSL-M4a`), `wpRo` `.stackalloc` (`P1-12`), & Kit Hygiene (`P1-20..23`) Tests

Verifies all three prerequisites end-to-end with `<= std3` (`#assert_std3`):
1. **Audit R87 `P1-12` (`WP.lean:130-143`):** `Func.wpRo` on `roMixStackFn`, combining `SA-4`
   `.stackalloc 16 8` + `RO-5` `.roAddr` `.rodata` loads + local stack stores + RAII zeroization
   (previously provably `False` without `(bs.At p).inter ro.mem = ∅`).
2. **`BSSL-M4a` (`BF-3` Unblocker, `CT/SmoothCTAlloc.lean`):**
   - `Func.IsSmoothCTAlloc` on `ctScratchMixZeroizeFn` (32-byte local stack scratch + branchless
     secret mix + full RAII constant-time zeroization) with `to_wp`,
     `smoothCTAlloc_noninterference`, and `to_wpCt_exists_bases`.
   - Compositional nested-callee `outerStackCallerFn` (`allocCount = 2`, `Δbs = [p₁, p₂]`).
   - Exact zero-alloc equivalence (`to_isSmoothCTAlloc_of_noStackAlloc` /
     `to_isSmoothCT_of_zeroAlloc`) on `ctSelectEq0`.
   - Negative anti-leakage rejection (`secret_stack_index_not_isSmoothCTAlloc`).
3. **Audit R87 `P1-20..P1-23` Regressions:**
   - `@[t_step_simp ↓]` firing of `wp_denote_*` / `wpRo_denote_*` on symbolic arguments (`P1-20`).
   - `cast_eq` reduction of `opc_cmp` / `opc_blend` (+ `blendV_pair`) / `opc_fcmp` (`P1-22`).
   - `@[t_step_simp ↓]` firing of `LegalPassKit.TFlat.isLegal_jump_eq_true` with `LegalCheck1a`
     imported (`P1-23`).
   - `CpcWpKit` macro namespace isolation (`"rlen"` does not leak into `Cpc.CheckCore.Proofs`,
     and opt-in `open scoped CpcWpKit` works cleanly, `P1-21`).
-/

set_option autoImplicit false

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.CT

namespace LeanQbeTest.T.SmoothCTAllocWpRoTest

/-! ## 1. Audit R87 `P1-12`: `Func.wpRo` Combining `.stackalloc` + `.roAddr` Load -/

/-- Two 64-bit round constants stored in `.rodata` (8-byte aligned, 16 bytes total). -/
def kRoundVals : List UInt64 :=
  [0x428A2F9871374491, 0xB5C0FBCFE9B5DBA5]

def kRoundDef : RodataDef :=
  RodataDef.ofU64s "k_round_consts" kRoundVals (align := 8)

def kRound0 : BitVec 64 := 0x428A2F9871374491#64
def kRound1 : BitVec 64 := 0xB5C0FBCFE9B5DBA5#64

/-- Function combining `SA-4` `.stackalloc 16 8` + `RO-5` `.roAddr "k_round_consts"` loads +
local stack scratch read/write + RAII constant-time zeroization. -/
def roMixStackFn : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .stackalloc 16 8 (ts := [i64])
      (fun p done =>
        .roAddr "k_round_consts" fun roP =>
        .load i64 (.var roP) fun k0 =>
        .let_ (op2 (.add i64) (.var roP) (.imm 8#64)) fun (roP8, ()) =>
        .load i64 (.var roP8) fun k1 =>
        .let_ (op2 (.xor i64) (.var x) (.var k0)) fun (w0, ()) =>
        .let_ (op2 (.add i64) (.var x) (.var k1)) fun (w1, ()) =>
        .store (.var w0) (.var p) <|
        .let_ (op2 (.add i64) (.var p) (.imm 8#64)) fun (p8, ()) =>
        .store (.var w1) (.var p8) <|
        .load i64 (.var p) fun r0 =>
        .load i64 (.var p8) fun r1 =>
        .let_ (op2 (.xor i64) (.var r0) (.var r1)) fun (out, ()) =>
        .store (t := i64) (.imm 0#64) (.var p) <|
        .store (t := i64) (.imm 0#64) (.var p8) <|
        .jump done (.var out, ()))
      (fun (res, ()) => .ret (.var res, ()))

theorem roMixStackFn_wf : roMixStackFn.Wf := by t_wf_reify

private theorem loadVal_kRound_0 (roP : BitVec 64) :
    loadVal (kRoundDef.evalBytes.At roP) i64 roP = some kRound0 := by
  have hlen : kRoundDef.evalBytes.length ≤ 2 ^ 64 := by decide
  have hbytes : ∀ (k : Nat), k < 8 →
      (kRoundDef.evalBytes.At roP).get? (roP + BitVec.ofNat 64 k) = kRoundDef.evalBytes[k]? :=
    fun k hk => get?_At_idx kRoundDef.evalBytes roP k (by omega) hlen
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i64) = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, hbytes 0 (by omega), hbytes 1 (by omega),
    hbytes 2 (by omega), hbytes 3 (by omega), hbytes 4 (by omega), hbytes 5 (by omega),
    hbytes 6 (by omega), hbytes 7 (by omega)]
  decide

private theorem loadVal_kRound_1 (roP : BitVec 64) :
    loadVal (kRoundDef.evalBytes.At roP) i64 (roP + 8#64) = some kRound1 := by
  have hlen : kRoundDef.evalBytes.length ≤ 2 ^ 64 := by decide
  have hbytes : ∀ (k : Nat), k < 8 →
      (kRoundDef.evalBytes.At roP).get? (roP + 8#64 + BitVec.ofNat 64 k) =
        kRoundDef.evalBytes[8 + k]? := fun k hk => by
    have hadd : roP + 8#64 + BitVec.ofNat 64 k = roP + BitVec.ofNat 64 (8 + k) := by
      rw [BitVec.add_assoc]
      change roP + (BitVec.ofNat 64 8 + BitVec.ofNat 64 k) = roP + BitVec.ofNat 64 (8 + k)
      rw [← BitVec.ofNat_add]
    rw [hadd]
    exact get?_At_idx kRoundDef.evalBytes roP (8 + k) (by omega) hlen
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i64) = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, hbytes 0 (by omega), hbytes 1 (by omega),
    hbytes 2 (by omega), hbytes 3 (by omega), hbytes 4 (by omega), hbytes 5 (by omega),
    hbytes 6 (by omega), hbytes 7 (by omega)]
  decide

/-- Audit R87 `P1-12` witness: `roMixStackFn` (combining `.stackalloc 16 8` + `.roAddr` loads +
RAII zeroization) satisfies `Func.wpRo` for EVERY conforming `ro : RoState` and disjoint `m`! -/
theorem roMixStackFn_wpRo {ro : RoState} {roP : BitVec 64} {Rro : Mem 64 → Prop}
    (hAddr : ro.addr "k_round_consts" = some roP)
    (hRoMem : (Eq (kRoundDef.evalBytes.At roP) ⋆ Rro) ro.mem)
    (Γ : Env) (x : BitVec 64) {m : Mem 64} (hDisjM : m.inter ro.mem = ∅) :
    Func.wpRo ro Γ roMixStackFn (x, ()) m
      (fun (res, ()) m' => res = (x ^^^ kRound0) ^^^ (x + kRound1) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  dsimp only [Func.wpRo, roMixStackFn, wpRo]
  refine ⟨checkStackAllocOk_iff.mp rfl, fun p seg hal hlen hDisjSeg m_all hm_all done hdone => ?_⟩
  have hDisjAll : m_all.inter ro.mem = ∅ :=
    inter_ro_empty_of_sep_bytes hDisjM hm_all hDisjSeg
  have hreg0 : (Eq m ⋆ region p (8 * 2)) m_all :=
    Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => ⟨seg, hlen, h.symm⟩) hm_all
  rw [sep_comm] at hreg0
  obtain ⟨m_seg, m_m, hu0, hd0, hreg_seg, rfl⟩ := sep_iff.mp hreg0
  obtain ⟨xs, hxs_len, harr0⟩ := region_to_array64 2 (by decide) hreg_seg
  have hm_arr : (array64 p xs ⋆ Eq m) m_all := sep_iff.mpr ⟨m_seg, m, hu0, hd0, harr0, rfl⟩
  have hro0 : loadVal (roLoadMem ro.mem m_all) i64 roP = some kRound0 :=
    loadVal_roLoadMem_of_sep_ro hDisjAll hRoMem (loadVal_kRound_0 roP)
  have hro1 : loadVal (roLoadMem ro.mem m_all) i64 (roP + 8#64) = some kRound1 :=
    loadVal_roLoadMem_of_sep_ro hDisjAll hRoMem (loadVal_kRound_1 roP)
  dsimp only [wpRo, op2, Op.wp, OpCode.wp, vals, Arg.val, i64, lift2]
  refine ⟨roP, hAddr, kRound0, hro0, kRound1, hro1, ?_⟩
  have ⟨hok0, hm1⟩ := store_array64 (x ^^^ kRound0) (i := 0) (by omega) hm_arr
  have hp0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
  rw [hp0] at hok0 hm1
  refine ⟨hok0, ?_⟩
  have ⟨hok1, hm2⟩ := store_array64 (x + kRound1) (i := 1) (by simp [hxs_len]) hm1
  have hp8 : p + BitVec.ofNat 64 (8 * 1) = p + 8#64 := rfl
  rw [hp8] at hok1 hm2
  refine ⟨hok1, ?_⟩
  have hld0 : loadVal (storeMem (storeMem m_all i64 p (x ^^^ kRound0)) i64 (p + 8#64) (x + kRound1))
      i64 p = some (x ^^^ kRound0) := by
    have hl := loadVal_array64 (i := 0) (by simp [hxs_len]) hm2
    simpa [hp0, List.getElem_set] using hl
  have hld1 : loadVal (storeMem (storeMem m_all i64 p (x ^^^ kRound0)) i64 (p + 8#64) (x + kRound1))
      i64 (p + 8#64) = some (x + kRound1) := by
    have hl := loadVal_array64 (i := 1) (by simp [hxs_len]) hm2
    simpa [hp8, List.getElem_set] using hl
  refine ⟨x ^^^ kRound0, loadVal_roLoadMem_of_mem hld0,
    x + kRound1, loadVal_roLoadMem_of_mem hld1, ?_⟩
  have ⟨hokZ0, hm3⟩ := store_array64 0#64 (i := 0) (by simp [hxs_len]) hm2
  rw [hp0] at hokZ0 hm3
  refine ⟨hokZ0, ?_⟩
  have ⟨hokZ1, hm4⟩ := store_array64 0#64 (i := 1) (by simp [hxs_len]) hm3
  rw [hp8] at hokZ1 hm4
  refine ⟨hokZ1, hdone ((x ^^^ kRound0) ^^^ (x + kRound1), ()) _ ⟨m, ?_, rfl, rfl⟩⟩
  rw [sep_comm]
  refine Std.ExtHashMap.sep_mono (fun _ ha => ?_) (fun _ h => h) hm4
  have hlen4 :
      ((((xs.set 0 (x ^^^ kRound0)).set 1 (x + kRound1)).set 0 0#64).set 1 0#64).length = 2 := by
    simp [hxs_len]
  simpa [hlen4] using array64_to_region (by rw [hlen4]; decide) ha

/-! ## 2. `BSSL-M4a`: `Func.IsSmoothCTAlloc` on Stack-Allocated Crypto Scratch + RAII Zeroization -/

/-- Pure specification of `ctScratchMixZeroizeFn` over two secret 64-bit words. -/
def ctScratchMixSpec (k s : BitVec 64) : BitVec 64 :=
  let w0 := k ^^^ s
  let w1 := w0.rotateLeft 13
  let w2 := (w0 + w1) ^^^ 0x9E3779B97F4A7C15#64
  let w3 := w2.rotateLeft 7
  w0 ^^^ w1 ^^^ w2 ^^^ w3

/-- Crypto-scratch function allocating a local 32-byte buffer (`4 × u64`) via `.stackalloc 32 8`,
computing a branchless constant-time mix in scratch memory, reading back the 4 words, performing
full RAII constant-time zeroization of all 32 bytes, and returning the digest. -/
def ctScratchMixZeroizeFn : Func [i64, i64] [i64] :=
  fun _ _ (k, s, ()) =>
    .stackalloc 32 8 (ts := [i64])
      (fun p done =>
        .let_ (op2 (.xor i64) (.var k) (.var s)) fun (w0, ()) =>
        .let_ (op2 (.rotl i64) (.var w0) (.imm 13#64)) fun (w1, ()) =>
        .let_ (op2 (.add i64) (.var w0) (.var w1)) fun (t0, ()) =>
        .let_ (op2 (.xor i64) (.var t0) (.imm 0x9E3779B97F4A7C15#64)) fun (w2, ()) =>
        .let_ (op2 (.rotl i64) (.var w2) (.imm 7#64)) fun (w3, ()) =>
        .let_ (op2 (.add i64) (.var p) (.imm 8#64)) fun (p8, ()) =>
        .let_ (op2 (.add i64) (.var p) (.imm 16#64)) fun (p16, ()) =>
        .let_ (op2 (.add i64) (.var p) (.imm 24#64)) fun (p24, ()) =>
        .store (.var w0) (.var p) <|
        .store (.var w1) (.var p8) <|
        .store (.var w2) (.var p16) <|
        .store (.var w3) (.var p24) <|
        .load i64 (.var p) fun r0 =>
        .load i64 (.var p8) fun r1 =>
        .load i64 (.var p16) fun r2 =>
        .load i64 (.var p24) fun r3 =>
        .let_ (op2 (.xor i64) (.var r0) (.var r1)) fun (a0, ()) =>
        .let_ (op2 (.xor i64) (.var a0) (.var r2)) fun (a1, ()) =>
        .let_ (op2 (.xor i64) (.var a1) (.var r3)) fun (out, ()) =>
        .store (t := i64) (.imm 0#64) (.var p) <|
        .store (t := i64) (.imm 0#64) (.var p8) <|
        .store (t := i64) (.imm 0#64) (.var p16) <|
        .store (t := i64) (.imm 0#64) (.var p24) <|
        .jump done (.var out, ()))
      (fun (res, ()) => .ret (.var res, ()))

theorem ctScratchMixZeroizeFn_wf : ctScratchMixZeroizeFn.Wf := by t_wf_reify

/-- Deterministic public leakage trace of `ctScratchMixZeroizeFn` parameterized solely by the
single allocated stack base `p` (`Δbs = [p]`). Zero secret dependence! -/
def ctScratchMixLeak : List (BitVec 64) → LeakTrace
  | [p] =>
      [ .store i64 p, .store i64 (p + 8#64), .store i64 (p + 16#64), .store i64 (p + 24#64),
        .load i64 p, .load i64 (p + 8#64), .load i64 (p + 16#64), .load i64 (p + 24#64),
        .store i64 p, .store i64 (p + 8#64), .store i64 (p + 16#64), .store i64 (p + 24#64),
        .retFn ]
  | _ => []

/-- `BSSL-M4a` witness: `ctScratchMixZeroizeFn` satisfies `Func.IsSmoothCTAlloc` with
`allocCount = 1`, exact functional correctness, full RAII zeroization, and zero secret leakage! -/
theorem ctScratchMixZeroizeFn_isSmoothCTAlloc (prof : DoitProfile) (Γ : WpEnvG AllocWorld)
    (m₀ : Mem 64) :
    Func.IsSmoothCTAlloc (Pub := Unit) (Sec := BitVec 64 × BitVec 64) prof Γ ctScratchMixZeroizeFn
      (fun _ (k, s) => (k, s, ()))
      (fun _ _ => m₀)
      (fun _ _ => True)
      (fun _ (k, s) (res, ()) m' => res = ctScratchMixSpec k s ∧ m' = m₀)
      (fun _ => 1)
      (fun _ Δbs => ctScratchMixLeak Δbs) := by
  rintro ⟨⟩ ⟨k, s⟩ tr₀ bs₀ _
  dsimp only [Func.wpCtAlloc, Func.wpGen, ctScratchMixZeroizeFn]
  refine wpCtAlloc_stackalloc (checkStackAllocOk_iff.mp rfl)
    fun p seg hal hlen m_all hm_all done hdone => ?_
  have hreg0 : (Eq m₀ ⋆ region p (8 * 4)) m_all :=
    Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => ⟨seg, hlen, h.symm⟩) hm_all
  rw [sep_comm] at hreg0
  obtain ⟨m_seg, m_m, hu0, hd0, hreg_seg, rfl⟩ := sep_iff.mp hreg0
  obtain ⟨xs, hxs_len, harr0⟩ := region_to_array64 4 (by decide) hreg_seg
  have hm_arr : (array64 p xs ⋆ Eq m₀) m_all := sep_iff.mpr ⟨m_seg, m₀, hu0, hd0, harr0, rfl⟩
  dsimp only [wpGen, op2, Op.wp, OpCode.wp, vals, Arg.val, i64, lift2,
    ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases, OpCode.leakEvents]
  have hp0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
  have hp1 : p + BitVec.ofNat 64 (8 * 1) = p + 8#64 := rfl
  have hp2 : p + BitVec.ofNat 64 (8 * 2) = p + 16#64 := rfl
  have hp3 : p + BitVec.ofNat 64 (8 * 3) = p + 24#64 := rfl
  let w0 := k ^^^ s
  let w1 := w0.rotateLeft ((13#64).toNat % 64)
  let w2 := (w0 + w1) ^^^ 0x9E3779B97F4A7C15#64
  let w3 := w2.rotateLeft ((7#64).toNat % 64)
  have ⟨hok0, hm1⟩ := store_array64 w0 (i := 0) (by omega) hm_arr
  rw [hp0] at hok0 hm1; refine ⟨hok0, ?_⟩
  have ⟨hok1, hm2⟩ := store_array64 w1 (i := 1) (by simp [hxs_len]) hm1
  rw [hp1] at hok1 hm2; refine ⟨hok1, ?_⟩
  have ⟨hok2, hm3⟩ := store_array64 w2 (i := 2) (by simp [hxs_len]) hm2
  rw [hp2] at hok2 hm3; refine ⟨hok2, ?_⟩
  have ⟨hok3, hm4⟩ := store_array64 w3 (i := 3) (by simp [hxs_len]) hm3
  rw [hp3] at hok3 hm4; refine ⟨hok3, ?_⟩
  have hld0 := loadVal_array64 (i := 0) (by simp [hxs_len]) hm4
  have hld1 := loadVal_array64 (i := 1) (by simp [hxs_len]) hm4
  have hld2 := loadVal_array64 (i := 2) (by simp [hxs_len]) hm4
  have hld3 := loadVal_array64 (i := 3) (by simp [hxs_len]) hm4
  simp only [hp0, hp1, hp2, hp3, List.getElem_set] at hld0 hld1 hld2 hld3
  refine ⟨w0, hld0, w1, hld1, w2, hld2, w3, hld3, ?_⟩
  have ⟨hz0, hmz1⟩ := store_array64 0#64 (i := 0) (by simp [hxs_len]) hm4
  rw [hp0] at hz0 hmz1; refine ⟨hz0, ?_⟩
  have ⟨hz1, hmz2⟩ := store_array64 0#64 (i := 1) (by simp [hxs_len]) hmz1
  rw [hp1] at hz1 hmz2; refine ⟨hz1, ?_⟩
  have ⟨hz2, hmz3⟩ := store_array64 0#64 (i := 2) (by simp [hxs_len]) hmz2
  rw [hp2] at hz2 hmz3; refine ⟨hz2, ?_⟩
  have ⟨hz3, hmz4⟩ := store_array64 0#64 (i := 3) (by simp [hxs_len]) hmz3
  rw [hp3] at hz3 hmz4; refine ⟨hz3, hdone (w0 ^^^ w1 ^^^ w2 ^^^ w3, ()) _ _ ⟨m₀, ?_, ?_⟩⟩
  · rw [sep_comm]
    refine Std.ExtHashMap.sep_mono (fun _ ha => ?_) (fun _ h => h) hmz4
    have hlenZ :
        ((((((((xs.set 0 w0).set 1 w1).set 2 w2).set 3 w3).set 0 0#64).set 1 0#64).set 2 0#64).set 3
          0#64).length = 4 := by simp [hxs_len]
    simpa [hlenZ] using array64_to_region (by rw [hlenZ]; decide) ha
  · dsimp only [wpGen, vals, Arg.val, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
      ObsSem.stackAllocBases]
    refine ⟨⟨rfl, rfl⟩, [p], rfl, rfl, ?_⟩
    simp only [ctScratchMixLeak, List.append_nil, List.append_assoc, List.cons_append,
      List.nil_append]

/-- Direct projection of `ctScratchMixZeroizeFn_isSmoothCTAlloc` to standard `Func.wp`. -/
theorem ctScratchMixZeroizeFn_to_wp (Γ₀ : Env) (m₀ : Mem 64) (k s : BitVec 64) :
    ctScratchMixZeroizeFn.wp Γ₀ (k, s, ()) m₀
      (fun (res, ()) m' => res = ctScratchMixSpec k s ∧ m' = m₀)
      (fun _ _ _ _ => False) :=
  Func.IsSmoothCTAlloc.to_wp
    (Pub := Unit) (Sec := BitVec 64 × BitVec 64)
    (mkArgs := fun _ (k, s) => (k, s, ()))
    (mkMem := fun _ _ => m₀)
    (valid := fun _ _ => True)
    (funcPost := fun _ (k, s) (res, ()) m' => res = ctScratchMixSpec k s ∧ m' = m₀)
    ctScratchMixZeroizeFn_wf
    (ctScratchMixZeroizeFn_isSmoothCTAlloc .portable (WpEnvG.ignoreAllocWorld Γ₀) m₀)
    (pub := ()) (sec := (k, s)) trivial

/-- Two-run noninterference corollary for `ctScratchMixZeroizeFn` across arbitrary secrets. -/
theorem ctScratchMixZeroizeFn_noninterference (prof : DoitProfile) (Γ : WpEnvG AllocWorld)
    (m₀ : Mem 64) (sec₁ sec₂ : BitVec 64 × BitVec 64) :
    ∃ (cnt : Nat) (L : List (BitVec 64) → LeakTrace),
      ctScratchMixZeroizeFn.wpCtAlloc prof Γ (sec₁.1, sec₁.2, ()) m₀ ([], [])
        (fun (res, ()) m' w' => (res = ctScratchMixSpec sec₁.1 sec₁.2 ∧ m' = m₀) ∧
          ∃ Δbs, w'.2 = [] ++ Δbs ∧ Δbs.length = cnt ∧ w'.1 = [] ++ L Δbs)
        (fun _ _ _ _ _ => False) ∧
      ctScratchMixZeroizeFn.wpCtAlloc prof Γ (sec₂.1, sec₂.2, ()) m₀ ([], [])
        (fun (res, ()) m' w' => (res = ctScratchMixSpec sec₂.1 sec₂.2 ∧ m' = m₀) ∧
          ∃ Δbs, w'.2 = [] ++ Δbs ∧ Δbs.length = cnt ∧ w'.1 = [] ++ L Δbs)
        (fun _ _ _ _ _ => False) :=
  Func.smoothCTAlloc_noninterference (ctScratchMixZeroizeFn_isSmoothCTAlloc prof Γ m₀)
    (pub := ()) trivial trivial [] []

/-! ### 2b. Compositional Nested-Callee `stackalloc` (`allocCount = 2`, `Δbs = [p₁, p₂]`) -/

/-- Caller allocating its own 8-byte stack slot `p₁`, calling `"ct_scratch_mix"` (which allocates
a 32-byte buffer `p₂`), reloading from `p₁`, RAII-zeroizing `p₁`, and returning the XOR. -/
def outerStackCallerFn : Func [i64, i64] [i64] :=
  fun _ _ (k, s, ()) =>
    .stackalloc 8 8 (ts := [i64])
      (fun p₁ done =>
        .store (.var k) (.var p₁) <|
        .call "ct_scratch_mix" (as := [i64, i64]) (bs := [i64]) (.var k, .var s, ()) fun (d, ()) =>
        .load i64 (.var p₁) fun k' =>
        .let_ (op2 (.xor i64) (.var d) (.var k')) fun (out, ()) =>
        .store (t := i64) (.imm 0#64) (.var p₁) <|
        .jump done (.var out, ()))
      (fun (res, ()) => .ret (.var res, ()))

theorem outerStackCallerFn_wf : outerStackCallerFn.Wf := by t_wf_reify

/-- Compositional environment binding `"ct_scratch_mix"` to its `IsSmoothCTAlloc` contract. -/
def ctScratchMixEnv (prof : DoitProfile) : WpEnvG AllocWorld where
  call f as bs args m w Q X :=
    if h : f = "ct_scratch_mix" ∧ as = [i64, i64] ∧ bs = [i64] then
      by
        rcases h with ⟨_, rfl, rfl⟩
        exact ctScratchMixZeroizeFn.wpCtAlloc prof WpEnvG.empty args m w Q X
    else
      False

def outerStackCallerLeak : List (BitVec 64) → LeakTrace
  | [p₁, p₂] =>
      [ .store i64 p₁, .call "ct_scratch_mix" ] ++ ctScratchMixLeak [p₂] ++
      [ .load i64 p₁, .store i64 p₁, .retFn ]
  | _ => []

private theorem wpCtAlloc_store_step {prof : DoitProfile} {Γ : WpEnvG AllocWorld} {rs : List Ty}
    {Q : PostG AllocWorld rs} {X : XPostG AllocWorld} {t : Ty} {v : Arg Val t} {a : Arg Val i64}
    {k : Expr Val (ContG AllocWorld) rs} {m : Mem 64} {tr : LeakTrace} {bs : List (BitVec 64)}
    (hok : storeOk m t a.val)
    (hk : wpGen (ObsSem.ctAlloc prof) Γ Q X k (storeMem m t a.val v.val)
      (tr ++ [.store t a.val], bs)) :
    wpGen (ObsSem.ctAlloc prof) Γ Q X (.store v a k) m (tr, bs) :=
  ⟨hok, hk⟩

/-- Compositional `Func.IsSmoothCTAlloc` proof spanning TWO stack allocations (`p₁` in caller,
`p₂` in callee `"ct_scratch_mix"`), proving `allocCount = 2` and `Δbs = [p₁, p₂]`. -/
theorem outerStackCallerFn_isSmoothCTAlloc (prof : DoitProfile) (m₀ : Mem 64) :
    Func.IsSmoothCTAlloc (Pub := Unit) (Sec := BitVec 64 × BitVec 64) prof
      (ctScratchMixEnv prof) outerStackCallerFn
      (fun _ (k, s) => (k, s, ()))
      (fun _ _ => m₀)
      (fun _ _ => True)
      (fun _ (k, s) (res, ()) m' => res = ctScratchMixSpec k s ^^^ k ∧ m' = m₀)
      (fun _ => 2)
      (fun _ Δbs => outerStackCallerLeak Δbs) := by
  rintro ⟨⟩ ⟨k, s⟩ tr₀ bs₀ _
  dsimp only [Func.wpCtAlloc, Func.wpGen, outerStackCallerFn]
  refine wpCtAlloc_stackalloc (checkStackAllocOk_iff.mp rfl)
    fun p₁ seg hal hlen m_all hm_all done hdone => ?_
  have hreg0 : (Eq m₀ ⋆ region p₁ (8 * 1)) m_all :=
    Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => ⟨seg, hlen, h.symm⟩) hm_all
  rw [sep_comm] at hreg0
  obtain ⟨m_seg, m_m, hu0, hd0, hreg_seg, rfl⟩ := sep_iff.mp hreg0
  obtain ⟨xs, hxs_len, harr0⟩ := region_to_array64 1 (by decide) hreg_seg
  have hm_arr : (array64 p₁ xs ⋆ Eq m₀) m_all := sep_iff.mpr ⟨m_seg, m₀, hu0, hd0, harr0, rfl⟩
  have hp0 : p₁ + BitVec.ofNat 64 (8 * 0) = p₁ := by simp
  have ⟨hok0, hm1⟩ := store_array64 k (i := 0) (by omega) hm_arr
  rw [hp0] at hok0 hm1
  refine wpCtAlloc_store_step hok0 ?_
  let m₁ := storeMem m_all i64 p₁ k
  refine wpCtAlloc_call_alloc (bs := [i64])
    (calPost := fun (d, ()) m' => d = ctScratchMixSpec k s ∧ m' = m₁)
    (calCount := 1) (calLeak := ctScratchMixLeak) ?_ ?_
  · dsimp only [ctScratchMixEnv, vals, Arg.val]
    simp only [and_self, ↓reduceDIte]
    exact ctScratchMixZeroizeFn_isSmoothCTAlloc prof WpEnvG.empty m₁ () (k, s)
      ((tr₀ ++ [.store i64 p₁]) ++ [.call "ct_scratch_mix"]) (bs₀ ++ [p₁]) trivial
  · rintro ⟨d, ⟨⟩⟩ m' Δcal ⟨rfl, rfl⟩ hlenCal
    rcases List.length_eq_one_iff.mp hlenCal with ⟨p₂, rfl⟩
    dsimp only [wpGen, op2, Op.wp, OpCode.wp, vals, Arg.val, i64, lift2,
      ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases, OpCode.leakEvents]
    have hld0 : loadVal m₁ i64 p₁ = some k := by
      have hl := loadVal_array64 (i := 0) (by simp [hxs_len]) hm1
      simpa [hp0, List.getElem_set] using hl
    refine ⟨k, hld0, ?_⟩
    have ⟨hz0, hmz1⟩ := store_array64 0#64 (i := 0) (by simp [hxs_len]) hm1
    rw [hp0] at hz0 hmz1
    refine ⟨hz0, hdone (ctScratchMixSpec k s ^^^ k, ()) _ _ ⟨m₀, ?_, ?_⟩⟩
    · rw [sep_comm]
      refine Std.ExtHashMap.sep_mono (fun _ ha => ?_) (fun _ h => h) hmz1
      have hlenZ : ((xs.set 0 k).set 0 0#64).length = 1 := by simp [hxs_len]
      simpa [hxs_len] using array64_to_region (by rw [hlenZ]; decide) ha
    · dsimp only [wpGen, vals, Arg.val, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
        ObsSem.stackAllocBases]
      refine ⟨⟨rfl, rfl⟩, [p₁, p₂], by simp [List.append_assoc], rfl, ?_⟩
      simp only [outerStackCallerLeak, List.append_nil, List.append_assoc, List.cons_append,
        List.nil_append]

/-! ### 2c. Exact Zero-Alloc Equivalence & Negative Anti-Leakage Counterexample -/

theorem ctSelectEq0_noStackAlloc : ctSelectEq0.NoStackAlloc :=
  fun _ => .let_ fun _ => .let_ fun _ => .ret

theorem ctSelectEq0_smoothCTAlloc_roundtrip (prof : DoitProfile) (Γ : WpEnvG LeakTrace)
    (m₀ : Mem 64) :
    Func.IsSmoothCT (Pub := BitVec 64 × BitVec 64) (Sec := BitVec 64) prof Γ ctSelectEq0
      (fun (a, b) sec => (sec, a, b, ()))
      (fun _ _ => m₀)
      (fun _ _ => True)
      (fun (a, b) sec (r, ()) m' => r = (if sec == 0#64 then a else b) ∧ m' = m₀)
      (fun _ => [.retFn]) :=
  (Func.IsSmoothCT.to_isSmoothCTAlloc_of_noStackAlloc ctSelectEq0_wf ctSelectEq0_noStackAlloc
    (ctSelectEq0_isSmoothCT prof Γ m₀)).to_isSmoothCT_of_zeroAlloc ctSelectEq0_wf (fun _ => rfl)

theorem leakyStackIdx_rejected (prof : DoitProfile) (allocCount : Unit → Nat)
    (pubLeak : Unit → List (BitVec 64) → LeakTrace) :
    ¬ Func.IsSmoothCTAlloc (Pub := Unit) (Sec := BitVec 64) prof WpEnvG.empty leakyStackIdxFn
        (fun _ sec => (sec, ())) (fun _ _ => ∅)
        (fun _ sec => sec = 0#64 ∨ sec = 8#64)
        (fun _ _ _ _ => True) allocCount pubLeak :=
  secret_stack_index_not_isSmoothCTAlloc prof WpEnvG.empty allocCount pubLeak

/-! ## 3. Audit R87 `P1-20..P1-23`: `StepSimp`, `LegalPassKit`, & `CpcWpKit` Regressions -/

/-- `P1-20` regression: `@[t_step_simp ↓]` fires `wp_denote_let_op1` and `wpRo_denote_let_op2`
on symbolic arguments without being shadowed by `denote_let`. -/
theorem stepSimp_wp_denote_fires (Γ : Env) (ro : RoState) (Q : Post [i64]) (X : XPost)
    (a b : Arg K i64) (k : TFlat [i64]) (vs : List ((t : Ty) × Val t))
    (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64) :
    (wp Γ Q X (denote Val Cont (.let_ (op1 (.neg i64) a) k) vs ls) m =
      match denoteArg vs a with
      | some va => wp Γ Q X (denote Val Cont k (⟨i64, -va.val⟩ :: vs) ls) m
      | none => False) ∧
    (wpRo ro Γ Q X (denote Val Cont (.let_ (op2 (.xor i64) a b) k) vs ls) m =
      match denoteArg vs a, denoteArg vs b with
      | some va, some vb =>
        wpRo ro Γ Q X (denote Val Cont k (⟨i64, va.val ^^^ vb.val⟩ :: vs) ls) m
      | _, _ => False) := by
  constructor
  · simp only [t_step_simp]
    cases denoteArg vs a <;> rfl
  · simp only [t_step_simp]
    cases denoteArg vs a <;> cases denoteArg vs b <;> rfl

/-- `P1-22` regression: `simp only [t_step_simp]` reduces `opc_cmp`, `opc_fcmp`, and `opc_blend`
on `.pair s u` all the way through `blendV_pair` with zero stuck `cast` wrappers. -/
theorem stepSimp_opc_cast_reduces (s u : Ty)
    (c : Val (.pair s.mask u.mask)) (a b : Val (.pair s u))
    (x y : BitVec 64) (fx fy : BitVec 64)
    (postB : Tup Val [.pair s u] → Prop)
    (postC : Tup Val [.bool] → Prop) :
    (OpCode.wp (.blend (.pair s u) (.pair s.mask u.mask) rfl) (c, a, b, ()) postB =
      postB ((blendV s c.1 a.1 b.1, blendV u c.2 a.2 b.2), ())) ∧
    (OpCode.wp (.cmp .eq i64 .bool rfl) (x, y, ()) postC =
      postC (CmpOp.evalBits .eq x y, ())) ∧
    (OpCode.wp (.fcmp .eq f64 .bool rfl) (fx, fy, ()) postC =
      postC (liftFCmp .eq f64 fx fy, ())) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [t_step_simp]

/-- `P1-23` regression: with BOTH `LegalCheck1a` and `LegalPassKit` imported, `simp [t_step_simp]`
fires `LegalPassKit.TFlat.isLegal_jump_eq_true` cleanly (yielding `listGet? Δ j = some ts`). -/
theorem legalPassKit_isLegal_jump_fires (target : LegalTarget) (Γ : List (Ty × VarKind))
    (Δ : List (List Ty)) (rs ts : List Ty) (j : Nat) (args : Tup (Arg K) ts) :
    (TFlat.jump (rs := rs) j args).isLegal target Γ Δ = true ↔
      target.isLegalSig ts = true ∧ listGet? Δ j = some ts ∧ checkLegalArgs Γ args = true := by
  simp [t_step_simp]

/-! ## 4. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 roMixStackFn_wf
#assert_std3 roMixStackFn_wpRo
#assert_std3 ctScratchMixZeroizeFn_wf
#assert_std3 ctScratchMixZeroizeFn_isSmoothCTAlloc
#assert_std3 ctScratchMixZeroizeFn_to_wp
#assert_std3 ctScratchMixZeroizeFn_noninterference
#assert_std3 outerStackCallerFn_wf
#assert_std3 outerStackCallerFn_isSmoothCTAlloc
#assert_std3 ctSelectEq0_smoothCTAlloc_roundtrip
#assert_std3 leakyStackIdx_rejected
#assert_std3 stepSimp_wp_denote_fires
#assert_std3 stepSimp_opc_cast_reduces
#assert_std3 legalPassKit_isLegal_jump_fires

end LeanQbeTest.T.SmoothCTAllocWpRoTest

/-! ## 5. Audit R87 `P1-21`: `CpcWpKit` Scoped Macro Isolation Regression -/

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

/-- `P1-21` regression: importing `CpcWpKit` into `Cpc.CheckCore.Proofs` does NOT leak `"rlen"`
as a term keyword, so `rlen` remains an ordinary variable identifier. -/
theorem cpcWpKit_no_rlen_leak (rlen : Nat) : rlen + 0 = rlen := by
  omega

section OptInCpcWpKit
open scoped CpcWpKit

/-- Opting in via `open scoped CpcWpKit` activates the scoped macro kit cleanly. -/
theorem cpcWpKit_opt_in_rlen (nr : LeanQbe.T.Examples.Cpc.CheckCore.Src.CpcNodeRec) :
    16 ≤ nr.toBytes.length := rlen

end OptInCpcWpKit

#assert_std3 cpcWpKit_no_rlen_leak
#assert_std3 cpcWpKit_opt_in_rlen

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
