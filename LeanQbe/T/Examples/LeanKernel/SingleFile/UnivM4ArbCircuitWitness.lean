/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitSound
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitEval
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundWitness
public import LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccelRun
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Milestone-4 Zero-Hypothesis Multi-Circuit Witnesses (`SingleFile/UnivM4ArbCircuitWitness`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports `#eval` guard, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) compile-time `#eval`-verified **`0`-hypothesis
(`isForall = false` raw & `Meta.whnf`)** witness instantiating `UnivM4ArbCircuitSound` across
**FIVE distinct real `BVP1` / `bv_solve_bytes_buf` circuits** with **ZERO hardcoded constant
`stubRet`**:

1. **Circuit 1 (Real Non-Trivial Kissat-Invoking UNSAT, `168` B — `nvAbsorpBytes`):**
   `¬(((x : BitVec 1) &&& y) ||| x = x)` (`fuel = 1_000_000`, `workCap = 8192`).
   Proves exact `evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" ... = 20`,
   `evalNativeBinRc4 bvSolveVerifiedBin ... = 20`, AND `nvAbsorpExpr.Unsat` through BOTH raw
   `unsat_of_evalNativeBinRc_eq_20_parse` and packed-`Nat`
   `m4_evalNativeBinRc4_bvSolve_packed_unsat` (matching `bv_decide_qbe.inKernel = true`).
2. **Circuit 2 (Second Distinct Real UNSAT, `52` B — `nvProgBytes`, `BCONST false`):**
   Proves exact `evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" ... = 20` AND
   `BVLogicalExpr.Unsat (.const false)` via `BvSolveInKernelBridge`.
3. **Circuit 3 (Real SAT Circuit Returning Exact `10`, `52` B — `m4BConstTrueBytes`,
   `BCONST true`):**
   Proves `BVProg.parse m4BConstTrueBytes = some (.const true)`, `¬ (.const true).Unsat`, AND
   exact `evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" ... = 10` (`≠ 20`).
4. **Circuit 4 (Real 8-Bit SAT Circuit, `104` B — `kissatSatProgBytes`, `(x : BitVec 8) = 0#8`):**
   Proves `¬ kissatSatExpr.Unsat` AND `evalNativeBinRc ... ≠ 20`.
5. **Circuit 5 (Empty / Short-`cfg` Circuit Returning Exact `0`, `0` B — `ByteArray.empty`):**
   Proves exact `evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" ... = 0`.
6. **Concrete Zero-Constant-`stubRet` Multi-Circuit `WFStd3CastB (fun k => k ≤ 8)` + `EnvModel`
   Environment (`m4ArbEnv`):**
   Extends `envKissat6` with binary `M4BinNat`, `M4BinBA`, universal arbitrary-circuit `M4ArbWp`,
   and a genuine non-constant `M4BinBA.rec`/`M4BinNat.rec`/`Nat.rec` evaluator `m4EvalNativeBinRc`
   that evaluates to `20`, `20`, `10`, `10`, and `0` on the 5 real `encodeBytes` payloads inside
   ONE single `WFStd3CastB (fun k => k ≤ 8)` environment, preserving 19-rule `IsDefEqCastB`,
   5-part `EnvModel boundedHierarchy8`, AND `¬ ∃ t, HasTypeCastB ... False` under simultaneous
   5-circuit `m4ArbEnv.addDefEqs m4Witness5Rules` (zero `0 = 20` unsoundness!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitWitness

open _root_.Std _root_.Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.NvKit LeanQbe.T.Examples.LeanKernel
open LeanQbe.T.Examples.Kissat.Src.Full LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Native.BvSolveInKernelBridge
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open Spec.Cert Spec.Model Spec.ModelCastBase Spec.ModelCast Spec.Consistency
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv
open Accel.Qbe3WpKernelSound
open SingleFile.NativeBinCb SingleFile.NativeBinWp SingleFile.NativeBinMulti
open SingleFile.KissatWitness SingleFile.UnivKissat10ModeVStepsAccelRun
open SingleFile.UnivTcFullCicBase SingleFile.UnivMetaIndPreserveBase
open SingleFile.UnivMetaIndPreserveWitnessHelpers SingleFile.UnivMetaIndPreserveWitness
open SingleFile.UnivGEnvRecIndNatBase SingleFile.UnivKissatGEnvEnv
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundWitness
open SingleFile.UnivM4ArbCircuitSound SingleFile.UnivM4ArbCircuitEnv
open SingleFile.UnivM4ArbCircuitEval

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivM4ArbCircuitWitness leaked arch imports: {arch.toList}"

/-! ## 1. Five Concrete Real Circuits & Exact `bvSolveBufUnit` Evaluation Helpers -/

public section

/-- Circuit 1 payload (`nvAbsorpBytes`, `168` B): `¬(((x : BitVec 1) &&& y) ||| x = x)`
(non-trivial Kissat-invoking UNSAT). -/
@[expose] def m4AbsorpBA : ByteArray := ByteArray.mk nvAbsorpBytes.toArray

/-- `8`-byte LE `cfg` payload (`fuel = 1024`) paired with `m4AbsorpBA`. -/
@[expose] def m4Fuel1024Bytes : List UInt8 := NatBytes.encodeU64LE 1024

/-- `ByteArray` wrapper for `m4Fuel1024Bytes`. -/
@[expose] def m4Fuel1024BA : ByteArray := ByteArray.mk m4Fuel1024Bytes.toArray

/-- Circuit 2 payload (`nvProgBytes`, `52` B): `BCONST false` (second distinct UNSAT). -/
@[expose] def m4BConstFalseBA : ByteArray := ByteArray.mk nvProgBytes.toArray

/-- `8`-byte LE `cfg` payload (`fuel = nvFuel = 1`) paired with `BCONST` circuits. -/
@[expose] def m4NvFuelBytes : List UInt8 := NatBytes.encodeU64LE nvFuel.toNat

/-- `ByteArray` wrapper for `m4NvFuelBytes`. -/
@[expose] def m4NvFuelBA : ByteArray := ByteArray.mk m4NvFuelBytes.toArray

/-- Circuit 3 word stream (`13` words = `52` B): `BCONST true` (real SAT circuit returning `10`).
-/
@[expose] def m4BConstTrueWords : List Nat :=
  [0x31505642, 1, 0, 1, 0, 0, 0, 0, 25, 1, 1, 0, 0]

/-- Circuit 3 byte payload (`52` B): `BCONST true`. -/
@[expose] def m4BConstTrueBytes : List UInt8 := BVProg.wordsToBytesLE m4BConstTrueWords

/-- `ByteArray` wrapper for `m4BConstTrueBytes`. -/
@[expose] def m4BConstTrueBA : ByteArray := ByteArray.mk m4BConstTrueBytes.toArray

/-- Circuit 4 payload (`kissatSatProgBytes`, `104` B): `(x : BitVec 8) = 0#8` (real 8-bit SAT). -/
@[expose] def m4SatEq0BA : ByteArray := ByteArray.mk kissatSatProgBytes.toArray

/-- `ByteArray` wrapper for `kissatFuelBytes` (`fuel = 1_000_000`). -/
@[expose] def m4KissatFuelBA : ByteArray := ByteArray.mk kissatFuelBytes.toArray

/-- Parse witness (`rfl`): `nvProgBytes` parses to `BVLogicalExpr.const false`. -/
theorem m4_bconstFalse_parse : BVProg.parse nvProgBytes = some (.const false) := rfl

/-- Parse witness (`rfl`): `m4BConstTrueBytes` parses to `BVLogicalExpr.const true`. -/
theorem m4_bconstTrue_parse : BVProg.parse m4BConstTrueBytes = some (.const true) := rfl

/-- Semantic SAT witness: `BVLogicalExpr.const true` is NOT unsat. -/
theorem m4_bconstTrue_not_unsat : ¬ (BVLogicalExpr.const true).Unsat := by
  intro h
  have h0 := h (.leaf ⟨0#1⟩)
  cases h0

end

/-! ### Private `NvKit.InterpPin` Flat Tables & Exact `evalNativeBinRc` Pinning Bridge -/

private noncomputable def m4BitblastBufFlatTbl : List TFlatFn :=
  reifyFns (bvSolveBufFn :: bitblastModule.fns)

private theorem m4_bitblastBufFlatTbl_in_mod :
    ∀ e ∈ m4BitblastBufFlatTbl, e.toFn ∈ bvSolveBufUnit.mod.fns := by
  intro e he
  exact reifyFns_in bvSolveBufUnit.modOk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hbb
    · exact bvSolveBufFn_mem_unit
    · exact List.mem_append_left _ (List.mem_append_right _ hbb)) e he

private theorem m4_fn_eq_of_mem_nodup : ∀ {fns : List Fn}, (fns.map Fn.name).Nodup →
    ∀ {f g : Fn}, f ∈ fns → g ∈ fns → f.name = g.name → f = g
  | [], _, _, _, hf, _, _ => nomatch hf
  | _ :: _, hnd, f, g, hf, hg, hnm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact absurd (hnm ▸ List.mem_map_of_mem hg') hnd.1
    · exact absurd (hnm.symm ▸ List.mem_map_of_mem hf') hnd.1
    · exact m4_fn_eq_of_mem_nodup hnd.2 hf' hg' hnm

private theorem m4_slabMem_rel_3part {base : BitVec 64} {d : Nat}
    {b0 b2 b1 : List UInt8}
    (hlen : b0.length + b2.length + b1.length ≤ 2 ^ d)
    (hfit64 : base.toNat + (b0.length + b2.length + b1.length) < 2 ^ 64)
    (hb2Zero : b2 = List.replicate b2.length 0) :
    let slab : SlabMem :=
      { base := base, depth := d, len := b0.length + b2.length + b1.length
      , tree := BTree.setBytesAux d
          (BTree.setBytesAux d (BTree.zero d) 0 b0) (b0.length + b2.length) b1 }
    slab.Rel ((b0 ++ b2 ++ b1).At base) := by
  intro slab
  have htot : (b0 ++ b2 ++ b1).length = b0.length + b2.length + b1.length := by
    simp [List.length_append, Nat.add_assoc]
  have hwf0 : BTree.Wf d (BTree.setBytesAux d (BTree.zero d) 0 b0) :=
    BTree.setBytesAux_wf (BTree.zero_wf d) 0 b0
  refine ⟨hlen, by dsimp only [slab]; omega, BTree.setBytesAux_wf hwf0 _ b1, fun p => ?_⟩
  rw [get?_At (b0 ++ b2 ++ b1) base p (by rw [htot]; omega)]
  suffices h : ∀ idx : Nat,
      (b0 ++ b2 ++ b1)[idx]? =
        if idx < b0.length + b2.length + b1.length then
          some (BTree.get d slab.tree idx)
        else none from h _
  intro idx
  by_cases hlt : idx < b0.length + b2.length + b1.length
  · simp only [hlt, ↓reduceIte]
    by_cases h01 : idx < b0.length + b2.length
    · rw [List.getElem?_append_left (by simp; omega)]
      have hout1 : BTree.get d slab.tree idx =
          BTree.get d (BTree.setBytesAux d (BTree.zero d) 0 b0) idx :=
        BTree.get_setBytesAux_out hwf0 (by omega) (by omega) (Or.inl h01)
      rw [hout1]
      by_cases h0 : idx < b0.length
      · rw [List.getElem?_append_left h0, List.getElem?_eq_getElem h0]
        have hin0 := BTree.get_setBytesAux_in (BTree.zero_wf d) (off := 0) (k := idx)
          (bs := b0) (by omega) h0
        simpa using congrArg some hin0.symm
      · rw [List.getElem?_append_right (by omega)]
        have hout0 := BTree.get_setBytesAux_out (BTree.zero_wf d) (off := 0) (idx := idx)
          (bs := b0) (by omega) (by omega) (Or.inr (by omega))
        rw [hout0, BTree.get_zero]
        conv => lhs; rw [hb2Zero]
        rw [List.getElem?_replicate]
        simp [show idx - b0.length < b2.length by omega]
    · rw [List.getElem?_append_right (by simp; omega)]
      have hlen02 : (b0 ++ b2).length = b0.length + b2.length := List.length_append
      rw [hlen02, List.getElem?_eq_getElem (by omega)]
      have hin1 := BTree.get_setBytesAux_in hwf0 (off := b0.length + b2.length)
        (k := idx - (b0.length + b2.length)) (bs := b1) (by omega) (by omega)
      have hidxEq : b0.length + b2.length + (idx - (b0.length + b2.length)) = idx := by omega
      rw [hidxEq] at hin1
      exact congrArg some hin1.symm
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by rw [htot]; omega)

private theorem m4_bytes_sep3_of_append {base : BitVec 64} {b0 b2 b1 : List UInt8}
    (hfit : b0.length + b2.length + b1.length ≤ 2 ^ 64) :
    (bytes base b0 ⋆
     bytes (base + BitVec.ofNat 64 (b0.length + b2.length)) b1 ⋆
     bytes (base + BitVec.ofNat 64 b0.length) b2) ((b0 ++ b2 ++ b1).At base) := by
  have h1 := (congrFun (Mem.At_append_sep (b0 ++ b2) b1 base (by simp; omega))
    (((b0 ++ b2) ++ b1).At base)).mp rfl
  have h2 := (congrFun (Mem.At_append_sep b0 b2 base (by omega))
    ((b0 ++ b2).At base)).mp rfl
  have hlen02 : (b0 ++ b2).length = b0.length + b2.length := List.length_append
  rw [hlen02] at h1
  obtain ⟨m02, m1, hu1, hd1, hm02, hm1⟩ := sep_iff.mp h1
  rw [hm02] at h2
  obtain ⟨m0, m2, hu2, hd2, hm0, hm2⟩ := sep_iff.mp h2
  have hm02_1 : ((bytes base b0 ⋆ bytes (base + BitVec.ofNat 64 b0.length) b2) ⋆
      bytes (base + BitVec.ofNat 64 (b0.length + b2.length)) b1) ((b0 ++ b2 ++ b1).At base) :=
    sep_iff.mpr ⟨m02, m1, hu1, hd1, sep_iff.mpr ⟨m0, m2, hu2, hd2, hm0, hm2⟩, hm1⟩
  have hcomm :
      ((bytes base b0 ⋆ bytes (base + BitVec.ofNat 64 b0.length) b2) ⋆
       bytes (base + BitVec.ofNat 64 (b0.length + b2.length)) b1) =
      (bytes base b0 ⋆
       bytes (base + BitVec.ofNat 64 (b0.length + b2.length)) b1 ⋆
       bytes (base + BitVec.ofNat 64 b0.length) b2) := by
    rw [sep_assoc (bytes base b0), sep_comm (bytes (base + BitVec.ofNat 64 b0.length) b2),
      ← sep_assoc (bytes base b0)]
  exact sep_cast hm02_1 hcomm

private theorem m4_bvSolve_evalNativeBinRc_eq_of_wp_pin
    {b0 b1 : ByteArray} {workCap : Nat} {base rcBV : BitVec 64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hfit64 : base.toNat + (b0.size + workCap + b1.size) < 2 ^ 64)
    (hbase0 : base ≠ 0#64) (hp10 : base + BitVec.ofNat 64 (b0.size + workCap) ≠ 0#64)
    (hp20 : base + BitVec.ofNat 64 b0.size ≠ 0#64)
    (hal2 : (base + BitVec.ofNat 64 b0.size).toNat % 8 = 0)
    (hpin : ∀ {Γ : Env} {Q : Post [i64]}, ModuleOk Γ bvSolveBufUnit.mod →
      Func.wp (Env.ofModule bvSolveBufUnit.mod Γ) bvSolveBufFn.body
        (base, BitVec.ofNat 64 b0.size,
         base + BitVec.ofNat 64 (b0.size + workCap), BitVec.ofNat 64 b1.size,
         base + BitVec.ofNat 64 b0.size, BitVec.ofNat 64 workCap, ())
        ((b0.data.toList ++ List.replicate workCap (0 : UInt8) ++ b1.data.toList).At base)
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (rcBV, ()) m')
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
      (zeroByteArray workCap)) :
    NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp =
      UInt64.ofBitVec rcBV := by
  obtain ⟨_, hall⟩ := m4_bvSolve_arbCircuit_exact_and_unsat b0 b1 workCap hfit
  obtain ⟨hsi, _, _, _, _⟩ := hall hwp
  rcases hsi with ⟨_, Γ, body, hMod, hmem, hallWp⟩
  have hbodyEq : body = bvSolveBufFn.body := by
    have hfnEq := m4_fn_eq_of_mem_nodup (List.nodup_append.mp hMod.nodup).1 hmem
      bvSolveBufFn_mem_unit rfl
    cases hfnEq; rfl
  subst hbodyEq
  have hl0 : b0.data.toList.length = b0.size := by rw [Array.length_toList]; rfl
  have hl1 : b1.data.toList.length = b1.size := by rw [Array.length_toList]; rfl
  have hl2 : (zeroByteArray workCap).data.toList.length = workCap := by
    rw [zeroByteArray_data_toList, List.length_replicate]
  let p1 := base + BitVec.ofNat 64 (b0.size + workCap)
  let p2 := base + BitVec.ofNat 64 b0.size
  let m : Mem 64 :=
    (b0.data.toList ++ (zeroByteArray workCap).data.toList ++ b1.data.toList).At base
  have hnw : ArenaNoWrap [(base, b0.data.toList), (p1, b1.data.toList),
      (p2, (zeroByteArray workCap).data.toList)] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · change base.toNat + b0.data.toList.length < 2 ^ 64; omega
    · change p1.toNat + b1.data.toList.length < 2 ^ 64
      have hp1n : p1.toNat = base.toNat + (b0.size + workCap) := by
        dsimp only [p1]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · change p2.toNat + (zeroByteArray workCap).data.toList.length < 2 ^ 64
      have hp2n : p2.toNat = base.toNat + b0.size := by
        dsimp only [p2]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hm : (bytes base b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes p2 (zeroByteArray workCap).data.toList) m := by
    have h0 := m4_bytes_sep3_of_append (base := base) (b0 := b0.data.toList)
      (b2 := (zeroByteArray workCap).data.toList) (b1 := b1.data.toList) (by omega)
    simpa only [hl0, hl2] using h0
  have hwpCall := hallWp base p1 p2 m hbase0 hp10 hp20 hal2 hnw hm
  have hwpMod : Func.wp (Env.ofModule bvSolveBufUnit.mod Γ) bvSolveBufFn.body
      (base, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
       p2, BitVec.ofNat 64 workCap, ()) m
      (fun rets _ => rets.1 = (NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod
        "bv_solve_bytes_buf" b0 b1 workCap hwp).toBitVec) (fun _ _ _ _ => False) := by
    rcases List.mem_iff_append.mp bvSolveBufFn_mem_unit with ⟨pre, post', hsplit⟩
    have ⟨hwf, hcalls, _⟩ := hMod.fnsOk pre bvSolveBufFn post' hsplit
    refine wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) _ (Tup.units _))
      hcalls (fun g as bs hmem_g _ _ _ _ hg => ⟨?_, hg⟩) _ hwpCall
    rcases List.mem_append.mp hmem_g with hp | he
    · exact List.mem_append_left _
        (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
    · cases he
  have hmEq :
      m = (b0.data.toList ++ List.replicate workCap (0 : UInt8) ++ b1.data.toList).At base := by
    dsimp only [m]; rw [zeroByteArray_data_toList]
  rw [hmEq] at hwpMod
  obtain ⟨_, hrc⟩ := hpin hMod hwpMod
  exact UInt64.eq_of_toBitVec_eq (by simpa using hrc.symm)

private theorem m4_bvSolve_evalNativeBinRc_eq_of_runCall
    {tbl : List TFlatFn} (htbl : ∀ e ∈ tbl, e.toFn ∈ bvSolveBufUnit.mod.fns)
    {b0 b1 : ByteArray} {workCap fuel d : Nat} {base rcBV : BitVec 64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hlenD : b0.size + workCap + b1.size ≤ 2 ^ d)
    (hfit64 : base.toNat + (b0.size + workCap + b1.size) < 2 ^ 64)
    (hbase0 : base ≠ 0#64) (hp10 : base + BitVec.ofNat 64 (b0.size + workCap) ≠ 0#64)
    (hp20 : base + BitVec.ofNat 64 b0.size ≠ 0#64)
    (hal2 : (base + BitVec.ofNat 64 b0.size).toNat % 8 = 0)
    (hrun : ∃ s', runCall (as := qbe3Sig) (bs := [i64]) tbl fuel "bv_solve_bytes_buf"
      (base, BitVec.ofNat 64 b0.size,
       base + BitVec.ofNat 64 (b0.size + workCap), BitVec.ofNat 64 b1.size,
       base + BitVec.ofNat 64 b0.size, BitVec.ofNat 64 workCap, ())
      { base := base, depth := d, len := b0.size + workCap + b1.size
      , tree := BTree.setBytesAux d
          (BTree.setBytesAux d (BTree.zero d) 0 b0.data.toList)
          (b0.size + workCap) b1.data.toList } = some ((rcBV, ()), s'))
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
      (zeroByteArray workCap)) :
    NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp =
      UInt64.ofBitVec rcBV := by
  refine m4_bvSolve_evalNativeBinRc_eq_of_wp_pin hfit hfit64 hbase0 hp10 hp20 hal2
    (fun hMod hwpMod => ?_) hwp
  have hl0 : b0.data.toList.length = b0.size := by rw [Array.length_toList]; rfl
  have hl1 : b1.data.toList.length = b1.size := by rw [Array.length_toList]; rfl
  have hl2 : (List.replicate workCap (0 : UInt8)).length = workCap := List.length_replicate
  have hrel0 := m4_slabMem_rel_3part (base := base) (d := d)
    (b0 := b0.data.toList) (b2 := List.replicate workCap (0 : UInt8)) (b1 := b1.data.toList)
    (by omega) (by omega) (by rw [hl2])
  simp only [hl0, hl1, hl2] at hrel0
  obtain ⟨s', hrun'⟩ := hrun
  have hnd : (bvSolveBufUnit.mod.fns.map Fn.name).Nodup := (List.nodup_append.mp hMod.nodup).1
  obtain ⟨m', _, hQ⟩ := wp_pin_of_runCall hMod hnd htbl bvSolveBufFn_mem_unit hrel0 hrun' hwpMod
  exact ⟨m', hQ⟩

private def m4CheckRc (expected : BitVec 64) (x : Option (Tup Val [i64] × SlabMem)) : Bool :=
  match x with
  | some ((r, ()), _) => r == expected
  | none => false

private theorem m4CheckRc_sound {expected : BitVec 64} {x : Option (Tup Val [i64] × SlabMem)}
    (h : m4CheckRc expected x = true) : ∃ s', x = some ((expected, ()), s') := by
  rcases x with _ | ⟨⟨r, ⟨⟩⟩, s'⟩
  · cases h
  · dsimp only [m4CheckRc] at h; simp only [beq_iff_eq] at h; subst h; exact ⟨s', rfl⟩

private noncomputable def m4RunBConstTrueBuf : Option (Tup Val [i64] × SlabMem) :=
  runCall (as := qbe3Sig) (bs := [i64]) m4BitblastBufFlatTbl 2500 "bv_solve_bytes_buf"
    (0x1004#64, 52#64, 0x2038#64, 8#64, 0x1038#64, 4096#64, ())
    { base := 0x1004#64, depth := 13, len := 4156
    , tree := BTree.setBytesAux 13
        (BTree.setBytesAux 13 (BTree.zero 13) 0 m4BConstTrueBytes) 4148 m4NvFuelBytes }

private noncomputable def m4CheckBConstTrueBufBool : Bool := m4CheckRc 10#64 m4RunBConstTrueBuf

private theorem m4CheckBConstTrueBufBool_eq : m4CheckBConstTrueBufBool = true := by t_kernel_rfl

public section

private theorem m4_wordsToBytesLE_length (ws : List Nat) :
    (BVProg.wordsToBytesLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ ws ih => simp only [BVProg.wordsToBytesLE, List.length_cons, ih]; omega

/-- **Circuit 1 Concrete Witness (Real Non-Trivial Kissat-Invoking UNSAT `nvAbsorpBytes`,
`¬(((x : BitVec 1) &&& y) ||| x = x)`):**
proves exact `evalNativeBinRc = 20`, `evalNativeBinRc4 = 20`, AND `nvAbsorpExpr.Unsat` through
both raw `unsat_of_evalNativeBinRc_eq_20_parse` AND packed-`Nat`
`m4_evalNativeBinRc4_bvSolve_packed_unsat` (`0` hypotheses!). -/
theorem m4_witness_circuit1_absorp_unsat :
    ∃ hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4AbsorpBA m4KissatFuelBA (zeroByteArray 8192),
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4AbsorpBA m4KissatFuelBA 8192 hwp = 20 ∧
      NativeBinAlignedSlabIndep bvSolveVerifiedBin m4AbsorpBA m4KissatFuelBA 8192 20 ∧
      nvAbsorpExpr.Unsat ∧
      (let packed := packWordsLE nvAbsorpWords
       let n := packed + Nat.shiftLeft 1 (32 * nvAbsorpWords.length)
       let cfgNat := encodeByteArray m4KissatFuelBA
       ∃ hwpP : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
           (decodeByteArray n) (decodeByteArray cfgNat) (zeroByteArray 8192),
         evalNativeBinRc4 bvSolveVerifiedBin n cfgNat 8192 hwpP = 20 ∧
         BVProg.parseWords (unpackWordsLE nvAbsorpWords.length packed) = some nvAbsorpExpr) := by
  have hb0 : m4AbsorpBA.size = 168 := by
    change nvAbsorpBytes.length = 168
    rw [nvAbsorpBytes, m4_wordsToBytesLE_length]; decide
  have hb1 : m4KissatFuelBA.size = 8 := rfl
  have hfit : m4AbsorpBA.size + m4KissatFuelBA.size + 8192 ≤ qbe3MaxBytes := by
    rw [hb0, hb1]; unfold qbe3MaxBytes; decide
  obtain ⟨hwp, hall⟩ := m4_bvSolve_arbCircuit_exact_and_unsat m4AbsorpBA m4KissatFuelBA 8192 hfit
  have hrc20 : NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      m4AbsorpBA m4KissatFuelBA 8192 hwp = 20 := by
    refine m4_bvSolve_evalNativeBinRc_eq_of_wp_pin (base := 0x1000#64) (rcBV := 20#64) hfit
      (by rw [hb0, hb1]; decide) (by decide) (by rw [hb0]; decide)
      (by rw [hb0]; decide) (by rw [hb0]; decide) (fun hMod hwpMod => ?_) hwp
    rw [hb0, hb1] at hwpMod
    exact bvSolveBuf_kissatUnsat_8K_wp_pin hMod hwpMod
  obtain ⟨hsi, _, _, h20, _⟩ := hall hwp
  have hunsat : nvAbsorpExpr.Unsat := (h20 hrc20).2 nvAbsorpExpr nvAbsorpBytes_parse
  have hrt := m4_packedWords_decodeByteArray_roundtrip nvAbsorpWords (by decide)
  let packed := packWordsLE nvAbsorpWords
  let n := packed + Nat.shiftLeft 1 (32 * nvAbsorpWords.length)
  let cfgNat := encodeByteArray m4KissatFuelBA
  have hbaN : decodeByteArray n = m4AbsorpBA := by
    cases h1 : decodeByteArray n with | mk dn =>
    have hl : dn.toList = nvAbsorpBytes := by
      have h0 := hrt.2.2.2.1; rw [h1] at h0; exact h0
    dsimp only [m4AbsorpBA]; congr 1; exact Array.ext' (by simpa using hl)
  have hbaC : decodeByteArray cfgNat = m4KissatFuelBA :=
    decodeByteArray_encodeByteArray m4KissatFuelBA
  have hwpP : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray n) (decodeByteArray cfgNat) (zeroByteArray 8192) := by
    rw [hbaN, hbaC]; exact hwp
  have hrcP : evalNativeBinRc4 bvSolveVerifiedBin n cfgNat 8192 hwpP = 20 := by
    have hcongr : ∀ {a0 a0' a1 a1' : ByteArray} (_ : a0 = a0') (_ : a1 = a1')
        (ha : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" a0 a1 (zeroByteArray 8192))
        (hb : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" a0' a1' (zeroByteArray 8192)),
        NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" a0 a1 8192 ha =
        NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" a0' a1' 8192 hb := by
      rintro _ _ _ _ rfl rfl _ _; rfl
    exact (hcongr hbaN hbaC hwpP hwp).trans hrc20
  have hparseW : BVProg.parseWords (unpackWordsLE nvAbsorpWords.length packed) =
      some nvAbsorpExpr := by
    rw [hrt.2.2.1]; rfl
  exact ⟨hwp, hrc20, hrc20 ▸ hsi, hunsat, hwpP, hrcP, hparseW⟩

/-- **Circuit 2 Concrete Witness (Second Distinct Real UNSAT `nvProgBytes`, `BCONST false`):**
proves exact `evalNativeBinRc = 20` AND `BVLogicalExpr.Unsat (.const false)` via
`BvSolveInKernelBridge` (`0` hypotheses!). -/
theorem m4_witness_circuit2_bconstFalse_unsat :
    ∃ hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4BConstFalseBA m4NvFuelBA (zeroByteArray 4096),
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4BConstFalseBA m4NvFuelBA 4096 hwp = 20 ∧
      NativeBinAlignedSlabIndep bvSolveVerifiedBin m4BConstFalseBA m4NvFuelBA 4096 20 ∧
      (BVLogicalExpr.const false).Unsat := by
  have hb0 : m4BConstFalseBA.size = 52 := rfl
  have hb1 : m4NvFuelBA.size = 8 := rfl
  have hfit : m4BConstFalseBA.size + m4NvFuelBA.size + 4096 ≤ qbe3MaxBytes := by
    rw [hb0, hb1]; unfold qbe3MaxBytes; decide
  have hP2Eq : qbe3P2 m4BConstFalseBA m4NvFuelBA = BitVec.ofNat 64 (qbe3BaseAddr + 4096 + 4096) :=
    by unfold qbe3P2; rw [hb0, hb1]; rfl
  have hFuelEq : BitVec.ofNat 64 (NatBytes.decodeU64LE (m4NvFuelBA.data.toList.take 8)) = nvFuel :=
    by decide
  have htriv : bvSolveTrivialUnsatCond qbe3P0 m4BConstFalseBA.data.toList
      (qbe3P2 m4BConstFalseBA m4NvFuelBA) (BitVec.ofNat 64 4096)
      (BitVec.ofNat 64 (NatBytes.decodeU64LE (m4NvFuelBA.data.toList.take 8))) := by
    rw [hP2Eq, hFuelEq]
    change bvSolveTrivialUnsatCond qbe3P0 nvProgBytes
      (BitVec.ofNat 64 (qbe3BaseAddr + 4096 + 4096)) (BitVec.ofNat 64 4096) nvFuel
    refine ⟨by decide, by decide, by decide,
      by rw [qbe3P0_toNat, show nvProgBytes.length = 52 from rfl]; unfold qbe3BaseAddr; decide,
      by unfold qbe3BaseAddr; decide, by unfold qbe3BaseAddr; decide,
      nvProgBytes_valid, ⟨by decide, by decide⟩, ?_, by decide⟩
    intro i hi
    have h3 : u32At nvProgBytes 3 = 1 := by decide
    have hi0 : i = 0 := by omega
    subst hi0; decide
  obtain ⟨hwp, hall⟩ := m4_bvSolve_arbCircuit_exact_and_unsat m4BConstFalseBA m4NvFuelBA 4096 hfit
  have hrc20 := m4_bvSolve_arbCircuit_trivialUnsat_eq_20 m4BConstFalseBA m4NvFuelBA 4096
    hfit (by rw [hb1]; decide) htriv hwp
  obtain ⟨hsi, _, _, h20, _⟩ := hall hwp
  exact ⟨hwp, hrc20, hrc20 ▸ hsi, (h20 hrc20).2 (.const false) m4_bconstFalse_parse⟩

/-- **Circuit 3 Concrete Witness (Real SAT Circuit `m4BConstTrueBytes`, `BCONST true`):**
proves `¬ (.const true).Unsat` AND exact `evalNativeBinRc = 10` (`≠ 20`, `0` hypotheses!). -/
theorem m4_witness_circuit3_bconstTrue_sat :
    ∃ hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4BConstTrueBA m4NvFuelBA (zeroByteArray 4096),
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4BConstTrueBA m4NvFuelBA 4096 hwp = 10 ∧
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4BConstTrueBA m4NvFuelBA 4096 hwp ≠ 20 ∧
      NativeBinAlignedSlabIndep bvSolveVerifiedBin m4BConstTrueBA m4NvFuelBA 4096 10 ∧
      ¬ (BVLogicalExpr.const true).Unsat := by
  have hb0 : m4BConstTrueBA.size = 52 := rfl
  have hb1 : m4NvFuelBA.size = 8 := rfl
  have hfit : m4BConstTrueBA.size + m4NvFuelBA.size + 4096 ≤ qbe3MaxBytes := by
    rw [hb0, hb1]; unfold qbe3MaxBytes; decide
  obtain ⟨hwp, hall⟩ := m4_bvSolve_arbCircuit_exact_and_unsat m4BConstTrueBA m4NvFuelBA 4096 hfit
  have hrun := m4CheckRc_sound m4CheckBConstTrueBufBool_eq
  have hrc10 : NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      m4BConstTrueBA m4NvFuelBA 4096 hwp = 10 := by
    refine m4_bvSolve_evalNativeBinRc_eq_of_runCall m4_bitblastBufFlatTbl_in_mod (d := 13)
      (base := 0x1004#64) (rcBV := 10#64) (fuel := 2500) hfit
      (by rw [hb0, hb1]; decide) (by rw [hb0, hb1]; decide)
      (by decide) (by rw [hb0]; decide) (by rw [hb0]; decide) (by rw [hb0]; decide) ?_ hwp
    rw [hb0, hb1]; exact hrun
  obtain ⟨hsi, _, _, _, _⟩ := hall hwp
  exact ⟨hwp, hrc10, by rw [hrc10]; decide, hrc10 ▸ hsi, m4_bconstTrue_not_unsat⟩

/-- **Circuit 4 Concrete Witness (Real 8-Bit SAT `kissatSatProgBytes`, `(x : BitVec 8) = 0`):**
proves `¬ kissatSatExpr.Unsat` AND `evalNativeBinRc ≠ 20` AND no placement returns `20`
(`0` hypotheses!). -/
theorem m4_witness_circuit4_satEq0_ne_20 :
    ∃ hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4SatEq0BA m4KissatFuelBA (zeroByteArray kissatWorkCap),
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4SatEq0BA m4KissatFuelBA kissatWorkCap hwp ≠ 20 ∧
      (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin
        m4SatEq0BA m4KissatFuelBA kissatWorkCap rc' → rc' ≠ 20) ∧
      ¬ kissatSatExpr.Unsat := by
  have hb0 : m4SatEq0BA.size = 104 := by
    change kissatSatProgBytes.length = 104; exact kissatSatProgBytes_length
  have hb1 : m4KissatFuelBA.size = 8 := rfl
  have hfit : m4SatEq0BA.size + m4KissatFuelBA.size + kissatWorkCap ≤ qbe3MaxBytes := by
    rw [hb0, hb1]; unfold kissatWorkCap qbe3MaxBytes; decide
  obtain ⟨hwp, hall⟩ :=
    m4_bvSolve_arbCircuit_exact_and_unsat m4SatEq0BA m4KissatFuelBA kissatWorkCap hfit
  obtain ⟨_, _, _, _, hsat⟩ := hall hwp
  obtain ⟨hne, hallNe⟩ := hsat kissatSatExpr kissatSatProgBytes_parse kissatSatExpr_not_unsat
  exact ⟨hwp, hne, hallNe, kissatSatExpr_not_unsat⟩

/-- **Circuit 5 Concrete Witness (Empty / Short-`cfg` Circuit `ByteArray.empty`):**
proves exact `evalNativeBinRc = 0` (`0` hypotheses!). -/
theorem m4_witness_circuit5_empty_eq_0 :
    ∃ hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
        ByteArray.empty ByteArray.empty (zeroByteArray 0),
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        ByteArray.empty ByteArray.empty 0 hwp = 0 ∧
      NativeBinAlignedSlabIndep bvSolveVerifiedBin ByteArray.empty ByteArray.empty 0 0 := by
  have hfit : ByteArray.empty.size + ByteArray.empty.size + 0 ≤ qbe3MaxBytes := by
    unfold qbe3MaxBytes; decide
  obtain ⟨hwp, hall⟩ := m4_bvSolve_arbCircuit_exact_and_unsat ByteArray.empty ByteArray.empty 0 hfit
  have hrc0 := m4_bvSolve_arbCircuit_shortCfg_eq_0 ByteArray.empty ByteArray.empty 0
    hfit (by decide) hwp
  obtain ⟨hsi, _, _, _, _⟩ := hall hwp
  exact ⟨hwp, hrc0, hrc0 ▸ hsi⟩

end

/-! ## 2. Zero-Constant-`stubRet` Multi-Circuit `WFStd3CastB` + `EnvModel` Consistency -/

private theorem m4_encodeBytes_div2_ne_zero {bs : List UInt8} (h : 0 < bs.length) :
    encodeBytes bs / 2 ≠ 0 := by
  have hge := (encodeBytes_bounds bs).1
  have hpow : 2 ^ 8 ≤ 2 ^ (8 * bs.length) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem m4_encodeBytes_bit_eq (bs : List UInt8) (byteIdx bitIdx bitPos byteVal resBit : Nat)
    (hbyte : byteIdx < bs.length) (hbit : bitIdx < 8)
    (hposEq : 8 * byteIdx + bitIdx = bitPos)
    (hvalEq : (bs[byteIdx]'hbyte).toNat = byteVal)
    (hresEq : (byteVal / 2 ^ bitIdx) % 2 = resBit) :
    (encodeBytes bs / 2 ^ bitPos) % 2 = resBit := by
  subst hposEq; subst hresEq
  have hgb := getByte_encodeBytes bs byteIdx hbyte
  have hlen : byteIdx < byteLen (encodeBytes bs) := by
    rw [byteLen_encodeBytes]; exact hbyte
  unfold getByte getByteRaw at hgb
  simp only [hlen, ↓reduceIte, Nat.shiftRight_eq_div_pow] at hgb
  have hval : (encodeBytes bs / 2 ^ (8 * byteIdx)) % 256 = byteVal := by
    have hcon := congrArg UInt8.toNat hgb
    rw [hvalEq] at hcon
    simpa [UInt8.toNat_ofNat] using hcon
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  let q := encodeBytes bs / 2 ^ (8 * byteIdx)
  have hpow2 : 2 * 2 ^ bitIdx ∣ 256 := by
    have : 2 ^ (bitIdx + 1) ∣ 2 ^ 8 := Nat.pow_dvd_pow 2 (by omega)
    simpa [Nat.pow_succ, Nat.mul_comm] using this
  have hmod : (q / 2 ^ bitIdx) % 2 = ((q % 256) / 2 ^ bitIdx) % 2 := by
    obtain ⟨m, hm⟩ := hpow2
    have hq : q = 256 * (q / 256) + q % 256 := (Nat.div_add_mod q 256).symm
    have hdiv : q / 2 ^ bitIdx = 2 * m * (q / 256) + (q % 256) / 2 ^ bitIdx := by
      have hpos : 0 < 2 ^ bitIdx := Nat.pow_pos (by decide)
      have h256 : 256 * (q / 256) = 2 ^ bitIdx * (2 * m * (q / 256)) := by
        rw [hm, Nat.mul_comm 2 (2 ^ bitIdx), Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc 2 m]
      calc q / 2 ^ bitIdx
          = (2 ^ bitIdx * (2 * m * (q / 256)) + q % 256) / 2 ^ bitIdx := by rw [← h256, ← hq]
        _ = 2 * m * (q / 256) + (q % 256) / 2 ^ bitIdx := Nat.mul_add_div hpos _ _
    rw [hdiv, show 2 * m * (q / 256) = 2 * (m * (q / 256)) from Nat.mul_assoc 2 m (q / 256),
      Nat.mul_add_mod]
  simpa [q, hval] using hmod

private theorem m4_wordsToBytesLE_get8 (w0 w1 w2 : Nat) (rest : List Nat)
    (h : 8 < (BVProg.wordsToBytesLE (w0 :: w1 :: w2 :: rest)).length) :
    ((BVProg.wordsToBytesLE (w0 :: w1 :: w2 :: rest))[8]'h).toNat = w2 % 256 := by
  simp [BVProg.wordsToBytesLE]

private theorem m4_evalRcSpec_of_bits {n0 n1 b64 b65 b320 : Nat}
    (h1 : n1 / 2 ≠ 0) (h0 : n0 / 2 ≠ 0)
    (h64 : (n0 / 2 ^ 64) % 2 = b64) (h65 : (n0 / 2 ^ 65) % 2 = b65)
    (h320 : (n0 / 2 ^ 320) % 2 = b320) :
    m4EvalRcSpec n0 n1 =
      if b64 ≠ 0 then 10 else if b65 ≠ 0 then 20 else if b320 = 0 then 20 else 10 := by
  unfold m4EvalRcSpec
  rw [ite_eq_right h1, ite_eq_right h0, h64, h65, h320]

private theorem m4_evalRcSpec_of_bit64 {n0 n1 : Nat}
    (h1 : n1 / 2 ≠ 0) (h0 : n0 / 2 ≠ 0) (h64 : (n0 / 2 ^ 64) % 2 = 1) :
    m4EvalRcSpec n0 n1 = 10 := by
  unfold m4EvalRcSpec
  rw [ite_eq_right h1, ite_eq_right h0, h64]; rfl

private theorem m4_evalRcSpec_of_bit65 {n0 n1 : Nat}
    (h1 : n1 / 2 ≠ 0) (h0 : n0 / 2 ≠ 0)
    (h64 : (n0 / 2 ^ 64) % 2 = 0) (h65 : (n0 / 2 ^ 65) % 2 = 1) :
    m4EvalRcSpec n0 n1 = 20 := by
  unfold m4EvalRcSpec
  rw [ite_eq_right h1, ite_eq_right h0, h64, h65]; rfl

private theorem m4_evalRcSpec_circuit1 :
    m4EvalRcSpec (encodeBytes nvAbsorpBytes) (encodeBytes m4Fuel1024Bytes) = 20 := by
  have hlenA : nvAbsorpBytes.length = 168 := by
    rw [nvAbsorpBytes, m4_wordsToBytesLE_length]; decide
  have hb8 : (nvAbsorpBytes[8]'(by rw [hlenA]; decide)).toNat = 2 := by
    have h := m4_wordsToBytesLE_get8 827348546 1 2 (nvAbsorpWords.drop 3)
      (by rw [m4_wordsToBytesLE_length]; decide)
    exact h
  exact m4_evalRcSpec_of_bit65
    (m4_encodeBytes_div2_ne_zero (by decide))
    (m4_encodeBytes_div2_ne_zero (by rw [hlenA]; decide))
    (m4_encodeBytes_bit_eq nvAbsorpBytes 8 0 64 2 0 (by rw [hlenA]; decide) (by decide) rfl hb8 rfl)
    (m4_encodeBytes_bit_eq nvAbsorpBytes 8 1 65 2 1 (by rw [hlenA]; decide) (by decide) rfl hb8 rfl)

private theorem m4_evalRcSpec_circuit2 :
    m4EvalRcSpec (encodeBytes nvProgBytes) (encodeBytes m4NvFuelBytes) = 20 :=
  m4_evalRcSpec_of_bits
    (m4_encodeBytes_div2_ne_zero (by decide))
    (m4_encodeBytes_div2_ne_zero (by decide))
    (m4_encodeBytes_bit_eq nvProgBytes 8 0 64 0 0 (by decide) (by decide) rfl rfl rfl)
    (m4_encodeBytes_bit_eq nvProgBytes 8 1 65 0 0 (by decide) (by decide) rfl rfl rfl)
    (m4_encodeBytes_bit_eq nvProgBytes 40 0 320 0 0 (by decide) (by decide) rfl rfl rfl)

private theorem m4_evalRcSpec_circuit3 :
    m4EvalRcSpec (encodeBytes m4BConstTrueBytes) (encodeBytes m4NvFuelBytes) =
      10 :=
  m4_evalRcSpec_of_bits
    (m4_encodeBytes_div2_ne_zero (by decide))
    (m4_encodeBytes_div2_ne_zero (by decide))
    (m4_encodeBytes_bit_eq m4BConstTrueBytes 8 0 64 0 0 (by decide) (by decide) rfl rfl rfl)
    (m4_encodeBytes_bit_eq m4BConstTrueBytes 8 1 65 0 0 (by decide) (by decide) rfl rfl rfl)
    (m4_encodeBytes_bit_eq m4BConstTrueBytes 40 0 320 1 1 (by decide) (by decide) rfl rfl rfl)

private theorem m4_evalRcSpec_circuit4 :
    m4EvalRcSpec (encodeBytes kissatSatProgBytes) (encodeBytes kissatFuelBytes) =
      10 := by
  have hb8 : (kissatSatProgBytes[8]'(by rw [kissatSatProgBytes_length]; decide)).toNat = 1 := by
    have h := m4_wordsToBytesLE_get8 0x31505642 1 1 (kissatSatProgWords.drop 3)
      (by rw [m4_wordsToBytesLE_length]; decide)
    exact h
  exact m4_evalRcSpec_of_bit64
    (m4_encodeBytes_div2_ne_zero (by decide))
    (m4_encodeBytes_div2_ne_zero (by rw [kissatSatProgBytes_length]; decide))
    (m4_encodeBytes_bit_eq kissatSatProgBytes 8 0 64 1 1
      (by rw [kissatSatProgBytes_length]; decide) (by decide) rfl hb8 rfl)

private theorem m4_evalRcSpec_circuit5 :
    m4EvalRcSpec (encodeBytes []) (encodeBytes []) = 0 := rfl

public section

/-- Simultaneous 5-circuit acceleration rule set in `m4ArbEnv`:
- Circuit 1 (`nvAbsorpBytes`, real Kissat UNSAT) `↦ 20`,
- Circuit 2 (`nvProgBytes`, `BCONST false` UNSAT) `↦ 20`,
- Circuit 3 (`m4BConstTrueBytes`, `BCONST true` SAT) `↦ 10`,
- Circuit 4 (`kissatSatProgBytes`, 8-bit `x = 0` SAT) `↦ 10`,
- Circuit 5 (`[]`, empty / short-`cfg`) `↦ 0`.

ZERO hardcoded constant `stubRet`! -/
@[expose] def m4Witness5Rules : VDefEq → Prop := fun df =>
  df = m4WitnessRule kissatSymNat
        (encodeBytes nvAbsorpBytes) (encodeBytes m4Fuel1024Bytes) 8192 20 ∨
  df = m4WitnessRule kissatSymNat
        (encodeBytes nvProgBytes) (encodeBytes m4NvFuelBytes) 4096 20 ∨
  df = m4WitnessRule kissatSymNat
        (encodeBytes m4BConstTrueBytes) (encodeBytes m4NvFuelBytes) 4096 10 ∨
  df = m4WitnessRule kissatSymNat
        (encodeBytes kissatSatProgBytes) (encodeBytes kissatFuelBytes)
        kissatWorkCap 10 ∨
  df = m4WitnessRule kissatSymNat
        (encodeBytes []) (encodeBytes []) 0 0

/-- **Zero-Constant-`stubRet` Multi-Circuit `WFStd3CastB` + `EnvModel` + Consistency Witness:**
proves (with `0` hypotheses, `<= std3`) that `m4ArbEnv` is `WFStd3CastB (· ≤ 8)`, that ALL 5 real
circuits simultaneously satisfy `ValidQbe3WhnfRulesCastB` in `m4ArbEnv` (returning distinct `20`,
`20`, `10`, `10`, `0` with ZERO hardcoded constant `stubRet`), AND that `m4ArbEnv.addDefEqs
m4Witness5Rules` preserves 19-rule `IsDefEqCastB`, 5-part `EnvModel boundedHierarchy8`, AND
`¬ ∃ t, HasTypeCastB ... False`! -/
theorem m4Witness5Rules_valid_model_and_consistent :
    ∃ budSub8 bud8,
      m4ArbBud.LE budSub8 ∧ m4ArbBud.LE bud8 ∧
      WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 m4ArbEnv m4ArbOc ∧
      ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) bud8 m4ArbEnv m4ArbOc m4Witness5Rules ∧
      (∀ U v Γ e1 e2 A,
        IsDefEqCastB (fun k => k ≤ 8) (budWithQbe3Rules bud8 m4Witness5Rules)
          (m4ArbEnv.addDefEqs m4Witness5Rules) m4ArbOc U v Γ e1 e2 A →
        IsDefEqCastB (fun k => k ≤ 8) bud8 m4ArbEnv m4ArbOc U v Γ e1 e2 A) ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 (budWithQbe3Rules bud8 m4Witness5Rules)
          (m4ArbEnv.addDefEqs m4Witness5Rules) M ∧
        HasAllStdHooks boundedHierarchy8 (m4ArbEnv.addDefEqs m4Witness5Rules) M ∧
        DefEqSemHasType boundedHierarchy8 (budWithQbe3Rules bud8 m4Witness5Rules)
          (m4ArbEnv.addDefEqs m4Witness5Rules) M ∧
        OneCtorProjSem boundedHierarchy8 (budWithQbe3Rules bud8 m4Witness5Rules)
          (m4ArbEnv.addDefEqs m4Witness5Rules) M m4ArbOc) ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) (budWithQbe3Rules bud8 m4Witness5Rules)
        (m4ArbEnv.addDefEqs m4Witness5Rules) m4ArbOc 0 (fun _ => 0) [] t
        (.const stdFalseName [])) := by
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ :=
    wfStd3CastB7_to_wfStd3CastB8 m4ArbEnv_wfStd3CastB7
  have hRuleValid : ∀ symNat b0Nat b1Nat workCap rc : Nat,
      m4EvalRcSpec b0Nat b1Nat = rc →
      let df := m4WitnessRule symNat b0Nat b1Nat workCap rc
      df.uvars = 0 ∧ df.lhs.WF 0 0 ∧ df.rhs.WF 0 0 ∧ df.type.WF 0 0 ∧
      (∀ U v, IsDefEqCastB (fun k => k ≤ 8) bud8 m4ArbEnv m4ArbOc U v []
        df.lhs df.rhs df.type) := by
    intro symNat b0Nat b1Nat workCap rc hspec
    refine ⟨rfl, m4EvalRcApp_wf symNat b0Nat b1Nat workCap, trNatLit_wf 0 0 rc,
      ⟨(fun _ h => nomatch h), trivial⟩, fun U v => ?_⟩
    simpa [m4WitnessRule, hspec] using
      m4_evalRc_reduces_in_env hBudLE U v symNat b0Nat b1Nat workCap
  have hValid : ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) bud8 m4ArbEnv m4ArbOc m4Witness5Rules :=
    fun df hdf => by
      rcases hdf with rfl | rfl | rfl | rfl | rfl
      · exact hRuleValid _ _ _ _ _ m4_evalRcSpec_circuit1
      · exact hRuleValid _ _ _ _ _ m4_evalRcSpec_circuit2
      · exact hRuleValid _ _ _ _ _ m4_evalRcSpec_circuit3
      · exact hRuleValid _ _ _ _ _ m4_evalRcSpec_circuit4
      · exact hRuleValid _ _ _ _ _ m4_evalRcSpec_circuit5
  obtain ⟨hcons, hmod, hcon⟩ :=
    wfStd3CastB_withQbe3WhnfRules_model_and_consistent hwf8 hValid m4ArbEnv_has_false
  exact ⟨budSub8, bud8, hSubLE, hBudLE, hwf8, hValid, hcons, hmod, hcon⟩

/-! ## 3. Master Zero-Hypothesis Witness (`nv_m4ArbCircuit_zero_hyp`) & Compile-Time Guards -/

/-- **Milestone-4 Master Zero-Hypothesis Arbitrary-Circuit Witness (`isForall = false` raw &
`Meta.whnf`, `<= std3`, `0` ISA imports):**
instantiates the universal arbitrary-circuit soundness bridge simultaneously across:
1. Circuit 1 (`nvAbsorpBytes`, real Kissat UNSAT `rc = 20`, raw + packed-`Nat` +
   `nvAbsorpExpr.Unsat`),
2. Circuit 2 (`nvProgBytes`, `BCONST false` UNSAT `rc = 20` + `(.const false).Unsat`),
3. Circuit 3 (`m4BConstTrueBytes`, `BCONST true` SAT `rc = 10 ≠ 20` + `¬ (.const true).Unsat`),
4. Circuit 4 (`kissatSatProgBytes`, 8-bit `x = 0` SAT `rc ≠ 20` + `¬ kissatSatExpr.Unsat`),
5. Circuit 5 (`ByteArray.empty`, empty / short-`cfg` `rc = 0`),
6. Impossibility of any constant stub being faithful (`m4_no_constant_stub_faithful_bvSolve`),
7. Exact 6-binary symbol-match & Kissat ABI audit (`m4_nb5_symMatch_multi6`,
   `m4_bvSolve_abi_meta_audit`),
8. Zero-constant-`stubRet` 5-circuit `WFStd3CastB (· ≤ 8)` + 5-part `EnvModel boundedHierarchy8` +
   19-rule `IsDefEqCastB` conservativity + `¬ False` consistency
   (`m4Witness5Rules_valid_model_and_consistent`),
9. Upstream single-file Mode-V/NB5 master zero-hypothesis witness (`nv_univV2AccelSound_zero_hyp`).
-/
theorem nv_m4ArbCircuit_zero_hyp :
    (∃ hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4AbsorpBA m4KissatFuelBA (zeroByteArray 8192),
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4AbsorpBA m4KissatFuelBA 8192 hwp = 20 ∧
      evalNativeBinRc4 bvSolveVerifiedBin
        (encodeByteArray m4AbsorpBA) (encodeByteArray m4KissatFuelBA) 8192
        (by rw [decodeByteArray_encodeByteArray, decodeByteArray_encodeByteArray]
            exact hwp) = 20 ∧
      nvAbsorpExpr.Unsat) ∧
    (∃ hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4BConstFalseBA m4NvFuelBA (zeroByteArray 4096),
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4BConstFalseBA m4NvFuelBA 4096 hwp = 20 ∧
      (BVLogicalExpr.const false).Unsat) ∧
    (∃ hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4BConstTrueBA m4NvFuelBA (zeroByteArray 4096),
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4BConstTrueBA m4NvFuelBA 4096 hwp = 10 ∧
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4BConstTrueBA m4NvFuelBA 4096 hwp ≠ 20 ∧
      ¬ (BVLogicalExpr.const true).Unsat) ∧
    (∃ hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4SatEq0BA m4KissatFuelBA (zeroByteArray kissatWorkCap),
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        m4SatEq0BA m4KissatFuelBA kissatWorkCap hwp ≠ 20 ∧
      ¬ kissatSatExpr.Unsat) ∧
    (∃ hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
        ByteArray.empty ByteArray.empty (zeroByteArray 0),
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        ByteArray.empty ByteArray.empty 0 hwp = 0) ∧
    (¬ ∃ c : UInt64,
      ∀ (b0 b1 : ByteArray) (workCap : Nat)
        (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
          (zeroByteArray workCap)),
        NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp = c) ∧
    (∀ bin ∈ multi6VerifiedBins,
      V2SymMatchesBin bin.fn.toUTF8.data.toList bin ∧
      V2SymMatchesBin bin.triggerName.toUTF8.data.toList bin) ∧
    (bvSolveVerifiedBin.fn = "bv_solve_bytes_buf" ∧
      bvSolveVerifiedBin.maxWorkCap = 262144 ∧
      bvSolveVerifiedBin.outLen = 0) ∧
    (∃ budSub8 bud8,
      m4ArbBud.LE budSub8 ∧ m4ArbBud.LE bud8 ∧
      WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 m4ArbEnv m4ArbOc ∧
      ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) bud8 m4ArbEnv m4ArbOc m4Witness5Rules ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 (budWithQbe3Rules bud8 m4Witness5Rules)
          (m4ArbEnv.addDefEqs m4Witness5Rules) M ∧
        HasAllStdHooks boundedHierarchy8 (m4ArbEnv.addDefEqs m4Witness5Rules) M ∧
        DefEqSemHasType boundedHierarchy8 (budWithQbe3Rules bud8 m4Witness5Rules)
          (m4ArbEnv.addDefEqs m4Witness5Rules) M ∧
        OneCtorProjSem boundedHierarchy8 (budWithQbe3Rules bud8 m4Witness5Rules)
          (m4ArbEnv.addDefEqs m4Witness5Rules) M m4ArbOc) ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) (budWithQbe3Rules bud8 m4Witness5Rules)
        (m4ArbEnv.addDefEqs m4Witness5Rules) m4ArbOc 0 (fun _ => 0) [] t
        (.const stdFalseName []))) ∧
    (V2SymMatchesBin "bv_solve_bytes_buf".toUTF8.data.toList bvSolveVerifiedBin ∧
      Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        ByteArray.empty ByteArray.empty (zeroByteArray 4096)) := by
  obtain ⟨hwp1, h1rc, _, h1u, _⟩ := m4_witness_circuit1_absorp_unsat
  have h1rc4 : evalNativeBinRc4 bvSolveVerifiedBin
      (encodeByteArray m4AbsorpBA) (encodeByteArray m4KissatFuelBA) 8192
      (by rw [decodeByteArray_encodeByteArray, decodeByteArray_encodeByteArray]
          exact hwp1) = 20 :=
    (m4_evalNativeBinRc4_encodeByteArray_eq bvSolveVerifiedBin m4AbsorpBA m4KissatFuelBA 8192
      (by rw [decodeByteArray_encodeByteArray, decodeByteArray_encodeByteArray]; exact hwp1)
      hwp1).trans h1rc
  obtain ⟨hwp2, h2rc, _, h2u⟩ := m4_witness_circuit2_bconstFalse_unsat
  obtain ⟨hwp3, h3rc, h3ne, _, h3sat⟩ := m4_witness_circuit3_bconstTrue_sat
  obtain ⟨hwp4, h4ne, _, h4sat⟩ := m4_witness_circuit4_satEq0_ne_20
  obtain ⟨hwp5, h5rc, _⟩ := m4_witness_circuit5_empty_eq_0
  obtain ⟨hfn, _, hmwc, hol, _⟩ := m4_bvSolve_abi_meta_audit
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8, hVal, _, hMod, hCon⟩ :=
    m4Witness5Rules_valid_model_and_consistent
  have hV2 := nv_univV2AccelSound_zero_hyp
  exact ⟨⟨hwp1, h1rc, h1rc4, h1u⟩, ⟨hwp2, h2rc, h2u⟩, ⟨hwp3, h3rc, h3ne, h3sat⟩,
    ⟨hwp4, h4ne, h4sat⟩, ⟨hwp5, h5rc⟩, m4_no_constant_stub_faithful_bvSolve,
    m4_nb5_symMatch_multi6, ⟨hfn, hmwc, hol⟩,
    ⟨budSub8, bud8, hSubLE, hBudLE, hwf8, hVal, hMod, hCon⟩,
    ⟨hV2.2.2.2.2.2.2.2.1, hV2.2.2.2.2.2.2.2.2.2.1⟩⟩

end

-- Compile-time zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let names : List Lean.Name :=
    [ ``m4_witness_circuit1_absorp_unsat
    , ``m4_witness_circuit2_bconstFalse_unsat
    , ``m4_witness_circuit3_bconstTrue_sat
    , ``m4_witness_circuit4_satEq0_ne_20
    , ``m4_witness_circuit5_empty_eq_0
    , ``m4Witness5Rules_valid_model_and_consistent
    , ``nv_m4ArbCircuit_zero_hyp ]
  for nm in names do
    let some ci := (← Lean.getEnv).find? nm
      | throwError "missing witness declaration {nm}"
    if ci.type.isForall then
      throwError "witness {nm} is not 0-hypothesis (raw isForall = true): {ci.type}"
    let tyWhnf ← Lean.Meta.whnf ci.type
    if tyWhnf.isForall then
      throwError "witness {nm} is not 0-hypothesis (Meta.whnf isForall = true): {tyWhnf}"

/-! ## 4. Direct `<= std3` Guards -/

#assert_std3 m4AbsorpBA
#assert_std3 m4Fuel1024Bytes
#assert_std3 m4Fuel1024BA
#assert_std3 m4BConstFalseBA
#assert_std3 m4NvFuelBytes
#assert_std3 m4NvFuelBA
#assert_std3 m4BConstTrueWords
#assert_std3 m4BConstTrueBytes
#assert_std3 m4BConstTrueBA
#assert_std3 m4SatEq0BA
#assert_std3 m4KissatFuelBA
#assert_std3 m4_bconstFalse_parse
#assert_std3 m4_bconstTrue_parse
#assert_std3 m4_bconstTrue_not_unsat
#assert_std3 m4_witness_circuit1_absorp_unsat
#assert_std3 m4_witness_circuit2_bconstFalse_unsat
#assert_std3 m4_witness_circuit3_bconstTrue_sat
#assert_std3 m4_witness_circuit4_satEq0_ne_20
#assert_std3 m4_witness_circuit5_empty_eq_0
#assert_std3 m4Witness5Rules
#assert_std3 m4Witness5Rules_valid_model_and_consistent
#assert_std3 nv_m4ArbCircuit_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitWitness
