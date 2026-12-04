/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Proofs.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Bitblast.Src.Full
public import LeanQbe.T.Examples.Bitblast.Spec.Driver
public import LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas

/-!
# Arch-Free Verified `bv_solve_bytes` Procedure (`LeanQbe.T.Examples.Native.BvSolve`)

Portable, ISA-free (`0` Amd64 / Arm64 imports, `0` Kissat `Build` imports, `<= std3`)
QBE-IR `BVP1` bitblast + Kissat UNSAT solver packaged as a `QbeUnit` and `NativeProc`:
- `bvSolveUnit`: verified `485`-function `QbeUnit` (`bitblastPlanLinkedModOfPkg` over
  `kissatUnsatPkg` + `fullPlan`, `0` externs, `0` exits).
- `bvSolveAbi`, `bvSolveDom`, `bvSolvePost`: byte-buffer C ABI (`abi.outs := #[]`),
  length-only domain, and UNSAT soundness postcondition (`rc = 20 → prog.Unsat`).
- `bvSolve_callSpec`, `bvSolveProc`: proved once at the QBE-IR level for every scratch length
  `workLen` and `fuel`, shared by both x86-64 and AArch64 realizations.
- `bvWordsEncodeSplit`, `unsat_of_bv_solve_sizedBytes`: `O(m log m)` balanced divide-and-conquer
  word-stream encoding bridge avoiding `O(len^2)` `decodeBytesAux` kernel evaluation.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.BvSolve

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge

private theorem kissatModule_bitblastModule_disj_bool :
    (kissatUnsatPkg.mod.fns.map Fn.name).all
      (fun s => !(bitblastModule.fns.map Fn.name).contains s) = true := by
  t_kernel_rfl

public theorem kissatModule_bitblastModule_disj :
    ∀ s ∈ kissatUnsatPkg.mod.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name := by
  intro s hs hbb
  have h1 := List.all_eq_true.mp kissatModule_bitblastModule_disj_bool s hs
  rw [List.contains_iff_mem.mpr hbb] at h1
  cases h1

/-- Verified QBE unit for linked `Kissat + Bitblast` (`485` fns, `0` externs, `0` exits). -/
@[expose] public def bvSolveUnit : QbeUnit where
  mod := bitblastPlanLinkedModOfPkg kissatUnsatPkg fullPlan
  env := bitblastLinkedEnvOfPkg kissatUnsatPkg
  modOk := bitblastPlanLinkedEnv_moduleOk kissatUnsatPkg fullPlan rfl rfl rfl
    kissatModule_bitblastModule_disj

/-- Byte-buffer C ABI for `bv_solve_bytes(prog_ptr, prog_len, work_ptr, work_cap, fuel)`
with zero-initialized mutable scratch `#[workLen]` and `outs := #[]`. -/
@[expose] public def bvSolveAbi (workLen : Nat := 262144) (fuel : Nat := 15000000) :
    NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .imm fuel.toUInt64]
    #[workLen]

/-- Decidable input domain for `bv_solve_bytes` (`prog` bytes + scratch `≤ 2^40` B). -/
@[expose] public def bvSolveDom (workLen : Nat := 262144) (fuel : Nat := 15000000) :
    NativeDom :=
  nativeArenaDom (bvSolveAbi workLen fuel) maxNativeArenaBytes

/-- Soundness postcondition: `rc = 20` certifies `ins[0]` parses as a `BVP1` UNSAT formula. -/
@[expose] public def bvSolvePost : NativePost := fun ins obs =>
  obs.rc = 20#64 → (h : 0 < ins.size) →
    ∀ prog : BVLogicalExpr, BVProg.parse ins[0] = some prog → prog.Unsat

/-- Arch-free `QbeCallSpec` proof for `bv_solve_bytes` at any `workLen` and `fuel`. -/
public theorem bvSolve_callSpec (workLen : Nat := 262144) (fuel : Nat := 15000000) :
    QbeCallSpec bvSolveUnit "bv_solve_bytes" (bvSolveAbi workLen fuel)
      (bvSolveDom workLen fuel) bvSolvePost := by
  refine ⟨LeanQbe.T.Examples.Bitblast.Src.Driver.bv_solve_bytes_body,
    bvSolveBytesFn_mem_planLinked kissatUnsatPkg fullPlan, rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (bvSolveAbi workLen fuel).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (bvSolveAbi workLen fuel).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : (bvSolveAbi workLen fuel).wellFormed ins.size = true :=
    NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, bvSolveAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen1 : 1 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by
    simpa [bvSolveAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen1
  · rcases scrBufs with _ | ⟨⟨p1, b1⟩, scrRest⟩
    · simp at hscrLen1
    · rcases scrRest with _ | ⟨_, _⟩
      · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
        have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnws (p1, b1) (by simp)
        have hplen : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hwlen : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hm' : (bytes p0 b0 ⋆ region p1 (BitVec.ofNat 64 b1.length).toNat ⋆
            arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
          have hreg : ((Eq (b0.At p0) ⋆ arenaMem inRest) ⋆ region p1 b1.length) m :=
            sep_mono_r (fun _ hf => ⟨b1, rfl, hf.symm⟩) hm
          have hassoc : ((Eq (b0.At p0) ⋆ arenaMem inRest) ⋆ region p1 b1.length) =
              (bytes p0 b0 ⋆ region p1 b1.length ⋆ arenaMem inRest) := by
            rw [sep_assoc (Eq (b0.At p0)), sep_comm (arenaMem inRest) (region p1 b1.length)]
            simp only [bytes, sep_assoc]
          rw [hwlen]; exact sep_cast hreg hassoc
        obtain ⟨pre, post, hsplit⟩ :=
          List.append_of_mem (bvSolveBytesFn_mem_planLinked kissatUnsatPkg fullPlan)
        exact (bvSolveUnit.modOk.fnsOk pre
          LeanQbe.T.Examples.Bitblast.Proofs.Full.bvSolveBytesFn post hsplit).2.2 _ m _ _
          (bitblastLinked_bvSolveBytesSpec kissatUnsatPkg
            ⟨b0, arenaMem inRest, hplen, hm', fun r m' _ hunsat _ =>
              ⟨#[], ArenaReadsOuts.empty, fun h20 hpos => by
                have hb0 : b0 = ins[0] := hinEq 0 hpos
                rw [← hb0]; exact hunsat h20⟩⟩)
      · simp at hscrLen1

/-- Arch-free `NativeProc` for `bv_solve_bytes` with `workLen` and `fuel`. -/
@[expose] public def bvSolveProc (workLen : Nat := 262144) (fuel : Nat := 15000000) :
    NativeProc where
  unit := bvSolveUnit
  fn := "bv_solve_bytes"
  abi := bvSolveAbi workLen fuel
  dom := bvSolveDom workLen fuel
  post := bvSolvePost
  spec := bvSolve_callSpec workLen fuel

/-- Domain validity helper for single-buffer `BVP1` inputs within `maxNativeArenaBytes`. -/
public theorem bvSolveDom_of_len_le {w fuel : Nat} {a : List UInt8}
    (hle : a.length + w ≤ maxNativeArenaBytes) :
    bvSolveDom w fuel #[a] = true := by
  simp only [bvSolveDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, bvSolveAbi, NativeAbi.ofArgs],
    ?_⟩
  simp only [bvSolveAbi, NativeAbi.ofArgs, List.toList_toArray, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

/-! ## `O(m log m)` Balanced-Split `BVP1` Word Encoding Bridge -/

/-- Balanced divide-and-conquer little-endian encoding of a 32-bit word stream (`O(m log m)`
shifts and adds, zero bignum division). -/
@[expose] public def bvWordsBodyEncode : List Nat → Nat → Nat
  | [], _ => 0
  | [w], _ => w
  | ws, fuel + 1 =>
    let mid := ws.length / 2
    let lo := ws.take mid
    let hi := ws.drop mid
    bvWordsBodyEncode lo fuel + (bvWordsBodyEncode hi fuel <<< (32 * mid))
  | ws, 0 =>
    ws.foldr (fun w acc => w + (acc <<< 32)) 0

/-- Sentineled `BVP1` word-stream literal (`bvWordsBodyEncode ws ws.length + 2 ^ (32 * ws.length)`).
-/
@[expose] public def bvWordsEncodeSplit (ws : List Nat) : Nat :=
  bvWordsBodyEncode ws ws.length + (1 <<< (32 * ws.length))

private def AllU32 (ws : List Nat) : Prop :=
  ∀ w ∈ ws, w < BVProg.u32Bound

private theorem allU32_of_isU32_and {w : Nat} {ws : List Nat}
    (hw : BVProg.isU32 w = true) (hws : AllU32 ws) : AllU32 (w :: ws) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Nat.blt_eq.mp hw
  · exact hws x hx

private theorem parseVars_allU32 {n idx : Nat} {vars vars' : BVProg.BinTree BVProg.VarEntry}
    {ws rest : List Nat}
    (h : BVProg.parseVars n idx vars ws = some (vars', rest))
    (hrest : AllU32 rest) : AllU32 ws := by
  induction n generalizing idx vars ws with
  | zero =>
    simp only [BVProg.parseVars, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact hrest
  | succ n ih =>
    rcases ws with _ | ⟨bvIdx, _ | ⟨width, rest0⟩⟩
    · simp [BVProg.parseVars] at h
    · simp [BVProg.parseVars] at h
    · unfold BVProg.parseVars at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        exact allU32_of_isU32_and hok.1 (allU32_of_isU32_and hok.2 (ih h))
      · simp at h

private theorem parseCwords_allU32 {n idx : Nat} {cw cw' : BVProg.BinTree Nat}
    {ws rest : List Nat}
    (h : BVProg.parseCwords n idx cw ws = some (cw', rest))
    (hrest : AllU32 rest) : AllU32 ws := by
  induction n generalizing idx cw ws with
  | zero =>
    simp only [BVProg.parseCwords, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact hrest
  | succ n ih =>
    rcases ws with _ | ⟨w, rest0⟩
    · simp [BVProg.parseCwords] at h
    · unfold BVProg.parseCwords at h
      split at h
      · rename_i hok
        exact allU32_of_isU32_and hok (ih h)
      · simp at h

private theorem parseNodes_allU32 {vars : BVProg.BinTree BVProg.VarEntry}
    {cwords : BVProg.BinTree Nat} {n idx : Nat} {nodes nodes' : BVProg.BinTree BVProg.ProgNode}
    {ws : List Nat}
    (h : BVProg.parseNodes vars cwords n idx nodes ws = some (nodes', [])) : AllU32 ws := by
  induction n generalizing idx nodes ws with
  | zero =>
    simp only [BVProg.parseNodes, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    intro x hx; cases hx
  | succ n ih =>
    rcases ws with _ | ⟨op, _ | ⟨w, _ | ⟨a, _ | ⟨b, _ | ⟨c, rest0⟩⟩⟩⟩⟩
    · simp [BVProg.parseNodes] at h
    · simp [BVProg.parseNodes] at h
    · simp [BVProg.parseNodes] at h
    · simp [BVProg.parseNodes] at h
    · simp [BVProg.parseNodes] at h
    · unfold BVProg.parseNodes at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        split at h
        · exact allU32_of_isU32_and hok.1.1.1.1 (allU32_of_isU32_and hok.1.1.1.2
            (allU32_of_isU32_and hok.1.1.2 (allU32_of_isU32_and hok.1.2
              (allU32_of_isU32_and hok.2 (ih h)))))
        · simp at h
      · simp at h

private theorem parseWords_allU32 {ws : List Nat} {e : BVLogicalExpr}
    (h : BVProg.parseWords ws = some e) : AllU32 ws := by
  rcases ws with _ | ⟨magic, _ | ⟨ver, _ | ⟨nVars, _ | ⟨nNodes, _ | ⟨nCwords,
      _ | ⟨root, _ | ⟨r0, _ | ⟨r1, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [BVProg.parseWords] at h
  · simp [BVProg.parseWords] at h
  · simp [BVProg.parseWords] at h
  · simp [BVProg.parseWords] at h
  · simp [BVProg.parseWords] at h
  · simp [BVProg.parseWords] at h
  · simp [BVProg.parseWords] at h
  · simp [BVProg.parseWords] at h
  · rw [BVProg.parseWords] at h
    split at h
    · rename_i hhdr
      simp only [Bool.and_eq_true] at hhdr
      rcases hvars : BVProg.parseVars nVars 0 .empty rest with _ | ⟨vars, rest1⟩
      · rw [hvars] at h; simp at h
      · rw [hvars] at h; dsimp only at h
        rcases hcws : BVProg.parseCwords nCwords 0 .empty rest1 with _ | ⟨cwords, rest2⟩
        · rw [hcws] at h; simp at h
        · rw [hcws] at h; dsimp only at h
          rcases hnds : BVProg.parseNodes vars cwords nNodes 0 .empty rest2 with
            _ | ⟨nodes, rest3⟩
          · rw [hnds] at h; simp at h
          · rw [hnds] at h
            rcases rest3 with _ | ⟨_, _⟩
            · have hall2 := parseNodes_allU32 hnds
              have hall1 := parseCwords_allU32 hcws hall2
              have hall0 := parseVars_allU32 hvars hall1
              exact allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.1.1.1
                (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.1.1.2
                (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.1.2
                (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.2
                (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.2
                (allU32_of_isU32_and hhdr.1.1.1.1.1.1.2
                (allU32_of_isU32_and hhdr.1.1.1.1.1.2
                (allU32_of_isU32_and hhdr.1.1.1.1.2 hall0)))))))
            · simp at h
    · simp at h

private theorem wordsToBytesLE_length (ws : List Nat) :
    (BVProg.wordsToBytesLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => simp only [BVProg.wordsToBytesLE, List.length_cons, ih]; omega

private theorem wordsToBytesLE_append (xs ys : List Nat) :
    BVProg.wordsToBytesLE (xs ++ ys) =
      BVProg.wordsToBytesLE xs ++ BVProg.wordsToBytesLE ys := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, BVProg.wordsToBytesLE, ih]

private theorem littleEndian_wordsToBytesLE_singleton {w : Nat} (hw : w < BVProg.u32Bound) :
    littleEndian (BVProg.wordsToBytesLE [w]) = w := by
  unfold BVProg.wordsToBytesLE BVProg.u32Bound at *
  simp only [littleEndian, Nat.toUInt8, UInt8.toNat_ofNat',
    Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 256)]
  have hz : littleEndian (BVProg.wordsToBytesLE []) = 0 := rfl
  rw [hz]
  have hb0 : w % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : (w / 256) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb2 : (w / 65536) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb3 : (w / 16777216) % 256 < 256 := Nat.mod_lt _ (by decide)
  omega

private theorem foldr_wordsToBytesLE (ws : List Nat) (h : AllU32 ws) :
    ws.foldr (fun w acc => w + (acc <<< 32)) 0 = littleEndian (BVProg.wordsToBytesLE ws) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hw : w < BVProg.u32Bound := h w List.mem_cons_self
    have hrest : AllU32 rest := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hcons : BVProg.wordsToBytesLE (w :: rest) =
        BVProg.wordsToBytesLE [w] ++ BVProg.wordsToBytesLE rest := by
      simpa using wordsToBytesLE_append [w] rest
    rw [List.foldr_cons, ih hrest, hcons, littleEndian_append,
      littleEndian_wordsToBytesLE_singleton hw, wordsToBytesLE_length]
    simp [Nat.shiftLeft_eq, Nat.mul_comm]

/-- `bvWordsBodyEncode` matches `littleEndian (BVProg.wordsToBytesLE ws)` for any fuel. -/
public theorem bvWordsBodyEncode_eq (ws : List Nat) (fuel : Nat)
    (h : ∀ w ∈ ws, w < BVProg.u32Bound) :
    bvWordsBodyEncode ws fuel = littleEndian (BVProg.wordsToBytesLE ws) := by
  induction fuel generalizing ws with
  | zero =>
    cases ws with
    | nil => rfl
    | cons w rest =>
      cases rest with
      | nil => exact (littleEndian_wordsToBytesLE_singleton (h w List.mem_cons_self)).symm
      | cons w2 rest2 => exact foldr_wordsToBytesLE (w :: w2 :: rest2) h
  | succ fuel ih =>
    cases ws with
    | nil => rfl
    | cons w rest =>
      cases rest with
      | nil => exact (littleEndian_wordsToBytesLE_singleton (h w List.mem_cons_self)).symm
      | cons w2 rest2 =>
        let ws' := w :: w2 :: rest2
        let mid := ws'.length / 2
        let lo := ws'.take mid
        let hi := ws'.drop mid
        have hlo : ∀ x ∈ lo, x < BVProg.u32Bound := fun x hx => h x (List.mem_of_mem_take hx)
        have hhi : ∀ x ∈ hi, x < BVProg.u32Bound := fun x hx => h x (List.mem_of_mem_drop hx)
        have hloLen : lo.length = mid := List.length_take_of_le (Nat.div_le_self _ _)
        have hcat : ws' = lo ++ hi := (List.take_append_drop mid ws').symm
        change bvWordsBodyEncode lo fuel + (bvWordsBodyEncode hi fuel <<< (32 * mid)) =
          littleEndian (BVProg.wordsToBytesLE ws')
        rw [ih lo hlo, ih hi hhi]
        conv => rhs; rw [hcat, wordsToBytesLE_append, littleEndian_append, wordsToBytesLE_length,
          hloLen]
        simp [Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_assoc]

/-- `bvWordsEncodeSplit` equals `encodeBytes (BVProg.wordsToBytesLE ws)`. -/
public theorem bvWordsEncodeSplit_eq (ws : List Nat) (h : ∀ w ∈ ws, w < BVProg.u32Bound) :
    bvWordsEncodeSplit ws = encodeBytes (BVProg.wordsToBytesLE ws) := by
  unfold bvWordsEncodeSplit encodeBytes
  rw [bvWordsBodyEncode_eq ws ws.length h, wordsToBytesLE_length, Nat.shiftLeft_eq,
    show 8 * (4 * ws.length) = 32 * ws.length by omega]
  simp

/-- Top-level `O(m log m)` UNSAT consumer bridge from `bvSolvePost` + `BVProg.parseWords` +
`bvWordsEncodeSplit`. -/
public theorem unsat_of_bv_solve_sizedBytes
    (ws : List Nat) (e : BVLogicalExpr) (n : Nat)
    (obsPost : bvSolvePost (sizedInputs #[⟨4 * ws.length, n⟩]) ⟨20#64, sizedOutputs #[]⟩)
    (hparse : BVProg.parseWords ws = some e)
    (hnat : bvWordsEncodeSplit ws = n) :
    e.Unsat := by
  have hall : ∀ w ∈ ws, w < BVProg.u32Bound := parseWords_allU32 hparse
  have henc : encodeBytes (BVProg.wordsToBytesLE ws) = n :=
    (bvWordsEncodeSplit_eq ws hall).symm.trans hnat
  have hsz : (⟨4 * ws.length, n⟩ : SizedBytes) = SizedBytes.ofList (BVProg.wordsToBytesLE ws) := by
    simp only [SizedBytes.ofList, wordsToBytesLE_length, henc]
  have hpos : 0 < (sizedInputs #[⟨4 * ws.length, n⟩]).size := by simp [sizedInputs]
  have hin0 : (sizedInputs #[⟨4 * ws.length, n⟩])[0]'hpos = BVProg.wordsToBytesLE ws := by
    simp only [sizedInputs, Array.getElem_map]
    change (⟨4 * ws.length, n⟩ : SizedBytes).toList = BVProg.wordsToBytesLE ws
    rw [hsz, SizedBytes.toList_ofList]
  exact obsPost rfl hpos e (by rw [hin0]; exact BVProg.parse_wordsToBytesLE hparse)

end LeanQbe.T.Examples.Native.BvSolve
