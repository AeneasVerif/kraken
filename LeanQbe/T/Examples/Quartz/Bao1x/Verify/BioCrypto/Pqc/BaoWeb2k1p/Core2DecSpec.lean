/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2SubrCodec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2DoNtt
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2BmacCore
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 `.Lcmd_dec_decomp` Pure Spec, Prologue & Epilogue (`Core2DecSpec`)

Pure functional specification, FIPS 203 `ByteDecode_d`/`Decompress_d` + CT `ek_bad` (`< 3329`)
soundness, and `C2Reach` prologue (`0x63c → 0x684`) / epilogue (`0x6f0 → 0x070`) for
`.Lcmd_dec_decomp` of `baoweb_2k1p_768_c2`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Pure Functional Model & FIPS 203 `ByteDecode_d` / `Decompress_d` Soundness -/

/-- Decoded/decompressed 16-bit lane value produced by `.Ldec_got` for coefficient `i < 256`. -/
noncomputable def core2DecVal (kind : Fin 4) (ws : List (BitVec 32)) (i : Nat) : Nat :=
  let d := core2KindD kind
  let raw := rawDecodeCoeff d ws i
  if kind.val = 3 then raw else decompress d raw

/-- CT `ek_bad` flag accumulated across `i < m` during `d = 12` decode (`OR` of `raw ≥ 3329`). -/
noncomputable def core2DecFlagAt (kind : Fin 4) (initFlag : BitVec 32)
    (ws : List (BitVec 32)) (m : Nat) : BitVec 32 :=
  if kind.val = 3 then
    (List.range m).foldl
      (fun acc i => acc ||| (if rawDecodeCoeff 12 ws i < mlkemQ then 0#32 else 1#32)) initFlag
  else initFlag

/-- Stack state after `.Ldec_loop` (before optional `do_ntt`), writing `buf` and `st[3], st[6]`. -/
noncomputable def core2DecLoopStack (kind : Fin 4) (buf addMode clrFlag : Bool)
    (ws : List (BitVec 32)) (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 :=
  let base := polyBufWordOff buf
  let initFlag := if clrFlag then 0#32 else st ⟨3, by decide⟩
  let endFlag := core2DecFlagAt kind initFlag ws 256
  fun i =>
    if i.val = 3 then endFlag
    else if i.val = 6 then polyBufAddr buf
    else if base ≤ i.val ∧ i.val < base + 128 then
      let k := i.val - base
      let oldW := st i
      let lo0 := core2DecVal kind ws (2 * k)
      let hi0 := core2DecVal kind ws (2 * k + 1)
      let lo := if addMode then (lo0 + swarLo16 oldW.toNat) % 65536 else lo0 % 65536
      let hi := if addMode then (hi0 + swarHi16 oldW.toNat) % 65536 else hi0 % 65536
      BitVec.ofNat 32 (lo + 65536 * hi)
    else st i

/-- Full `.Lcmd_dec_decomp` stack transformation (loop + optional `do_ntt`). -/
noncomputable def swarCmdDecStack (kind : Fin 4) (buf addMode clrFlag doNtt : Bool)
    (ws : List (BitVec 32)) (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 :=
  let stL := core2DecLoopStack kind buf addMode clrFlag ws st
  if doNtt then swarDoNttStack buf 0x704#32 stL else stL

/-- Exact CT `ek_bad` characterization: for `d = 12` with `initFlag = 0`,
`core2DecFlagAt 3 0 ws 256 = 0#32` iff every 12-bit decoded coeff is `< 3329`
(iff `byteDecode12Checked (u32ListToBytesLE ws)` returns `some`). -/
theorem core2DecFlag_eq_zero_iff {ws : List (BitVec 32)} (hws : ws.length = 96) :
    let raw := (List.range mlkemN).map (rawDecodeCoeff 12 ws)
    (core2DecFlagAt ⟨3, by decide⟩ 0#32 ws 256 = 0#32 ↔ raw.all (· < mlkemQ) = true) ∧
    (core2DecFlagAt ⟨3, by decide⟩ 0#32 ws 256 = 0#32 →
      byteDecode12Checked (u32ListToBytesLE ws) = some raw) ∧
    (core2DecFlagAt ⟨3, by decide⟩ 0#32 ws 256 ≠ 0#32 →
      byteDecode12Checked (u32ListToBytesLE ws) = none) := by
  intro raw
  have hgo : ∀ m : Nat,
      ((List.range m).foldl (fun acc i => acc ||| (if rawDecodeCoeff 12 ws i <
        mlkemQ then 0#32 else 1#32))
        0#32 = 0#32) ↔ (∀ i < m, rawDecodeCoeff 12 ws i < mlkemQ) := by
    intro m; induction m with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      constructor
      · intro h0 i hi
        have hor : ∀ a b : BitVec 32, (a ||| b) = 0#32 → a = 0#32 ∧ b = 0#32 := by
          intro a b h
          refine ⟨BitVec.eq_of_getLsbD_eq fun k _ => ?_, BitVec.eq_of_getLsbD_eq fun k _ => ?_⟩
          · have hk := congrArg (fun x : BitVec 32 => x.getLsbD k) h
            simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hk
            rw [BitVec.getLsbD_zero]; exact hk.1
          · have hk := congrArg (fun x : BitVec 32 => x.getLsbD k) h
            simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hk
            rw [BitVec.getLsbD_zero]; exact hk.2
        have ⟨hL, hR⟩ := hor _ _ h0
        by_cases hir : i < r
        · exact ih.mp hL i hir
        · have heq : i = r := by omega
          subst heq
          by_cases hlt : rawDecodeCoeff 12 ws i < mlkemQ
          · exact hlt
          · simp [hlt] at hR
      · intro hall
        rw [ih.mpr (fun i hi => hall i (by omega))]
        simp [hall r (Nat.lt_succ_self r)]
  have hiff : core2DecFlagAt ⟨3, by decide⟩ 0#32 ws 256 = 0#32 ↔ raw.all (· < mlkemQ) = true := by
    unfold core2DecFlagAt; simp only [↓reduceIte, hgo 256]
    dsimp only [raw]; rw [List.all_eq_true]
    constructor
    · intro h x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi; exact decide_eq_true (h i hi)
    · intro h i hi
      have hm : rawDecodeCoeff 12 ws i ∈ raw := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      exact of_decide_eq_true (h _ hm)
  have hchk := rawDecodeCoeff_12_checked hws
  refine ⟨hiff, fun h0 => hchk.1 (hiff.mp h0), fun hne => ?_⟩
  have hf : raw.all (· < mlkemQ) = false := by
    cases h : raw.all (· < mlkemQ)
    · rfl
    · exact absurd (hiff.mpr h) hne
  exact hchk.2 hf

/-- Exact algebraic soundness of `core2DecLoopStack` in store mode (`addMode = false`):
- For `d ∈ {1, 4, 10}` (`kind ≠ 3`): `c2Poly stL buf =
  polyDecompress d (byteDecode d (u32ListToBytesLE ws))`,
  every coefficient `< 3329`.
- For `d = 12` (`kind = 3`): `c2Poly stL buf = (List.range 256).map (rawDecodeCoeff 12 ws)`,
  every coefficient `< 4096`, and if `ek_bad =
    0` then `< 3329` and matches `byteDecode12Checked`. -/
theorem core2DecLoopStack_store_sound (kind : Fin 4) (buf clrFlag : Bool)
    (ws : List (BitVec 32)) (hws : ws.length = 8 * core2KindD kind)
    (st : Fin 392 → BitVec 32) :
    let stL := core2DecLoopStack kind buf false clrFlag ws st
    (∀ i < mlkemN, (c2Poly stL buf).getD i 0 = core2DecVal kind ws i) ∧
    (kind.val ≠ 3 →
      c2Poly stL buf = polyDecompress (core2KindD kind) (byteDecode (core2KindD kind)
        (u32ListToBytesLE ws)) ∧
      ∀ i < mlkemN, (c2Poly stL buf).getD i 0 < mlkemQ) ∧
    (kind.val = 3 →
      c2Poly stL buf = (List.range mlkemN).map (rawDecodeCoeff 12 ws) ∧
      ∀ i < mlkemN, (c2Poly stL buf).getD i 0 < 4096) := by
  intro stL
  have hBaseGe : 8 ≤ polyBufWordOff buf :=
    (show ∀ b : Bool, 8 ≤ polyBufWordOff b by decide) buf
  have hDecompLt : ∀ (k : Fin 4), k.val ≠ 3 → ∀ r < 2 ^ core2KindD k,
      decompress (core2KindD k) r < mlkemQ := fun k hne r hr => by
    unfold decompress
    rcases k with ⟨kv, hkv⟩; dsimp only at hne
    have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> (simp only [core2KindD, mlkemQ] at hr ⊢; omega)
  have hValLt : ∀ i < mlkemN, core2DecVal kind ws i < 4096 := fun i _ => by
    unfold core2DecVal
    by_cases h3 : kind.val = 3
    · simp only [h3, ↓reduceIte]
      have hd12 : core2KindD kind = 12 := by unfold core2KindD; simp [h3]
      rw [hd12]; exact rawDecodeCoeff_lt 12 ws i
    · simp only [h3, ↓reduceIte]
      have h1 := hDecompLt kind h3 _ (rawDecodeCoeff_lt (core2KindD kind) ws i)
      dsimp only [mlkemQ] at h1; omega
  have hGet : ∀ i < mlkemN, (c2Poly stL buf).getD i 0 = core2DecVal kind ws i := fun i hi => by
    have hi2 : i / 2 < 128 := by dsimp only [mlkemN] at hi; omega
    dsimp only [c2Poly, c2PolyWords, c2StackSlice]
    rw [polyOfWords128_getD _ hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi2, ↓reduceDIte, Option.getD_some]
    dsimp only [stL, core2DecLoopStack]
    have hne3 : polyBufWordOff buf + i / 2 ≠ 3 := by omega
    have hne6 : polyBufWordOff buf + i / 2 ≠ 6 := by omega
    have hin : polyBufWordOff buf ≤ polyBufWordOff buf + i / 2 ∧
        polyBufWordOff buf + i / 2 < polyBufWordOff buf + 128 := by omega
    simp only [hne3, hne6, hin, and_self, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
    have hloLt : core2DecVal kind ws (2 * (i / 2)) < 4096 := hValLt _ (by dsimp only [mlkemN]
                                                                          omega)
    have hhiLt : core2DecVal kind ws (2 * (i / 2) + 1) < 4096 := hValLt _ (by dsimp only [mlkemN]
                                                                              omega)
    have htoNat : (BitVec.ofNat 32 (core2DecVal kind ws (2 * (i / 2)) % 65536 +
        65536 * (core2DecVal kind ws (2 * (i / 2) + 1) % 65536))).toNat =
        core2DecVal kind ws (2 * (i / 2)) + 65536 * core2DecVal kind ws (2 * (i / 2) + 1) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    by_cases he : i % 2 = 0
    · simp only [he, ↓reduceIte]; unfold swarLo16; rw [htoNat]
      have hrem : (core2DecVal kind ws (2 * (i / 2)) + 65536 * core2DecVal kind ws (2 * (i / 2) +
        1)) % 65536 =
          core2DecVal kind ws (2 * (i / 2)) := by omega
      rw [hrem, show 2 * (i / 2) = i by omega]
    · simp only [he, ↓reduceIte]; unfold swarHi16; rw [htoNat]
      have hdiv : (core2DecVal kind ws (2 * (i / 2)) + 65536 * core2DecVal kind ws (2 * (i / 2) +
        1)) / 65536 =
          core2DecVal kind ws (2 * (i / 2) + 1) := by omega
      rw [hdiv, show 2 * (i / 2) + 1 = i by omega]
  have hLenPoly : (c2Poly stL buf).length = mlkemN := by
    unfold c2Poly; exact polyOfWords128_length _
  refine ⟨hGet, fun hne => ?_, fun h3 => ?_⟩
  · have hdMem : core2KindD kind ∈ [1, 4, 10] :=
      (show ∀ k : Fin 4, k.val ≠ 3 → core2KindD k ∈ [1, 4, 10] by decide) kind hne
    have hdec := rawDecodeCoeff_eq_byteDecode hdMem hws
    refine ⟨?_, fun i hi => ?_⟩
    · unfold polyDecompress; rw [← hdec]
      apply List.ext_getElem (by rw [hLenPoly]; simp)
      intro i hi1 hi2
      have hiN : i < mlkemN := by rw [hLenPoly] at hi1; exact hi1
      have h1 := hGet i hiN; unfold core2DecVal at h1; simp only [hne, ↓reduceIte] at h1
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
        Option.getD_some] using h1
    · rw [hGet i hi]; unfold core2DecVal; simp only [hne, ↓reduceIte]
      exact hDecompLt kind hne _ (rawDecodeCoeff_lt (core2KindD kind) ws i)
  · have hd12 : core2KindD kind = 12 := by unfold core2KindD; simp [h3]
    refine ⟨?_, fun i hi => by rw [hGet i hi]; exact hValLt i hi⟩
    apply List.ext_getElem (by rw [hLenPoly]; simp)
    intro i hi1 hi2
    have hiN : i < mlkemN := by rw [hLenPoly] at hi1; exact hi1
    have h1 := hGet i hiN; unfold core2DecVal at h1; simp only [h3, ↓reduceIte, hd12] at h1
    rw [List.getElem_map, List.getElem_range]
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] using h1

/-! ## 2. Pure `C2Reach` Prologue (`0x63c → 0x684`) & Epilogue (`0x6f0 → 0x070`) -/

/-- Pure `C2Reach` spec for `.Lcmd_dec_decomp` prologue (`0x63c → 0x684`). -/
theorem c2_dec_prologue_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32}
    {csrs : CsrFile 32} {arg : BitVec 32}
    (hx2 : regs.get .x2 = 0x09e0#32) (hx3 : regs.get .x3 = 3329#32)
    (hx12 : regs.get .x12 = arg) (hst4 : st ⟨4, by decide⟩ = 0x0758#32) :
    let kind : Fin 4 := ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
    let d := core2KindD kind
    let buf := ((arg >>> 2) &&& 1#32) != 0#32
    let addMode := (arg &&& 8#32) != 0#32
    let clrFlag := (arg &&& 16#32) != 0#32
    let initFlag := if clrFlag then 0#32 else st ⟨3, by decide⟩
    let st1 := c2StackSet (c2StackSet st ⟨3, by decide⟩ initFlag) ⟨6, by decide⟩ (polyBufAddr buf)
    ∃ regs' lk,
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x63c⟩
        ⟨⟨regs', mkCore2Mem st1, csrs⟩, Int64.ofNat 0x684⟩ lk ∧
      C2LeakSafe lk ∧
      fetchPcsOfLeak lk =
        [0x63c#32, 0x640#32] ++ (if clrFlag then [0x644#32] else []) ++
        [0x648#32, 0x64c#32, 0x650#32] ++ fetchPcsOfLeak (c2GetBufPtrLeak buf 0x654#32) ++
        [0x654#32, 0x658#32] ++ fetchPcsOfLeak (c2GetCtblLeak kind 0x65c#32) ++
        [0x65c#32, 0x660#32, 0x664#32, 0x668#32, 0x66c#32, 0x670#32, 0x674#32, 0x676#32,
         0x678#32, 0x67a#32, 0x67c#32, 0x680#32] ∧
      regs'.get .x2 = 0x09e0#32 ∧ regs'.get .x3 = 3329#32 ∧
      regs'.get .x4 = initFlag ∧ regs'.get .x5 = BitVec.ofNat 32 d ∧
      regs'.get .x6 = (1#32 <<< d) - 1#32 ∧
      regs'.get .x7 = 1#32 <<< (d - 1) ∧
      regs'.get .x8 = 0#32 ∧ regs'.get .x9 = 0#32 ∧
      regs'.get .x10 = polyBufAddr buf ∧
      regs'.get .x11 = polyBufAddr buf + 512#32 ∧
      (regs'.get .x26 == 0#32) = decide (kind.val = 3) ∧
      (regs'.get .x27 == 0#32) = !addMode := by
  intro kind d buf addMode clrFlag initFlag st1
  have s0 := c2_step_imm (d := ⟨regs, mkCore2Mem st, csrs⟩) (rd := .x13) (v := arg &&& 16#32)
    (by decide) (c2_fd 0x63c 4 ⟨.ANDI .x13 .x12 (.int64 16)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x12, 16, rfl, by rw [hx12]; rfl⟩)))))
  let r1 := regs.set .x13 (arg &&& 16#32)
  have hbeqClr : (r1.get .x13 == r1.get .x0) = !clrFlag := by
    dsimp only [r1, clrFlag]; rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; simp [bne]
  have s1 := c2_step_branch (d := ⟨r1, mkCore2Mem st, csrs⟩) (tgt := 0x648) (taken := !clrFlag)
    (by decide) (by decide) (by decide)
    (c2_fd 0x640 4 ⟨.BEQ .x13 .x0 (.int64 8)⟩ (by decide +kernel))
    (Or.inl ⟨.x13, .x0, rfl, hbeqClr⟩) (by decide)
  let stA := c2StackSet st ⟨3, by decide⟩ initFlag
  have hClr : ∃ lkC, C2Reach ⟨⟨r1, mkCore2Mem st, csrs⟩,
    Int64.ofNat (if !clrFlag then 0x648 else 0x644)⟩
      ⟨⟨r1, mkCore2Mem stA, csrs⟩, Int64.ofNat 0x648⟩ lkC ∧
      C2LeakSafe lkC ∧ fetchPcsOfLeak lkC = (if clrFlag then [0x644#32] else []) := by
    by_cases hC : clrFlag = true
    · simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, stA, initFlag]
      have sc := c2_step_sw_stack (regs := r1) (st := st) (csrs := csrs) (idx := ⟨3, by decide⟩)
        (by decide) (c2_fd 0x644 4 ⟨.SW .x0
          { base := .x2, offset := .int64 12 }⟩ (by decide +kernel))
        (by dsimp only [r1]; rw [RegFile.get_set_of_ne _ (by decide), hx2]; decide)
      rw [RegFile.get_x0] at sc
      exact ⟨_, sc, c2LeakSafe_check_events _ (by decide +kernel), by decide⟩
    · have hCF : clrFlag = false := by cases h : clrFlag <;> simp_all
      have hstEq : st = stA := by
        funext i; dsimp only [stA, initFlag]
        simp only [hCF, Bool.false_eq_true, ↓reduceIte, c2StackSet]
        split <;> simp_all
      simp only [hCF, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      rw [hstEq]; exact ⟨[], C2Reach.refl _, c2LeakSafe_nil, rfl⟩
  rcases hClr with ⟨lkC, hClrR, hClrS, hClrPcs⟩
  have hBufBv : ((arg >>> 2) &&& 1#32) = if buf then 1#32 else 0#32 := by
    have haux : ∀ y : BitVec 32, (y &&& 1#32) = if ((y &&& 1#32) != 0#32) then 1#32 else 0#32 :=
      fun y => by
      have hlt : (y &&& 1#32).toNat < 2 := by wnf_omega
      by_cases h0 : (y &&& 1#32) = 0#32
      · simp [h0]
      · have h1 : (y &&& 1#32) = 1#32 := by
          apply BitVec.eq_of_toNat_eq
          have hne : (y &&& 1#32).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
          simp only [BitVec.toNat_ofNat]
          omega
        simp [h1]
    exact haux (arg >>> 2)
  have s2 := c2_step_imm (d := ⟨r1, mkCore2Mem stA, csrs⟩) (rd := .x10) (v := arg >>> 2)
    (by decide) (c2_fd 0x648 4 ⟨.SRLI .x10 .x12 2⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x12, 2, rfl, by decide, by
      dsimp only [r1]; rw [RegFile.get_set_of_ne _ (by decide), hx12]; rfl⟩))))))
  let r2 := r1.set .x10 (arg >>> 2)
  have s3 := c2_step_imm (d := ⟨r2, mkCore2Mem stA, csrs⟩) (rd := .x10)
    (v := if buf then 1#32 else 0#32) (by decide)
    (c2_fd 0x64c 4 ⟨.ANDI .x10 .x10 (.int64 1)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x10, 1, rfl, by
      dsimp only [r2]; rw [RegFile.get_set_same _ (by decide)]; exact hBufBv.symm⟩)))))
  let r3 := r2.set .x10 (if buf then 1#32 else 0#32)
  have s4 := c2_step_jal (d := ⟨r3, mkCore2Mem stA, csrs⟩) (tgt := 0x0e4) (by decide) (by decide)
    (by decide) (c2_fd 0x650 4 ⟨.JAL .x26 (.int64 (-1388))⟩ (by decide +kernel)) (by decide)
  let r4 := r3.set .x26 0x654#32
  have hBuf := c2_get_buf_ptr_spec (regs := r4) (st := stA) (csrs := csrs) (buf := buf)
    (ra := 0x654#32)
    (by dsimp only [r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hx2])
    (by dsimp only [r4]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)])
    (RegFile.get_set_same _ (by decide) _) (by decide)
  let r5 := r4.set .x10 (polyBufAddr buf)
  have s5 := c2_step_sw_stack (regs := r5) (st := stA) (csrs := csrs) (idx := ⟨6, by decide⟩)
    (by decide) (c2_fd 0x654 4 ⟨.SW .x10 { base := .x2, offset := .int64 24 }⟩ (by decide +kernel))
    (by dsimp only [r5, r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx2]; decide)
  rw [RegFile.get_set_same _ (by decide)] at s5
  have hst1_4 : st1 ⟨4, by decide⟩ = 0x0758#32 := by
    dsimp only [st1, stA]; rw [c2StackSet_ne _ (by decide), c2StackSet_ne _ (by decide), hst4]
  have hst1_3 : st1 ⟨3, by decide⟩ = initFlag := by
    dsimp only [st1, stA]; rw [c2StackSet_ne _ (by decide), c2StackSet_same]
  have s6 := c2_step_jal (d := ⟨r5, mkCore2Mem st1, csrs⟩) (tgt := 0x0f0) (by decide) (by decide)
    (by decide) (c2_fd 0x658 4 ⟨.JAL .x26 (.int64 (-1384))⟩ (by decide +kernel)) (by decide)
  let r6 := r5.set .x26 0x65c#32
  obtain ⟨r7, hCtbl, hr7_5, _, hr7Pres⟩ := c2_get_ctbl_spec (regs := r6) (st := st1)
    (csrs := csrs) (arg := arg) (ra := 0x65c#32)
    (by dsimp only [r6, r5, r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hx2])
    (by dsimp only [r6, r5, r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hx12])
    (RegFile.get_set_same _ (by decide) _) (by decide) hst1_4
  -- `0x65c..0x680 → 0x684`
  have hr7_2 : r7.get .x2 = 0x09e0#32 := by
    rw [hr7Pres .x2 (by decide) (by decide) (by decide)]; dsimp only [r6, r5, r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx2]
  have hr7_3 : r7.get .x3 = 3329#32 := by
    rw [hr7Pres .x3 (by decide) (by decide) (by decide)]; dsimp only [r6, r5, r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx3]
  have hr7_10 : r7.get .x10 = polyBufAddr buf := by
    rw [hr7Pres .x10 (by decide) (by decide) (by decide)]; dsimp only [r6, r5]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  have hr7_12 : r7.get .x12 = arg := by
    rw [hr7Pres .x12 (by decide) (by decide) (by decide)]; dsimp only [r6, r5, r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx12]
  have e0 := c2_step_imm (d := ⟨r7, mkCore2Mem st1, csrs⟩) (rd := .x15) (v := 1#32) (by decide)
    (c2_fd 0x65c 4 ⟨.ADDI .x15 .x0 (.int64 1)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 1, rfl, by rw [RegFile.get_x0]; decide⟩)
  let re1 := r7.set .x15 1#32
  have hdMod : (BitVec.ofNat 32 d).toNat % 32 = d :=
    (show ∀ k : Fin 4, (BitVec.ofNat 32 (core2KindD k)).toNat % 32 = core2KindD k by decide) kind
  have e1 := c2_step_alu3 (d := ⟨re1, mkCore2Mem st1, csrs⟩) (rd := .x6) (v := 1#32 <<< d)
    (by decide) (c2_fd 0x660 4 ⟨.SLL .x6 .x15 .x5⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x5, rfl, by
      dsimp only [re1]; rw [RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hr7_5, hdMod]⟩)))))))
  let re2 := re1.set .x6 (1#32 <<< d)
  have e2 := c2_step_imm (d := ⟨re2, mkCore2Mem st1, csrs⟩) (rd := .x6) (v := (1#32 <<< d) - 1#32)
    (by decide) (c2_fd 0x664 4 ⟨.ADDI .x6 .x6 (.int64 (-1))⟩ (by decide +kernel))
    (Or.inl ⟨.x6, -1, rfl, by
      dsimp only [re2, d]
      rw [RegFile.get_set_same _ (by decide)]
      have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
      rw [hm1]
      wnf_omega⟩)
  let re3 := re2.set .x6 ((1#32 <<< d) - 1#32)
  have hdSub1 : BitVec.ofNat 32 d + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (d - 1) :=
    by
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have hd1 : 1 ≤ d := (show ∀ k : Fin 4, 1 ≤ core2KindD k by decide) kind
    have hd12 : d ≤ 12 := (show ∀ k : Fin 4, core2KindD k ≤ 12 by decide) kind
    rw [hm1]
    wnf_omega
  have e3 := c2_step_imm (d := ⟨re3, mkCore2Mem st1,
    csrs⟩) (rd := .x13) (v := BitVec.ofNat 32 (d - 1))
    (by decide) (c2_fd 0x668 4 ⟨.ADDI .x13 .x5 (.int64 (-1))⟩ (by decide +kernel))
    (Or.inl ⟨.x5, -1, rfl, by
      dsimp only [re3, re2, re1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr7_5, hdSub1]⟩)
  let re4 := re3.set .x13 (BitVec.ofNat 32 (d - 1))
  have hdSubMod : (BitVec.ofNat 32 (d - 1)).toNat % 32 = d - 1 :=
    (show ∀ k : Fin 4, (BitVec.ofNat 32 (core2KindD k - 1)).toNat % 32 =
      core2KindD k - 1 by decide) kind
  have e4 := c2_step_alu3 (d := ⟨re4, mkCore2Mem st1, csrs⟩) (rd := .x7) (v := 1#32 <<< (d - 1))
    (by decide) (c2_fd 0x66c 4 ⟨.SLL .x7 .x15 .x13⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x13, rfl, by
      dsimp only [re4, re3, re2, re1]; rw [RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hdSubMod]⟩)))))))
  let re5 := re4.set .x7 (1#32 <<< (d - 1))
  have e5 := c2_step_imm (d := ⟨re5, mkCore2Mem st1, csrs⟩) (rd := .x27) (v := arg &&& 8#32)
    (by decide) (c2_fd 0x670 4 ⟨.ANDI .x27 .x12 (.int64 8)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x12, 8, rfl, by
      dsimp only [re5, re4, re3, re2, re1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr7_12]; rfl⟩)))))
  let re6 := re5.set .x27 (arg &&& 8#32)
  have e6 := c2_step_imm (d := ⟨re6, mkCore2Mem st1, csrs⟩) (rd := .x15) (v := 12#32) (by decide)
    (c2_fd 0x674 2 ⟨.ADDI .x15 .x0 (.int64 12)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 12, rfl, by rw [RegFile.get_x0]; decide⟩)
  let re7 := re6.set .x15 12#32
  have e7 := c2_step_lw_stack (regs := re7) (st := st1) (csrs := csrs) (idx := ⟨3, by decide⟩)
    (by decide) (c2_fd 0x676 2 ⟨.LW .x4 { base := .x2, offset := .int64 12 }⟩ (by decide +kernel))
    (by dsimp only [re7, re6, re5, re4, re3, re2, re1]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr7_2]; decide)
  rw [hst1_3] at e7; let re8 := re7.set .x4 initFlag
  have e8 := c2_step_imm (d := ⟨re8, mkCore2Mem st1, csrs⟩) (rd := .x8) (v := 0#32) (by decide)
    (c2_fd 0x678 2 ⟨.ADDI .x8 .x0 (.int64 0)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 0, rfl, by rw [RegFile.get_x0]; decide⟩)
  let re9 := re8.set .x8 0#32
  have e9 := c2_step_imm (d := ⟨re9, mkCore2Mem st1, csrs⟩) (rd := .x9) (v := 0#32) (by decide)
    (c2_fd 0x67a 2 ⟨.ADDI .x9 .x0 (.int64 0)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 0, rfl, by rw [RegFile.get_x0]; decide⟩)
  let re10 := re9.set .x9 0#32
  have hre10_5 : re10.get .x5 = BitVec.ofNat 32 d := by
    dsimp only [re10, re9, re8, re7, re6, re5, re4, re3, re2, re1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr7_5]
  have hre10_15 : re10.get .x15 = 12#32 := by
    dsimp only [re10, re9, re8, re7]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  have e10 := c2_step_alu3 (d := ⟨re10, mkCore2Mem st1, csrs⟩) (rd := .x26)
    (v := BitVec.ofNat 32 d - 12#32) (by decide)
    (c2_fd 0x67c 4 ⟨.SUB .x26 .x5 .x15⟩ (by decide +kernel))
    (Or.inr (Or.inl ⟨.x5, .x15, rfl, by rw [hre10_5, hre10_15]⟩))
  let re11 := re10.set .x26 (BitVec.ofNat 32 d - 12#32)
  have e11 := c2_step_imm (d := ⟨re11, mkCore2Mem st1, csrs⟩) (rd := .x11)
    (v := polyBufAddr buf + 512#32) (by decide)
    (c2_fd 0x680 4 ⟨.ADDI .x11 .x10 (.int64 512)⟩ (by decide +kernel))
    (Or.inl ⟨.x10, 512, rfl, by
      dsimp only [re11, re10, re9, re8, re7, re6, re5, re4, re3, re2, re1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hr7_10]; rfl⟩)
  let re12 := re11.set .x11 (polyBufAddr buf + 512#32)
  have hPre1 := (s0.trans s1).trans hClrR
  have hPre2 := ((((s2.trans s3).trans s4).trans hBuf).trans s5).trans (s6.trans hCtbl)
  have hEnd := ((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans
    e7).trans e8).trans e9).trans e10).trans e11
  have h26Z : ((BitVec.ofNat 32 d - 12#32) == 0#32) = decide (kind.val = 3) :=
    (show ∀ k : Fin 4, ((BitVec.ofNat 32 (core2KindD k) - 12#32) == 0#32) = decide (k.val =
      3) by decide) kind
  have hPres : ∀ r, r ≠ .x4 → r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 → r ≠ .x11 → r ≠ .x13 →
      r ≠ .x15 → r ≠ .x26 → r ≠ .x27 → re12.get r = r7.get r := by
    intro r h4 h6 h7 h8 h9 h11 h13 h15 h26 h27
    dsimp only [re12, re11, re10, re9, re8, re7, re6, re5, re4, re3, re2, re1]
    rw [RegFile.get_set_of_ne _ h11.symm, RegFile.get_set_of_ne _ h26.symm,
      RegFile.get_set_of_ne _ h9.symm, RegFile.get_set_of_ne _ h8.symm,
      RegFile.get_set_of_ne _ h4.symm, RegFile.get_set_of_ne _ h15.symm,
      RegFile.get_set_of_ne _ h27.symm, RegFile.get_set_of_ne _ h7.symm,
      RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h6.symm,
      RegFile.get_set_of_ne _ h6.symm, RegFile.get_set_of_ne _ h15.symm]
  refine ⟨re12, _, (hPre1.trans hPre2).trans hEnd,
    c2LeakSafe_append (c2LeakSafe_append
      (c2LeakSafe_append (by cases clrFlag <;> exact c2LeakSafe_check_events _
                               (by decide +kernel)) hClrS)
      (c2LeakSafe_append
        (c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
          (c2GetBufPtrLeak_safe buf 0x654#32)) (c2LeakSafe_check_events _ (by decide +kernel)))
        (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
          (c2GetCtblLeak_safe kind 0x65c#32))))
      (c2LeakSafe_check_events _ (by decide +kernel)),
    by simp only [fetchPcsOfLeak_append, hClrPcs, fetchPcsOfLeak, List.cons_append,
        List.nil_append, List.append_assoc]; rfl,
    by rw [hPres .x2 (by decide) (by decide) (by decide) (by
                                                            decide) (by
                                                                decide) (by decide)
                                                                  (by decide) (by
                                                            decide) (by
                                                            decide) (by decide), hr7_2],
    by rw [hPres .x3 (by decide) (by decide) (by decide) (by
                                                            decide) (by
                                                                decide) (by decide)
                                                                  (by decide) (by
                                                            decide) (by
                                                            decide) (by decide), hr7_3],
    by dsimp only [re12, re11, re10, re9, re8]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
    by rw [hPres .x5 (by decide) (by decide) (by decide) (by
                                                            decide) (by
                                                                decide) (by decide)
                                                                  (by decide) (by
                                                            decide) (by
                                                            decide) (by decide), hr7_5],
    by dsimp only [re12, re11, re10, re9, re8, re7, re6, re5, re4, re3]
       rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
    by dsimp only [re12, re11, re10, re9, re8, re7, re6, re5]
       rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
    by dsimp only [re12, re11, re10, re9]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide)],
    by dsimp only [re12, re11, re10]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
    by rw [hPres .x10 (by decide) (by decide) (by decide) (by
                                                             decide)
                                                               (by
                                                                   decide) (by decide) (by decide)
                                                                     (by decide) (by
                                                            decide) (by
                                                            decide), hr7_10],
    RegFile.get_set_same _ (by decide) _,
    by dsimp only [re12, re11]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide), h26Z],
    by dsimp only [re12, re11, re10, re9, re8, re7, re6, addMode]
       rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_same _ (by decide)]; simp [bne]⟩

/-- Pure `C2Reach` spec for `.Lcmd_dec_decomp` epilogue (`0x6f0 → 0x070`). -/
theorem c2_dec_epilogue_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32}
    {csrs : CsrFile 32} {buf : Bool} {arg endFlag : BitVec 32}
    (hx2 : regs.get .x2 = 0x09e0#32) (hx3 : regs.get .x3 = 3329#32) (hx4 : regs.get .x4 = endFlag)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32) (hst6 : st ⟨6, by decide⟩ = polyBufAddr buf)
    (hst7 : st ⟨7, by decide⟩ = arg)
    (hBndNtt : ((arg &&& 32#32) != 0#32) = true →
      ∀ (i : Nat) (hi : i < 128),
        let w := (c2StackSet st ⟨3, by decide⟩ endFlag) ⟨polyBufWordOff buf + i,
          by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
        swarLo16 w.toNat ≤ 3332 ∧ swarHi16 w.toNat ≤ 3332) :
    let doNtt := (arg &&& 32#32) != 0#32
    let stA := c2StackSet st ⟨3, by decide⟩ endFlag
    let st' := if doNtt then swarDoNttStack buf 0x704#32 stA else stA
    ∃ regs' lk,
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x6f0⟩
        ⟨⟨regs', mkCore2Mem st', csrs⟩, Int64.ofNat 0x070⟩ lk ∧
      C2LeakSafe lk ∧
      fetchPcsOfLeak lk =
        [0x6f0#32, 0x6f2#32, 0x6f4#32, 0x6f8#32] ++
        (if doNtt then [0x6fc#32, 0x700#32] ++ fetchPcsOfLeak (c2DoNttLeak buf 0x704#32) ++
          [0x704#32]
         else []) ∧
      regs'.get .x2 = 0x09e0#32 ∧ regs'.get .x3 = 3329#32 := by
  intro doNtt stA st'
  have s0 := c2_step_sw_stack (regs := regs) (st := st) (csrs := csrs) (idx := ⟨3, by decide⟩)
    (by decide) (c2_fd 0x6f0 2 ⟨.SW .x4 { base := .x2, offset := .int64 12 }⟩ (by decide +kernel))
    (by rw [hx2]; decide)
  rw [hx4] at s0
  have hstA4 : stA ⟨4, by decide⟩ = 0x0758#32 := by
    dsimp only [stA]; rw [c2StackSet_ne _ (by decide), hst4]
  have hstA6 : stA ⟨6, by decide⟩ = polyBufAddr buf := by
    dsimp only [stA]; rw [c2StackSet_ne _ (by decide), hst6]
  have hstA7 : stA ⟨7, by decide⟩ = arg := by
    dsimp only [stA]; rw [c2StackSet_ne _ (by decide), hst7]
  have s1 := c2_step_lw_stack (regs := regs) (st := stA) (csrs := csrs) (idx := ⟨7, by decide⟩)
    (by decide) (c2_fd 0x6f2 2 ⟨.LW .x12 { base := .x2, offset := .int64 28 }⟩ (by decide +kernel))
    (by rw [hx2]; decide)
  rw [hstA7] at s1; let r1 := regs.set .x12 arg
  have s2 := c2_step_imm (d := ⟨r1, mkCore2Mem stA, csrs⟩) (rd := .x13) (v := arg &&& 32#32)
    (by decide) (c2_fd 0x6f4 4 ⟨.ANDI .x13 .x12 (.int64 32)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x12, 32, rfl, by
      dsimp only [r1]; rw [RegFile.get_set_same _ (by decide)]; rfl⟩)))))
  let r2 := r1.set .x13 (arg &&& 32#32)
  have hbeqN : (r2.get .x13 == r2.get .x0) = !doNtt := by
    dsimp only [r2, doNtt]; rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; simp [bne]
  have s3 := c2_step_branch (d := ⟨r2, mkCore2Mem stA, csrs⟩) (tgt := 0x070) (taken := !doNtt)
    (by decide) (by decide) (by decide)
    (c2_fd 0x6f8 4 ⟨.BEQ .x13 .x0 (.int64 (-1672))⟩ (by decide +kernel))
    (Or.inl ⟨.x13, .x0, rfl, hbeqN⟩) (by decide)
  by_cases hN : doNtt = true
  · simp only [hN, Bool.not_true, Bool.false_eq_true, ↓reduceIte, st'] at s3 ⊢
    have hr2_2 : r2.get .x2 = 0x09e0#32 := by
      dsimp only [r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx2]
    have hr2_3 : r2.get .x3 = 3329#32 := by
      dsimp only [r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx3]
    have n0 := c2_step_lw_stack (regs := r2) (st := stA) (csrs := csrs) (idx := ⟨6, by decide⟩)
      (by decide) (c2_fd 0x6fc 4 ⟨.LW .x10
        { base := .x2, offset := .int64 24 }⟩ (by decide +kernel))
      (by rw [hr2_2]; decide)
    rw [hstA6] at n0; let rn1 := r2.set .x10 (polyBufAddr buf)
    have n1 := c2_step_jal (d := ⟨rn1, mkCore2Mem stA, csrs⟩) (tgt := 0x194) (by decide)
      (by decide) (by decide) (c2_fd 0x700 4 ⟨.JAL .x1 (.int64 (-1388))⟩ (by decide +kernel))
      (by decide)
    let rn2 := rn1.set .x1 0x704#32
    obtain ⟨rn3, hNttR, _, hn3_2, hn3_3, _, _, _, _, _⟩ := c2_do_ntt_spec (regs := rn2)
      (st := stA) (csrs := csrs) (buf := buf) (ra := 0x704#32) (by decide)
      (RegFile.get_set_same _ (by decide) _)
      (by dsimp only [rn2, rn1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hr2_2])
      (by dsimp only [rn2, rn1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hr2_3])
      (by dsimp only [rn2]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]) hstA4 (hBndNtt hN)
    have n2 := c2_step_jal (d := ⟨rn3, mkCore2Mem (swarDoNttStack buf 0x704#32 stA), csrs⟩)
      (tgt := 0x070) (by decide) (by decide) (by decide)
      (c2_fd 0x704 4 ⟨.JAL .x0 (.int64 (-1684))⟩ (by decide +kernel)) (by decide)
    rw [RegFile.set_x0] at n2
    refine ⟨rn3, _, (((((s0.trans s1).trans s2).trans s3).trans
      (n0.trans n1)).trans hNttR).trans n2,
      c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_check_events _
        (by decide +kernel))
        (c2LeakSafe_check_events _ (by decide +kernel))) (c2DoNttLeak_safe buf 0x704#32))
        (c2LeakSafe_check_events _ (by decide +kernel)),
      by simp only [fetchPcsOfLeak_append, fetchPcsOfLeak, List.cons_append, List.nil_append],
      hn3_2, hn3_3⟩
  · have hNF : doNtt = false := by cases h : doNtt <;> simp_all
    simp only [hNF, Bool.not_false, Bool.false_eq_true, ↓reduceIte, st', List.append_nil] at s3 ⊢
    refine ⟨r2, _, ((s0.trans s1).trans s2).trans s3,
      c2LeakSafe_check_events _ (by decide +kernel),
      by simp only [fetchPcsOfLeak, List.cons_append, List.nil_append],
      by dsimp only [r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx2],
      by dsimp only [r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx3]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
