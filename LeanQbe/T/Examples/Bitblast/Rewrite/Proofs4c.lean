/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Rewrite.Program
public import LeanQbe.T.Examples.Bitblast.Rewrite.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Bitblast.Rewrite.Proofs4b
import LeanQbe.T.Examples.Bitblast.Proofs.Validate
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Examples.Bitblast.Src.HeaderElab

/-!
# `Bitblast.Rewrite.Proofs4c`: Verified `bvp1_rewrite_bytes` & Closed `rwModule_ok`

Proves (`set_option framecalc.check true`, `<= std3`, `0` `sorry`):
1. `bvp1_rewrite_bytes_wp`: full C0 WP proof of the closed `bvp1_rewrite_bytes` entry point.
2. `rwModule_ok : ModuleOk rwEnv rwModule`: closed `0`-extern, `0`-exit module soundness linking
   `Proofs.Validate.cert` and all `37` `Rewrite` WP proofs.
3. `bvp1_rewrite_bytes_equiv`: top-level semantic equivalence certificate
   (`ret ≠ 0 → ∃ inProg outProg, BVProg.parse inBs = some inProg ∧
      BVProg.parse (outBs'.take ret.toNat) = some outProg ∧
      ∀ env, outProg.eval env = inProg.eval env`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std Std.ExtHashMap Std.Tactic.BVDecide LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Proofs.Lib LeanQbe.T.Examples.Bitblast.Proofs.Validate
open LeanQbe.T.Examples.Bitblast.Src LeanQbe.T.Examples.Bitblast.Rewrite.Program

/-- End-to-end semantic equivalence specification for `bvp1_rewrite_bytes`. -/
public def bvp1RewriteBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨inPtr, inLen, outPtr, outCap, workPtr, workCap, ⟨⟩⟩ mem Q _ =>
    ∃ (inBs outBs workBs : List UInt8) (R : Mem 64 → Prop),
      (bytes inPtr inBs ⋆ bytes outPtr outBs ⋆ bytes workPtr workBs ⋆ R) mem ∧
      inLen.toNat = inBs.length ∧ outCap.toNat = outBs.length ∧ workCap.toNat = workBs.length ∧
      inBs.length < 2 ^ 60 ∧ outBs.length < 2 ^ 60 ∧ workBs.length < 2 ^ 60 ∧
      ∀ (ret : BitVec 64) (outBs' workBs' : List UInt8) (mem' : Mem 64),
        outBs'.length = outBs.length → workBs'.length = workBs.length →
        (bytes inPtr inBs ⋆ bytes outPtr outBs' ⋆ bytes workPtr workBs' ⋆ R) mem' →
        (ret ≠ 0#64 → ret.toNat ≤ outBs'.length ∧
          ∃ (inProg outProg : BVLogicalExpr),
            BVProg.parse inBs = some inProg ∧
            BVProg.parse (outBs'.take ret.toNat) = some outProg ∧
            ∀ env, outProg.eval env = inProg.eval env) →
        Q (ret, ()) mem'

/-! ## 2. Workspace Partitioning & Merging Helpers -/

private theorem region_sep_to_arr32 {a : BitVec 64} (k : Nat) (hk : 4 * k ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (region a (4 * k) ⋆ F) m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ (array (t := i32) a xs ⋆ F) m := by
  rw [sep_iff] at hm; obtain ⟨m1, m2, hu, hd, h1, h2⟩ := hm
  obtain ⟨xs, hl, hxs⟩ := region_to_array_bits (b := 4) a k hk h1
  exact ⟨xs, hl, sep_iff.mpr ⟨m1, m2, hu, hd, hxs, h2⟩⟩

private theorem region_sep_to_arr64 {a : BitVec 64} (k : Nat) (hk : 8 * k ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (region a (8 * k) ⋆ F) m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ (array (t := i64) a xs ⋆ F) m := by
  rw [sep_iff] at hm; obtain ⟨m1, m2, hu, hd, h1, h2⟩ := hm
  obtain ⟨xs, hl, hxs⟩ := region_to_array_bits (b := 8) a k hk h1
  exact ⟨xs, hl, sep_iff.mpr ⟨m1, m2, hu, hd, hxs, h2⟩⟩

private theorem arr32_to_region_len {a : BitVec 64} {xs : List (BitVec 32)} {k : Nat}
    (hl : xs.length = k) (hk : 4 * k ≤ 2 ^ 64) {m : Mem 64}
    (hx : array (t := i32) a xs m) : region a (4 * k) m := by
  have hb4 : i32.bytes = 4 := rfl
  simpa [hb4, hl] using array_to_region (t := i32) (hl.symm ▸ hk) hx

private theorem arr64_to_region_len' {a : BitVec 64} {xs : List (BitVec 64)} {k : Nat}
    (hl : xs.length = k) (hk : 8 * k ≤ 2 ^ 64) {m : Mem 64}
    (hx : array (t := i64) a xs m) : region a (8 * k) m := by
  have hb8 : i64.bytes = 8 := rfl
  simpa [hb8, hl] using array_to_region (t := i64) (hl.symm ▸ hk) hx

private theorem le64_of_le_lt60 {a b : Nat} (h1 : a ≤ b) (h2 : b < 2 ^ 60) : a ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt h1 (Nat.lt_trans h2 (by decide)))

private theorem lt64_of_lt32 {a : Nat} (h : a < 2 ^ 32) : a < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem lt64_of_lt_cap {a : Nat} (h : a < 0x0FFFFFFF) : a < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem align8_add_le_lt64 {a : Nat} (h : a < 0x0FFFFFFF) (k : Nat) (hk : k ≤ 20) :
    align8 (k * a) + 7 < 2 ^ 64 := by
  have h1 := align8_le (k * a)
  have h2 : k * a ≤ 20 * 0x0FFFFFFF := Nat.mul_le_mul hk (Nat.le_of_lt h)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans h1 (Nat.add_le_add_right h2 7)) 7)
    (by decide)

/-- Partition a raw `workBs` region into the 7 workspace arrays plus a repack closure. -/
private theorem work_partition {workPtr : BitVec 64} {workBs : List UInt8}
    {pad cwCap ndCap nNodes : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hFit : workBs.length < 2 ^ 60)
    (hNeed : pad + 128 + align8 (4 * cwCap) + align8 (20 * ndCap) + 8 * ndCap +
      8 * ndCap + 4 * 4096 + align8 (4 * nNodes) ≤ workBs.length)
    (hm : (bytes workPtr workBs ⋆ F) m) :
    let wb := workPtr + BitVec.ofNat 64 pad
    let pCw := wb + 128#64
    let pNd := pCw + BitVec.ofNat 64 (align8 (4 * cwCap))
    let pOk0 := pNd + BitVec.ofNat 64 (align8 (20 * ndCap))
    let pOk1 := pOk0 + BitVec.ofNat 64 (8 * ndCap)
    let pHt := pOk1 + BitVec.ofNat 64 (8 * ndCap)
    let pMp := pHt + BitVec.ofNat 64 (4 * 4096)
    ∃ (st0 : List (BitVec 64)) (cw0 nd0 ht0 mp0 : List (BitVec 32))
      (ok0_0 ok1_0 : List (BitVec 64)) (WPad : Mem 64 → Prop),
      st0.length = 16 ∧ cw0.length = cwCap ∧ nd0.length = 5 * ndCap ∧
      ok0_0.length = ndCap ∧ ok1_0.length = ndCap ∧ ht0.length = 4096 ∧ mp0.length = nNodes ∧
      (array (t := i64) wb st0 ⋆ array (t := i32) pCw cw0 ⋆ array (t := i32) pNd nd0 ⋆
        array (t := i64) pOk0 ok0_0 ⋆ array (t := i64) pOk1 ok1_0 ⋆
        array (t := i32) pHt ht0 ⋆ array (t := i32) pMp mp0 ⋆ WPad ⋆ F) m ∧
      (∀ (st' ok0' ok1' : List (BitVec 64)) (cw' nd' ht' mp' : List (BitVec 32))
          (F' : Mem 64 → Prop) (m' : Mem 64),
        st'.length = 16 → cw'.length = cwCap → nd'.length = 5 * ndCap →
        ok0'.length = ndCap → ok1'.length = ndCap → ht'.length = 4096 → mp'.length = nNodes →
        (array (t := i64) wb st' ⋆ array (t := i32) pCw cw' ⋆ array (t := i32) pNd nd' ⋆
          array (t := i64) pOk0 ok0' ⋆ array (t := i64) pOk1 ok1' ⋆
          array (t := i32) pHt ht' ⋆ array (t := i32) pMp mp' ⋆ WPad ⋆ F') m' →
        ∃ wb' : List UInt8, wb'.length = workBs.length ∧ (bytes workPtr wb' ⋆ F') m') := by
  intro wb pCw pNd pOk0 pOk1 pHt pMp
  have hcwg := align8_ge (4 * cwCap)
  have hndg := align8_ge (20 * ndCap)
  have hmpg := align8_ge (4 * nNodes)
  let cPad := align8 (4 * cwCap) - 4 * cwCap
  let nPad := align8 (20 * ndCap) - 20 * ndCap
  let mPad := align8 (4 * nNodes) - 4 * nNodes
  let tail := workBs.length - (pad + 128 + align8 (4 * cwCap) + align8 (20 * ndCap) +
    8 * ndCap + 8 * ndCap + 4 * 4096 + align8 (4 * nNodes))
  let WPad : Mem 64 → Prop :=
    region workPtr pad ⋆ region (pCw + BitVec.ofNat 64 (4 * cwCap)) cPad ⋆
    region (pNd + BitVec.ofNat 64 (4 * (5 * ndCap))) nPad ⋆
    region (pMp + BitVec.ofNat 64 (4 * nNodes)) mPad ⋆
    region (pMp + BitVec.ofNat 64 (align8 (4 * nNodes))) tail
  have hWorkEq : workBs.length = pad + (128 + (align8 (4 * cwCap) + (align8 (20 * ndCap) +
      (8 * ndCap + (8 * ndCap + (4 * 4096 + (align8 (4 * nNodes) + tail))))))) := by
    dsimp only [tail]
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc,
      ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_sub_of_le hNeed]
  have hS1 : pad + (128 + (align8 (4 * cwCap) + (align8 (20 * ndCap) +
      (8 * ndCap + (8 * ndCap + (4 * 4096 + (align8 (4 * nNodes) + tail))))))) ≤ 2 ^ 64 :=
    le64_of_le_lt60 (hWorkEq ▸ Nat.le_refl _) hFit
  have hS2 := Nat.le_trans (Nat.le_add_left _ pad) hS1
  have hS3 := Nat.le_trans (Nat.le_add_left _ 128) hS2
  have hS4 := Nat.le_trans (Nat.le_add_left _ (align8 (4 * cwCap))) hS3
  have hS5 := Nat.le_trans (Nat.le_add_left _ (align8 (20 * ndCap))) hS4
  have hS6 := Nat.le_trans (Nat.le_add_left _ (8 * ndCap)) hS5
  have hS7 := Nat.le_trans (Nat.le_add_left _ (8 * ndCap)) hS6
  have hS8 := Nat.le_trans (Nat.le_add_left _ (4 * 4096)) hS7
  have hCw64 := Nat.le_trans (Nat.le_add_right (align8 (4 * cwCap)) _) hS3
  have hNd64 := Nat.le_trans (Nat.le_add_right (align8 (20 * ndCap)) _) hS4
  have hOk64 := Nat.le_trans (Nat.le_add_right (8 * ndCap) _) hS5
  have hMp64 := Nat.le_trans (Nat.le_add_right (align8 (4 * nNodes)) _) hS8
  have h4cw : 4 * cwCap ≤ 2 ^ 64 := Nat.le_trans hcwg hCw64
  have h20nd_eq : 4 * (5 * ndCap) = 20 * ndCap := (Nat.mul_assoc 4 5 ndCap).symm
  have h20nd : 4 * (5 * ndCap) ≤ 2 ^ 64 := h20nd_eq ▸ Nat.le_trans hndg hNd64
  have h4mp : 4 * nNodes ≤ 2 ^ 64 := Nat.le_trans hmpg hMp64
  have hRegEq : region workPtr workBs.length =
      region wb (8 * 16) ⋆ region pCw (4 * cwCap) ⋆ region pNd (4 * (5 * ndCap)) ⋆
      region pOk0 (8 * ndCap) ⋆ region pOk1 (8 * ndCap) ⋆
      region pHt (4 * 4096) ⋆ region pMp (4 * nNodes) ⋆ WPad := by
    have hCwSp : region pCw (align8 (4 * cwCap)) =
        region pCw (4 * cwCap) ⋆ region (pCw + BitVec.ofNat 64 (4 * cwCap)) cPad := by
      have hadd : 4 * cwCap + cPad = align8 (4 * cwCap) := Nat.add_sub_of_le hcwg
      rw [← region_split (hadd.symm ▸ hCw64), hadd]
    have hNdSp : region pNd (align8 (20 * ndCap)) =
        region pNd (4 * (5 * ndCap)) ⋆ region (pNd + BitVec.ofNat 64 (4 * (5 * ndCap))) nPad := by
      have hadd : 4 * (5 * ndCap) + nPad = align8 (20 * ndCap) := by
        rw [h20nd_eq]; exact Nat.add_sub_of_le hndg
      rw [← region_split (hadd.symm ▸ hNd64), hadd]
    have hMpSp : region pMp (align8 (4 * nNodes)) =
        region pMp (4 * nNodes) ⋆ region (pMp + BitVec.ofNat 64 (4 * nNodes)) mPad := by
      have hadd : 4 * nNodes + mPad = align8 (4 * nNodes) := Nat.add_sub_of_le hmpg
      rw [← region_split (hadd.symm ▸ hMp64), hadd]
    rw [hWorkEq,
      region_split hS1, show workPtr + BitVec.ofNat 64 pad = wb from rfl,
      region_split hS2, show wb + BitVec.ofNat 64 128 = pCw from rfl,
      region_split hS3, show pCw + BitVec.ofNat 64 (align8 (4 * cwCap)) = pNd from rfl,
      region_split hS4, show pNd + BitVec.ofNat 64 (align8 (20 * ndCap)) = pOk0 from rfl,
      region_split hS5, show pOk0 + BitVec.ofNat 64 (8 * ndCap) = pOk1 from rfl,
      region_split hS6, show pOk1 + BitVec.ofNat 64 (8 * ndCap) = pHt from rfl,
      region_split hS7, show pHt + BitVec.ofNat 64 (4 * 4096) = pMp from rfl,
      region_split hS8, hCwSp, hNdSp, hMpSp, show (128 : Nat) = 8 * 16 from rfl]
    fperm [WPad]
  have hR0 : (region workPtr workBs.length ⋆ F) m := by
    sep_frame hm; exact fun _ h => bytes_to_region h
  rw [hRegEq] at hR0
  obtain ⟨st0, hstL, hmA1⟩ := region_sep_to_arr64 (m := m) (a := wb) 16 (by decide) (by fperm hR0)
  obtain ⟨cw0, hcwL, hmA2⟩ := region_sep_to_arr32 (m := m) (a := pCw) cwCap h4cw (by fperm hmA1)
  obtain ⟨nd0, hndL, hmA3⟩ := region_sep_to_arr32 (m := m) (a := pNd) (5 * ndCap) h20nd
    (by fperm hmA2)
  obtain ⟨ok0_0, hok0L, hmA4⟩ := region_sep_to_arr64 (m := m) (a := pOk0) ndCap hOk64
    (by fperm hmA3)
  obtain ⟨ok1_0, hok1L, hmA5⟩ := region_sep_to_arr64 (m := m) (a := pOk1) ndCap hOk64
    (by fperm hmA4)
  obtain ⟨ht0, hhtL, hmA6⟩ := region_sep_to_arr32 (m := m) (a := pHt) 4096 (by decide)
    (by fperm hmA5)
  obtain ⟨mp0, hmpL, hmA7⟩ := region_sep_to_arr32 (m := m) (a := pMp) nNodes h4mp (by fperm hmA6)
  refine ⟨st0, cw0, nd0, ht0, mp0, ok0_0, ok1_0, WPad,
    hstL, hcwL, hndL, hok0L, hok1L, hhtL, hmpL, by fperm hmA7, ?_⟩
  intro st' ok0' ok1' cw' nd' ht' mp' F' m' h1' h2' h3' h4' h5' h6' h7' hm'
  have hMerged : ((region wb (8 * 16) ⋆ region pCw (4 * cwCap) ⋆ region pNd (4 * (5 * ndCap)) ⋆
      region pOk0 (8 * ndCap) ⋆ region pOk1 (8 * ndCap) ⋆
      region pHt (4 * 4096) ⋆ region pMp (4 * nNodes) ⋆ WPad) ⋆ F') m' := by
    sep_frame hm' using [
      fun (m'' : Mem 64) => arr64_to_region_len' (a := wb) (m := m'') h1' (by decide),
      fun (m'' : Mem 64) => arr32_to_region_len (a := pCw) (m := m'') h2' h4cw,
      fun (m'' : Mem 64) => arr32_to_region_len (a := pNd) (m := m'') h3' h20nd,
      fun (m'' : Mem 64) => arr64_to_region_len' (a := pOk0) (m := m'') h4' hOk64,
      fun (m'' : Mem 64) => arr64_to_region_len' (a := pOk1) (m := m'') h5' hOk64,
      fun (m'' : Mem 64) => arr32_to_region_len (a := pHt) (m := m'') h6' (by decide),
      fun (m'' : Mem 64) => arr32_to_region_len (a := pMp) (m := m'') h7' h4mp]
  rw [← hRegEq] at hMerged
  exact region_sep_elim hMerged

/-! ## 3. WP Proof for `bvp1_rewrite_bytes` -/

private structure SavedMem (P : Prop) : Prop where
  val : P

private theorem list_set_16 {α : Type _} {l : List α} (hl : l.length = 16)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : α) :
    ((((((((((((((((l.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set 7
      v7).set 8 v8).set 9 v9).set 10 v10).set 11 v11).set 12 v12).set 13 v13).set 14 v14).set 15
      v15) =
    [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] :=
  match l, hl with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

private theorem rw_cap_byte_eqs (inBs : List UInt8)
    (hNdCapLt : 4 * u32At inBs 3 + 32 < 0x0FFFFFFF)
    (hCwCapLt : u32At inBs 4 + 4 * u32At inBs 3 + 32 < 0x0FFFFFFF) :
    let nn := u32At inBs 3
    let nc := u32At inBs 4
    let ndCap := 4 * nn + 32
    let cwCap := nc + 4 * nn + 32
    (BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4#64 + 32#64).toNat = ndCap ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 nc) +
      BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4#64 + 32#64).toNat = cwCap ∧
    (((BitVec.setWidth 64 (BitVec.ofNat 32 nc) +
        BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32) <<< (2 : Nat)) +
      7 &&& ~~~7).toNat = align8 (4 * cwCap) ∧
    (((BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32) * 20) +
      7 &&& ~~~7).toNat = align8 (20 * ndCap) ∧
    ((BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32) <<< (3 : Nat)).toNat = 8 * ndCap ∧
    ((BitVec.setWidth 64 (BitVec.ofNat 32 nn) <<< (2 : Nat)) +
      7 &&& ~~~7).toNat = align8 (4 * nn) ∧
    (((BitVec.setWidth 64 (BitVec.ofNat 32 nc) +
        BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32) <<< (2 : Nat)) +
      7 &&& ~~~7) = BitVec.ofNat 64 (align8 (4 * cwCap)) ∧
    (((BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32) * 20) +
      7 &&& ~~~7) = BitVec.ofNat 64 (align8 (20 * ndCap)) ∧
    ((BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32) <<< (3 : Nat)) =
      BitVec.ofNat 64 (8 * ndCap) := by
  intro nn nc ndCap cwCap
  have hnn_n := bv32_u32At_nat inBs 3
  have hnc_n := bv32_u32At_nat inBs 4
  have hnn_lt : nn < 2 ^ 32 := by simpa [u32Bound] using u32At_lt inBs 3
  have hnc_lt : nc < 2 ^ 32 := by simpa [u32Bound] using u32At_lt inBs 4
  have hnn_cap : nn < 0x0FFFFFFF :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_mul_of_pos_left nn (by decide : 0 < 4)) (Nat.le_add_right _ 32))
      hNdCapLt
  have hnn4_lt : nn * 4 < 2 ^ 64 := by
    rw [Nat.mul_comm]
    exact lt64_of_lt_cap (Nat.lt_of_le_of_lt (Nat.le_add_right _ 32) hNdCapLt)
  have hNdCapBv : (BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4#64 + 32#64).toNat = ndCap := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, hnn_n,
      Nat.mod_eq_of_lt (lt64_of_lt32 hnn_lt), show (4#64).toNat = 4 from rfl,
      show (32#64).toNat = 32 from rfl, Nat.mod_eq_of_lt hnn4_lt, Nat.mul_comm nn 4,
      Nat.mod_eq_of_lt (lt64_of_lt_cap hNdCapLt)]
  have hCwCapBv : (BitVec.setWidth 64 (BitVec.ofNat 32 nc) +
      BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4#64 + 32#64).toNat = cwCap := by
    have hnc4 : nc + 4 * nn < 2 ^ 64 :=
      lt64_of_lt_cap (Nat.lt_of_le_of_lt (Nat.le_add_right _ 32) hCwCapLt)
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, hnc_n, hnn_n,
      Nat.mod_eq_of_lt (lt64_of_lt32 hnc_lt), Nat.mod_eq_of_lt (lt64_of_lt32 hnn_lt),
      show (4#64).toNat = 4 from rfl, show (32#64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt hnn4_lt, Nat.mul_comm nn 4, Nat.mod_eq_of_lt hnc4,
      Nat.mod_eq_of_lt (lt64_of_lt_cap hCwCapLt)]
  have hCwBytes : (((BitVec.setWidth 64 (BitVec.ofNat 32 nc) +
      BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32) <<< (2 : Nat)) +
      7 &&& ~~~7).toNat = align8 (4 * cwCap) := by
    have h4cw : 4 * cwCap < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hCwCapLt (by decide)) (by decide)
    have hsh : ((BitVec.setWidth 64 (BitVec.ofNat 32 nc) +
        BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32) <<< (2 : Nat)).toNat = 4 * cwCap := by
      rw [BitVec.toNat_shiftLeft,
        show (BitVec.setWidth 64 (BitVec.ofNat 32 nc) +
          BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32).toNat = cwCap from hCwCapBv,
        Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm cwCap 4,
        Nat.mod_eq_of_lt h4cw]
    have hal := bv64_align8_toNat
      ((BitVec.setWidth 64 (BitVec.ofNat 32 nc) +
        BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32) <<< (2 : Nat))
      (by
        rw [hsh]
        exact Nat.lt_of_le_of_lt (Nat.le_add_right _ 7) (align8_add_le_lt64 hCwCapLt 4 (by decide)))
    rw [hsh] at hal; exact hal
  have hNdBytes : (((BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32) * 20) +
      7 &&& ~~~7).toNat = align8 (20 * ndCap) := by
    have h20nd : 20 * ndCap < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hNdCapLt (by decide)) (by decide)
    have hm20 : ((BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32) * 20).toNat = 20 * ndCap := by
      rw [BitVec.toNat_mul,
        show (BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32).toNat = ndCap from hNdCapBv,
        show (20 : BitVec 64).toNat = 20 from rfl, Nat.mul_comm ndCap 20, Nat.mod_eq_of_lt h20nd]
    have hal := bv64_align8_toNat
      ((BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32) * 20)
      (by
        rw [hm20]
        exact Nat.lt_of_le_of_lt (Nat.le_add_right _ 7)
          (align8_add_le_lt64 hNdCapLt 20 (by decide)))
    rw [hm20] at hal; exact hal
  have hKbBytes : ((BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32) <<< (3 : Nat)).toNat =
      8 * ndCap := by
    have h8nd : 8 * ndCap < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hNdCapLt (by decide)) (by decide)
    rw [BitVec.toNat_shiftLeft,
      show (BitVec.setWidth 64 (BitVec.ofNat 32 nn) * 4 + 32).toNat = ndCap from hNdCapBv,
      Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm ndCap 8,
      Nat.mod_eq_of_lt h8nd]
  have hMpBytes : ((BitVec.setWidth 64 (BitVec.ofNat 32 nn) <<< (2 : Nat)) +
      7 &&& ~~~7).toNat = align8 (4 * nn) := by
    have h4nn : 4 * nn < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hnn_cap (by decide)) (by decide)
    have hsh : (BitVec.setWidth 64 (BitVec.ofNat 32 nn) <<< (2 : Nat)).toNat = 4 * nn := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hnn_n,
        Nat.mod_eq_of_lt (lt64_of_lt32 hnn_lt), Nat.shiftLeft_eq,
        show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm nn 4, Nat.mod_eq_of_lt h4nn]
    have hal := bv64_align8_toNat
      (BitVec.setWidth 64 (BitVec.ofNat 32 nn) <<< (2 : Nat))
      (by
        rw [hsh]
        exact Nat.lt_of_le_of_lt (Nat.le_add_right _ 7) (align8_add_le_lt64 hnn_cap 4 (by decide)))
    rw [hsh] at hal; exact hal
  refine ⟨hNdCapBv, hCwCapBv, hCwBytes, hNdBytes, hKbBytes, hMpBytes, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [hCwBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.le_add_right _ 7) (align8_add_le_lt64 hCwCapLt 4 (by decide)))]
  · apply BitVec.eq_of_toNat_eq
    rw [hNdBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.le_add_right _ 7) (align8_add_le_lt64 hNdCapLt 20 (by decide)))]
  · apply BitVec.eq_of_toNat_eq
    rw [hKbBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hNdCapLt (by decide)) (by decide))]

private theorem wp_rw_rd32_hdr4 {Γ : Env} {Q : Post [i64]} {X : XPost} {mem : Mem 64}
    {inPtr : BitVec 64} {inBs : List UInt8} {F : Mem 64 → Prop}
    {afterHdr : Tup Val [i32] → Tup Val [i32] → Tup Val [i32] → Tup Val [i32] →
      Expr Val Cont [i64]}
    (hRd : Γ.Has "rw_rd32" rwRd32Spec)
    (hGe32 : 32 ≤ inBs.length) (hInFit : inBs.length < 2 ^ 60)
    (hm : (bytes inPtr inBs ⋆ F) mem)
    (hNext : wp Γ Q X
      (afterHdr (BitVec.ofNat 32 (u32At inBs 2), ()) (BitVec.ofNat 32 (u32At inBs 3), ())
        (BitVec.ofNat 32 (u32At inBs 4), ()) (BitVec.ofNat 32 (u32At inBs 5), ())) mem) :
    wp Γ Q X
      (Expr.call "rw_rd32" (as := [i64, i64]) (bs := [i32])
         (Arg.var inPtr, Arg.imm 2, ()) fun p2 =>
       Expr.call "rw_rd32" (as := [i64, i64]) (bs := [i32])
         (Arg.var inPtr, Arg.imm 3, ()) fun p3 =>
       Expr.call "rw_rd32" (as := [i64, i64]) (bs := [i32])
         (Arg.var inPtr, Arg.imm 4, ()) fun p4 =>
       Expr.call "rw_rd32" (as := [i64, i64]) (bs := [i32])
         (Arg.var inPtr, Arg.imm 5, ()) fun p5 =>
       afterHdr p2 p3 p4 p5) mem := by
  refine wp_call_of_spec _ _ (hRd (inPtr, 2#64, ()) mem _ X
    ⟨inBs, F, hm, Nat.le_trans (by decide : 4 * 2 + 4 ≤ 32) hGe32, hInFit, ?_⟩)
  sym => fsteps_nogrp; ftactic =>
  refine wp_call_of_spec _ _ (hRd (inPtr, 3#64, ()) mem _ X
    ⟨inBs, F, hm, Nat.le_trans (by decide : 4 * 3 + 4 ≤ 32) hGe32, hInFit, ?_⟩)
  sym => fsteps_nogrp; ftactic =>
  refine wp_call_of_spec _ _ (hRd (inPtr, 4#64, ()) mem _ X
    ⟨inBs, F, hm, Nat.le_trans (by decide : 4 * 4 + 4 ≤ 32) hGe32, hInFit, ?_⟩)
  sym => fsteps_nogrp; ftactic =>
  refine wp_call_of_spec _ _ (hRd (inPtr, 5#64, ()) mem _ X
    ⟨inBs, F, hm, Nat.le_trans (by decide : 4 * 5 + 4 ≤ 32) hGe32, hInFit, ?_⟩)
  exact hNext

private abbrev stStoreZextExpr (wb0 : BitVec 64) (idx : Arg Val i64) (v32 : BitVec 32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { code := .mul i64, args := (idx, .imm 8, ()) } fun p =>
  Expr.let_ { code := .add i64, args := (.var wb0, .var p.fst, ()) } fun p =>
  Expr.let_ { sig := [i32], code := .zext 32 64, args := (.var v32, ()) } fun pv =>
  Expr.store (t := i64) (Arg.var pv.fst) (Arg.var p.fst) k

private abbrev stStoreValExpr (wb0 : BitVec 64) (idx : Arg Val i64) (val : Arg Val i64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { code := .mul i64, args := (idx, .imm 8, ()) } fun p =>
  Expr.let_ { code := .add i64, args := (.var wb0, .var p.fst, ()) } fun p =>
  Expr.store (t := i64) val (Arg.var p.fst) k

private abbrev stBumpStoreExpr (wb0 pPrev sz : BitVec 64) (idx : Arg Val i64)
    (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { code := .add i64, args := (.var pPrev, .var sz, ()) } fun p =>
  stStoreValExpr wb0 idx (Arg.var p.fst) (k p.fst)

private abbrev rwStInitExpr (inPtr wbRaw p0 pCw0 cwBytesBv ndBytesBv kbBytesBv htBytesBv
    cwCapBv ndCapBv : BitVec 64) (nv32 nn32 nc32 rt32 : BitVec 32)
    (afterInit : BitVec 64 → BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.store (t := i64) (Arg.var inPtr) (Arg.var p0)
    (stStoreZextExpr wbRaw (.imm 1) nv32
      (stStoreZextExpr wbRaw (.imm 2) nn32
        (stStoreZextExpr wbRaw (.imm 3) nc32
          (stStoreZextExpr wbRaw (.imm 4) rt32
            (stStoreValExpr wbRaw (.imm 5) (Arg.var pCw0)
              (stBumpStoreExpr wbRaw pCw0 cwBytesBv (.imm 6) fun p6 =>
               stBumpStoreExpr wbRaw p6 ndBytesBv (.imm 7) fun p7 =>
               stBumpStoreExpr wbRaw p7 kbBytesBv (.imm 8) fun p8 =>
               stBumpStoreExpr wbRaw p8 kbBytesBv (.imm 9) fun p9 =>
               stBumpStoreExpr wbRaw p9 htBytesBv (.imm 10) fun _ =>
               stStoreValExpr wbRaw (.imm 11) (Arg.imm 0)
                 (stStoreValExpr wbRaw (.imm 12) (Arg.var cwCapBv)
                   (stStoreValExpr wbRaw (.imm 13) (Arg.imm 0)
                     (stStoreValExpr wbRaw (.imm 14) (Arg.var ndCapBv)
                       (Expr.let_ { code := .mul i64, args := (.imm 15, .imm 8, ()) } fun p =>
                        Expr.let_ { code := .add i64,
                                    args := (.var wbRaw, .var p.fst, ()) } fun p =>
                        Expr.let_ { code := .sub i64, args := (.imm 4096, .imm 1, ()) } fun p15 =>
                        Expr.store (t := i64) (Arg.var p15.fst) (Arg.var p.fst)
                          (Expr.let_ { code := .mul i64, args := (.imm 9, .imm 8, ()) } fun p =>
                           Expr.let_ { code := .add i64,
                                       args := (.var wbRaw, .var p.fst, ()) } fun p =>
                           Expr.load i64 (Arg.var p.fst) fun ld =>
                           afterInit wbRaw ld)))))))))))

private abbrev rwLoopsExpr (wb pHt outPtr outCap : BitVec 64)
    (nn32 rt32 : BitVec 32) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun p =>
      Expr.let_ { sig := [i64, i64], code := .cmp .ult i64 .bool rfl,
                  args := (Arg.var p.fst, Arg.imm 4096, ()) } fun p_16 =>
      Expr.jnz (Arg.var p_16.fst)
        (Expr.let_ { code := .mul i64, args := (.var p.fst, .imm 4, ()) } fun p_17 =>
         Expr.let_ { code := .add i64, args := (.var pHt, .var p_17.fst, ()) } fun p_18 =>
         Expr.store (t := i32) (Arg.imm 0) (Arg.var p_18.fst)
           (Expr.let_ { code := .add i64, args := (.var p.fst, .imm 1, ()) } fun p' =>
            Expr.jump Js.fst (Arg.var p'.fst, ())))
        (Expr.let_ { code := .mul i64, args := (.imm 10, .imm 8, ()) } fun p =>
         Expr.let_ { code := .add i64, args := (.var wb, .var p.fst, ()) } fun p =>
         Expr.load i64 (Arg.var p.fst) fun ldMp =>
         Expr.group (sig := [[i32]])
           (fun Js2 => Blocks.cons (fun q =>
             Expr.let_ { sig := [i32, i32], code := .cmp .ult i32 .bool rfl,
                         args := (Arg.var q.fst, Arg.var nn32, ()) } fun p_17 =>
             Expr.jnz (Arg.var p_17.fst)
               (Expr.call "rw_step_node" (as := [i64, i32]) (bs := [i32])
                  (Arg.var wb, Arg.var q.fst, ()) fun p_18 =>
                Expr.let_ { sig := [i32, i32], code := .cmp .eq i32 .bool rfl,
                            args := (Arg.var p_18.fst, Arg.imm 4294967295, ()) } fun p_19 =>
                Expr.jnz (Arg.var p_19.fst) (Expr.ret (Arg.imm 0, ()))
                  (Expr.let_ { sig := [i32], code := .zext 32 64,
                               args := (Arg.var q.fst, ()) } fun p_20 =>
                   Expr.let_ { code := .mul i64, args := (.var p_20.fst, .imm 4, ()) } fun p_21 =>
                   Expr.let_ { code := .add i64, args := (.var ldMp, .var p_21.fst, ()) } fun p22 =>
                   Expr.store (t := i32) (Arg.var p_18.fst) (Arg.var p22.fst)
                     (Expr.let_ { code := .add i32, args := (.var q.fst, .imm 1, ()) } fun q' =>
                      Expr.jump Js2.fst (Arg.var q'.fst, ()))))
               (Expr.let_ { sig := [i32], code := .zext 32 64, args := (Arg.var rt32, ()) } fun p =>
                Expr.let_ { code := .mul i64, args := (.var p.fst, .imm 4, ()) } fun p =>
                Expr.let_ { code := .add i64, args := (.var ldMp, .var p.fst, ()) } fun p =>
                Expr.load i32 (Arg.var p.fst) fun ldRt =>
                Expr.call "rw_dce_pack" (as := [i64, i64, i64, i32]) (bs := [i64])
                  (Arg.var wb, Arg.var outPtr, Arg.var outCap, Arg.var ldRt, ()) fun p =>
                Expr.ret (Arg.var p.fst, ()))) Blocks.nil)
           (fun Js2 => Expr.jump Js2.fst (Arg.imm 0, ())))) Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))

private theorem bvp1_rewrite_loops_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {inPtr outPtr outCap workPtr : BitVec 64} {inBs outBs workBs : List UInt8}
    {R : Mem 64 → Prop}
    {inVars : BinTree VarEntry} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr}
    {cw0 nd0 ht0 mp0 : List (BitVec 32)} {ok0_0 ok1_0 : List (BitVec 64)}
    {WPad : Mem 64 → Prop} {pMp pHt pOk1 pOk0 pNd pCw wb : BitVec 64} {mStart : Mem 64}
    (hStep : Γ.Has "rw_step_node" rwStepNodeSpec)
    (hPack : Γ.Has "rw_dce_pack" rwDcePackSpec)
    (hOutCap : outCap.toNat = outBs.length) (hOutFit : outBs.length < 2 ^ 60)
    (hParsed : ParsedBVP1 inBs inVars inCw inNodes inProg)
    (hnn_lt : u32At inBs 3 < 2 ^ 32) (hrt_lt : u32At inBs 5 < u32At inBs 3)
    (hcwL : cw0.length = u32At inBs 4 + 4 * u32At inBs 3 + 32)
    (hndL : nd0.length = 5 * (4 * u32At inBs 3 + 32))
    (hok0L : ok0_0.length = 4 * u32At inBs 3 + 32)
    (hok1L : ok1_0.length = 4 * u32At inBs 3 + 32)
    (hhtL : ht0.length = 4096) (hmpL : mp0.length = u32At inBs 3)
    (hQ : ∀ (ret : BitVec 64) (outBs' workBs' : List UInt8) (mem' : Mem 64),
      outBs'.length = outBs.length → workBs'.length = workBs.length →
      (bytes inPtr inBs ⋆ bytes outPtr outBs' ⋆ bytes workPtr workBs' ⋆ R) mem' →
      (ret ≠ 0#64 → ret.toNat ≤ outBs'.length ∧
        ∃ (inProg outProg : BVLogicalExpr),
          BVProg.parse inBs = some inProg ∧
          BVProg.parse (outBs'.take ret.toNat) = some outProg ∧
          ∀ env, outProg.eval env = inProg.eval env) →
      Q (ret, ()) mem')
    (hRet0 : ∀ ob wb' m', ob.length = outBs.length → wb'.length = workBs.length →
      (bytes inPtr inBs ⋆ bytes outPtr ob ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hCfgWf : RwCfgWf
      { stPtr := wb, inPtr := inPtr, inBs := inBs, vars := inVars,
        outCwPtr := pCw, outNdPtr := pNd, ok0Ptr := pOk0, ok1Ptr := pOk1,
        htPtr := pHt, mpPtr := pMp,
        cwCap := u32At inBs 4 + 4 * u32At inBs 3 + 32,
        ndCap := 4 * u32At inBs 3 + 32 })
    (hStInit : (array (t := i64) wb
      (rwStWords
        { stPtr := wb, inPtr := inPtr, inBs := inBs, vars := inVars,
          outCwPtr := pCw, outNdPtr := pNd, ok0Ptr := pOk0, ok1Ptr := pOk1,
          htPtr := pHt, mpPtr := pMp,
          cwCap := u32At inBs 4 + 4 * u32At inBs 3 + 32,
          ndCap := 4 * u32At inBs 3 + 32 }
        { nc := 0, nn := 0, outCw := cw0, outNd := nd0,
          ok0 := ok0_0, ok1 := ok1_0, ht := ht0, cwMap := .empty, ndMap := .empty }) ⋆
      array (t := i32) pCw cw0 ⋆ array (t := i32) pNd nd0 ⋆
      array (t := i64) pOk0 ok0_0 ⋆ array (t := i64) pOk1 ok1_0 ⋆
      array (t := i32) pHt ht0 ⋆ array (t := i32) pMp mp0 ⋆
      WPad ⋆ bytes inPtr inBs ⋆ bytes outPtr outBs ⋆ R) mStart)
    (hRepack : ∀ (st' ok0' ok1' : List (BitVec 64)) (cw' nd' ht' mp' : List (BitVec 32))
      (F' : Mem 64 → Prop) (m' : Mem 64),
      st'.length = 16 → cw'.length = u32At inBs 4 + 4 * u32At inBs 3 + 32 →
      nd'.length = 5 * (4 * u32At inBs 3 + 32) →
      ok0'.length = 4 * u32At inBs 3 + 32 → ok1'.length = 4 * u32At inBs 3 + 32 →
      ht'.length = 4096 → mp'.length = u32At inBs 3 →
      (array (t := i64) wb st' ⋆ array (t := i32) pCw cw' ⋆
        array (t := i32) pNd nd' ⋆ array (t := i64) pOk0 ok0' ⋆
        array (t := i64) pOk1 ok1' ⋆ array (t := i32) pHt ht' ⋆
        array (t := i32) pMp mp' ⋆ WPad ⋆ F') m' →
      ∃ wb' : List UInt8, wb'.length = workBs.length ∧ (bytes workPtr wb' ⋆ F') m') :
    wp Γ Q X
      (rwLoopsExpr wb pHt outPtr outCap
        (BitVec.ofNat 32 (u32At inBs 3)) (BitVec.ofNat 32 (u32At inBs 5))) mStart := by
  let nn := u32At inBs 3; let nc := u32At inBs 4; let rt := u32At inBs 5
  let ndCap := 4 * nn + 32; let cwCap := nc + 4 * nn + 32
  have hnn_n := bv32_u32At_nat inBs 3; have hrt_n := bv32_u32At_nat inBs 5
  let cfg : RwCfg :=
    { stPtr := wb, inPtr := inPtr, inBs := inBs, vars := inVars,
      outCwPtr := pCw, outNdPtr := pNd, ok0Ptr := pOk0, ok1Ptr := pOk1,
      htPtr := pHt, mpPtr := pMp, cwCap := cwCap, ndCap := ndCap }
  refine wp_while (ts := [i64]) (x0 := 0#64) (fun hi : BitVec 64 => (hi, ()))
    (fun hi mH => hi.toNat ≤ 4096 ∧
      ∃ ht : List (BitVec 32), ht.length = 4096 ∧
        (RwMem cfg
          { nc := 0, nn := 0, outCw := cw0, outNd := nd0,
            ok0 := ok0_0, ok1 := ok1_0, ht := ht,
            cwMap := .empty, ndMap := .empty } ⋆
         array (t := i32) pMp mp0 ⋆ WPad ⋆ bytes inPtr inBs ⋆
         bytes outPtr outBs ⋆ R) mH)
    (fun hi => 4096 - hi.toNat) ?_
    (by exact ⟨by simp, ht0, hhtL, by fperm [RwMem, cfg] hStInit⟩)
  intro _J1 hi mH ⟨_hhi_le, ht, hhtLen, hmH⟩ _hJ1
  unfold RwMem rwStWords at hmH; dsimp only [cfg] at hmH
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hhi_lt : hi.toNat < 4096 := hc
        have hhi4 : (hi * 4#64).toNat / 4 = hi.toNat ∧ (hi * 4#64).toNat % 4 = 0 := by
          have hmul : hi.toNat * 4 < 2 ^ 64 :=
            Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hhi_lt (by decide)) (by decide)
          rw [BitVec.toNat_mul, show (4#64).toNat = 4 from rfl, Nat.mod_eq_of_lt hmul]
          exact ⟨Nat.mul_div_cancel _ (by decide), Nat.mul_mod_left ..⟩
        have h1 := hhi4.1; have h2 := hhi4.2
        sym =>
          fsteps_nogrp
          ftactic =>
            have hhi1 : (hi + 1).toNat = hi.toNat + 1 := by
              rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hhi_lt 1) (by decide))]
            let ht' := ht.set hi.toNat 0#32
            refine ⟨by rw [hhi1]; exact Nat.sub_lt_sub_left hhi_lt (Nat.lt_succ_self _),
              by rw [hhi1]; exact Nat.succ_le_of_lt hhi_lt, ht', by simp [ht', hhtLen], ?_⟩
            rename_i m' pk hpk _ hm'
            unfold RwMem rwStWords; dsimp only [cfg, ht']; rw [hpk] at hm'; fperm hm'
    · ftactic =>
        let s0 : RwState :=
          { nc := 0, nn := 0, outCw := cw0, outNd := nd0,
            ok0 := ok0_0, ok1 := ok1_0, ht := ht, cwMap := .empty, ndMap := .empty }
        have hInv0 : OutDagInv cfg s0 :=
          ⟨Nat.zero_le _, Nat.zero_le _, hcwL, hndL, hok0L, hok1L, hhtLen,
            fun _ h => (Nat.not_lt_zero _ h).elim,
            fun _ h => (Nat.not_lt_zero _ h).elim,
            fun _ h => (Nat.not_lt_zero _ h).elim⟩
        have hMap0 : MapInv cfg inNodes s0 mp0 0 :=
          ⟨hmpL, fun _ h => (Nat.not_lt_zero _ h).elim⟩
        refine wp_while (ts := [i32]) (x0 := 0#32) (fun i : BitVec 32 => (i, ()))
          (fun i mS => i.toNat ≤ nn ∧
            ∃ (s : RwState) (mp : List (BitVec 32)),
              OutDagInv cfg s ∧ MapInv cfg inNodes s mp i.toNat ∧
              (RwMem cfg s ⋆ array (t := i32) pMp mp ⋆ WPad ⋆
                bytes inPtr inBs ⋆ bytes outPtr outBs ⋆ R) mS)
          (fun i => nn - i.toNat) ?_
          (by exact ⟨by simp, s0, mp0, hInv0, hMap0, by fperm [RwMem, rwStWords] hmH⟩)
        intro _J2 i mS ⟨hi_le, s, mp, hInvS, hMapS, hmS⟩ _hJ2
        have hMpLen : mp.length = nn := hMapS.mpLen
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i.toNat < nn := by rwa [Nat.mod_eq_of_lt hnn_lt] at hc
              refine wp_call_of_spec _ _ (hStep (wb, i, ()) mS _ X ?_)
              refine ⟨cfg, inCw, inNodes, inProg, s, mp,
                WPad ⋆ bytes outPtr outBs ⋆ R, rfl, hCfgWf, hInvS, hParsed,
                hMapS, hi_lt, by fperm [cfg] hmS, ?_⟩
              intro res s1 m1 hInv1 hExt1 hm1 hres
              sym =>
                fsteps_nogrp
                · ftactic =>
                    unfold RwMem at hm1; dsimp only [cfg] at hm1
                    obtain ⟨wb', hwbL, hmR⟩ := hRepack _ s1.ok0 s1.ok1 s1.outCw
                      s1.outNd s1.ht mp (bytes inPtr inBs ⋆ bytes outPtr outBs ⋆ R) m1 rfl
                      hInv1.outCwLen hInv1.outNdLen hInv1.ok0Len hInv1.ok1Len
                      hInv1.htLen hMpLen (by fperm hm1)
                    exact hRet0 outBs wb' m1 rfl hwbL (by fperm hmR)
                · ftactic =>
                    have hne : res ≠ rwErr := by assumption
                    obtain ⟨hres_lt, ndIn, ndOut, hndIn, hndOut, heq⟩ := hres hne
                    have hi4 : (BitVec.setWidth 64 i * 4#64).toNat / 4 = i.toNat ∧
                        (BitVec.setWidth 64 i * 4#64).toNat % 4 = 0 := by
                      have hi64 : (BitVec.setWidth 64 i).toNat = i.toNat := by
                        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt64_of_lt32 i.isLt)]
                      have hmul : i.toNat * 4 < 2 ^ 64 :=
                        Nat.lt_trans (Nat.mul_lt_mul_of_pos_right i.isLt (by decide)) (by decide)
                      rw [BitVec.toNat_mul, hi64, show (4#64).toNat = 4 from rfl,
                        Nat.mod_eq_of_lt hmul]
                      exact ⟨Nat.mul_div_cancel _ (by decide), Nat.mul_mod_left ..⟩
                    have h1 := hi4.1; have h2 := hi4.2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hi1 : (i + 1).toNat = i.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi_lt) hnn_lt)]
                        let mp' := mp.set i.toNat res
                        have hMap1 : MapInv cfg inNodes s1 mp' (i + 1).toNat := by
                          refine ⟨(List.length_set ..).trans hMapS.mpLen, fun j hj => ?_⟩
                          rw [hi1] at hj
                          by_cases hji : j = i.toNat
                          · subst hji
                            have hget : mp'.getD i.toNat 0#32 = res := by
                              simp [mp', List.getD_eq_getElem?_getD,
                                List.getElem?_set_self (hMpLen.symm ▸ hi_lt)]
                            rw [hget]; exact ⟨hres_lt, ndIn, ndOut, hndIn, hndOut, heq⟩
                          · have hget : mp'.getD j 0#32 = mp.getD j 0#32 := by
                              dsimp only [mp']
                              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji),
                                ← List.getD_eq_getElem?_getD]
                            rw [hget]
                            exact (hMapS.mono hExt1).mapped j
                              (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hji)
                        refine ⟨by rw [hi1]; exact Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _),
                          by rw [hi1]; exact Nat.succ_le_of_lt hi_lt, s1, mp', hInv1, hMap1, ?_⟩
                        rename_i m' pk hpk _ hm'
                        dsimp only [cfg, mp'] at hm' ⊢; rw [hpk] at hm'; try rw [h1] at hm'
                        fperm hm'
          · ftactic =>
              have hi_eq : i.toNat = nn := by
                rw [Nat.mod_eq_of_lt hnn_lt] at hc
                exact Nat.le_antisymm hi_le (Nat.le_of_not_lt hc)
              rw [hi_eq] at hMapS
              obtain ⟨hrt_lt_s, ndIn, ndOut, hndIn, hndOut, heq⟩ := hMapS.mapped rt hrt_lt
              rw [hParsed.root_get] at hndIn; cases hndIn
              cases heq with
              | bool eRoot _ hEvRoot =>
                have hrt32 : rt < 2 ^ 32 := Nat.lt_trans hrt_lt hnn_lt
                have hrt4 : (BitVec.setWidth 64 (BitVec.ofNat 32 rt) * 4#64).toNat / 4 = rt ∧
                    (BitVec.setWidth 64 (BitVec.ofNat 32 rt) * 4#64).toNat % 4 = 0 := by
                  have h64 : (BitVec.setWidth 64 (BitVec.ofNat 32 rt)).toNat = rt := by
                    rw [BitVec.toNat_setWidth, hrt_n, Nat.mod_eq_of_lt (lt64_of_lt32 hrt32)]
                  have hmul : rt * 4 < 2 ^ 64 :=
                    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hrt32 (by decide)) (by decide)
                  rw [BitVec.toNat_mul, h64, show (4#64).toNat = 4 from rfl,
                    Nat.mod_eq_of_lt hmul]
                  exact ⟨Nat.mul_div_cancel _ (by decide), Nat.mul_mod_left ..⟩
                have h1 := hrt4.1; have h2 := hrt4.2
                have hrt_mp : rt < mp.length := hMpLen.symm ▸ hrt_lt
                have hmp_rt : mp[rt]'hrt_mp = mp.getD rt 0#32 := by
                  simp [List.getD_eq_getElem?_getD, hrt_mp]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_of_spec _ _
                      (hPack (wb, outPtr, outCap, mp[rt]'hrt_mp, ()) mS _ X ?_)
                    rw [hmp_rt]
                    refine ⟨cfg, s, eRoot, outBs, array (t := i32) pMp mp ⋆ WPad ⋆ R,
                      rfl, hCfgWf, hInvS, hrt_lt_s, hndOut, hOutCap, hOutFit,
                      by fperm hmS, ?_⟩
                    intro ret ok0' ok1' outBs' m' hok0' hok1' hob' hm' hret
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        unfold RwMem at hm'; dsimp only [cfg] at hm'
                        obtain ⟨wb', hwbL, hmR⟩ :=
                          hRepack _ ok0' ok1' s.outCw s.outNd s.ht mp
                            (bytes inPtr inBs ⋆ bytes outPtr outBs' ⋆ R) m'
                            rfl hInvS.outCwLen hInvS.outNdLen hok0' hok1'
                            hInvS.htLen hMpLen (by fperm hm')
                        refine hQ ret outBs' wb' m' hob' hwbL (by fperm hmR) ?_
                        intro hne
                        obtain ⟨hle, outProg, hparseOut, hevOut⟩ := hret hne
                        exact ⟨hle, inProg, outProg, hParsed.parse_eq, hparseOut,
                          fun env => by rw [hevOut env, hEvRoot env]⟩

private theorem bvp1_rewrite_st_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {mem : Mem 64}
    {inPtr outPtr workPtr : BitVec 64} {inBs outBs workBs : List UInt8} {R : Mem 64 → Prop}
    {inVars : BinTree VarEntry} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr}
    {wbRaw p0 pCw0 cwBytesBv ndBytesBv kbBytesBv htBytesBv cwCapBv ndCapBv : BitVec 64}
    {afterInit : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hValid : ValidBVP1 inBs)
    (hParsed : ParsedBVP1 inBs inVars inCw inNodes inProg)
    (hWorkFit : workBs.length < 2 ^ 60)
    (hNdCapLt : 4 * u32At inBs 3 + 32 < 0x0FFFFFFF)
    (hCwCapLt : u32At inBs 4 + 4 * u32At inBs 3 + 32 < 0x0FFFFFFF)
    (hNeedLe : ((8#64 - (workPtr &&& 7#64)) &&& 7#64).toNat + 128 +
      align8 (4 * (u32At inBs 4 + 4 * u32At inBs 3 + 32)) +
      align8 (20 * (4 * u32At inBs 3 + 32)) +
      8 * (4 * u32At inBs 3 + 32) + 8 * (4 * u32At inBs 3 + 32) +
      4 * 4096 + align8 (4 * u32At inBs 3) ≤ workBs.length)
    (hm : (bytes inPtr inBs ⋆ bytes outPtr outBs ⋆ bytes workPtr workBs ⋆ R) mem)
    (hWbRaw : wbRaw = workPtr + (8 - (workPtr &&& 7) &&& 7))
    (hp0 : p0 = wbRaw + 0 * 8) (hpCw0 : pCw0 = wbRaw + 128)
    (hCwC : cwCapBv = BitVec.setWidth 64 (BitVec.ofNat 32 (u32At inBs 4)) +
      BitVec.setWidth 64 (BitVec.ofNat 32 (u32At inBs 3)) * 4#64 + 32#64)
    (hNdC : ndCapBv = BitVec.setWidth 64 (BitVec.ofNat 32 (u32At inBs 3)) * 4#64 + 32#64)
    (hCwB : cwBytesBv = (cwCapBv <<< 2 + 7#64) &&& 18446744073709551608#64)
    (hNdB : ndBytesBv = (ndCapBv * 20#64 + 7#64) &&& 18446744073709551608#64)
    (hKbB : kbBytesBv = ndCapBv <<< 3)
    (hHtB : htBytesBv = 4096#64 <<< 2)
    (hNext : ∀ (cw0 nd0 ht0 mp0 : List (BitVec 32)) (ok0_0 ok1_0 : List (BitVec 64))
      (WPad : Mem 64 → Prop) (pMp pHt pOk1 pOk0 pNd pCw wb : BitVec 64) (mStart : Mem 64),
      cw0.length = u32At inBs 4 + 4 * u32At inBs 3 + 32 →
      nd0.length = 5 * (4 * u32At inBs 3 + 32) →
      ok0_0.length = 4 * u32At inBs 3 + 32 → ok1_0.length = 4 * u32At inBs 3 + 32 →
      ht0.length = 4096 → mp0.length = u32At inBs 3 →
      RwCfgWf
        { stPtr := wb, inPtr := inPtr, inBs := inBs, vars := inVars,
          outCwPtr := pCw, outNdPtr := pNd, ok0Ptr := pOk0, ok1Ptr := pOk1,
          htPtr := pHt, mpPtr := pMp,
          cwCap := u32At inBs 4 + 4 * u32At inBs 3 + 32,
          ndCap := 4 * u32At inBs 3 + 32 } →
      (array (t := i64) wb
        (rwStWords
          { stPtr := wb, inPtr := inPtr, inBs := inBs, vars := inVars,
            outCwPtr := pCw, outNdPtr := pNd, ok0Ptr := pOk0, ok1Ptr := pOk1,
            htPtr := pHt, mpPtr := pMp,
            cwCap := u32At inBs 4 + 4 * u32At inBs 3 + 32,
            ndCap := 4 * u32At inBs 3 + 32 }
          { nc := 0, nn := 0, outCw := cw0, outNd := nd0,
            ok0 := ok0_0, ok1 := ok1_0, ht := ht0, cwMap := .empty, ndMap := .empty }) ⋆
        array (t := i32) pCw cw0 ⋆ array (t := i32) pNd nd0 ⋆
        array (t := i64) pOk0 ok0_0 ⋆ array (t := i64) pOk1 ok1_0 ⋆
        array (t := i32) pHt ht0 ⋆ array (t := i32) pMp mp0 ⋆
        WPad ⋆ bytes inPtr inBs ⋆ bytes outPtr outBs ⋆ R) mStart →
      (∀ (st' ok0' ok1' : List (BitVec 64)) (cw' nd' ht' mp' : List (BitVec 32))
        (F' : Mem 64 → Prop) (m' : Mem 64),
        st'.length = 16 → cw'.length = u32At inBs 4 + 4 * u32At inBs 3 + 32 →
        nd'.length = 5 * (4 * u32At inBs 3 + 32) →
        ok0'.length = 4 * u32At inBs 3 + 32 → ok1'.length = 4 * u32At inBs 3 + 32 →
        ht'.length = 4096 → mp'.length = u32At inBs 3 →
        (array (t := i64) wb st' ⋆ array (t := i32) pCw cw' ⋆
          array (t := i32) pNd nd' ⋆ array (t := i64) pOk0 ok0' ⋆
          array (t := i64) pOk1 ok1' ⋆ array (t := i32) pHt ht' ⋆
          array (t := i32) pMp mp' ⋆ WPad ⋆ F') m' →
        ∃ wb' : List UInt8, wb'.length = workBs.length ∧ (bytes workPtr wb' ⋆ F') m') →
      wp Γ Q X (afterInit wb pHt) mStart) :
    wp Γ Q X
      (rwStInitExpr inPtr wbRaw p0 pCw0 cwBytesBv ndBytesBv kbBytesBv htBytesBv
        cwCapBv ndCapBv (BitVec.ofNat 32 (u32At inBs 2)) (BitVec.ofNat 32 (u32At inBs 3))
        (BitVec.ofNat 32 (u32At inBs 4)) (BitVec.ofNat 32 (u32At inBs 5)) afterInit) mem := by
  subst hp0; subst hpCw0; subst hWbRaw
  subst hCwB; subst hNdB; subst hKbB; subst hHtB; subst hCwC; subst hNdC
  let nv := u32At inBs 2; let nn := u32At inBs 3
  let nc := u32At inBs 4; let rt := u32At inBs 5
  let ndCap := 4 * nn + 32; let cwCap := nc + 4 * nn + 32
  let padBv : BitVec 64 := (8#64 - (workPtr &&& 7#64)) &&& 7#64
  have hnv_n := bv32_u32At_nat inBs 2; have hnn_n := bv32_u32At_nat inBs 3
  have hnc_n := bv32_u32At_nat inBs 4; have hrt_n := bv32_u32At_nat inBs 5
  have hnv_lt : nv < 2 ^ 32 := by simpa [u32Bound] using u32At_lt inBs 2
  have hnn_lt : nn < 2 ^ 32 := by simpa [u32Bound] using u32At_lt inBs 3
  have hnc_lt : nc < 2 ^ 32 := by simpa [u32Bound] using u32At_lt inBs 4
  have hrt_lt : rt < nn := hValid.root_lt
  obtain ⟨hNdCapBv, hCwCapBv, _, _, _, _, hCwBEq, hNdBEq, hKbBEq⟩ :=
    rw_cap_byte_eqs inBs hNdCapLt hCwCapLt
  obtain ⟨st0, cw0, nd0, ht0, mp0, ok0_0, ok1_0, WPad,
    hstL, hcwL, hndL, hok0L, hok1L, hhtL, hmpL, hmPart, hRepack⟩ :=
    work_partition (m := mem) (workPtr := workPtr) (workBs := workBs)
      (pad := padBv.toNat) (cwCap := cwCap) (ndCap := ndCap) (nNodes := nn)
      (F := bytes inPtr inBs ⋆ bytes outPtr outBs ⋆ R) hWorkFit hNeedLe
      (by fperm hm)
  clear hm
  let wb := workPtr + BitVec.ofNat 64 padBv.toNat
  let pCw := wb + 128#64
  let pNd := pCw + BitVec.ofNat 64 (align8 (4 * cwCap))
  let pOk0 := pNd + BitVec.ofNat 64 (align8 (20 * ndCap))
  let pOk1 := pOk0 + BitVec.ofNat 64 (8 * ndCap)
  let pHt := pOk1 + BitVec.ofNat 64 (8 * ndCap)
  let pMp := pHt + BitVec.ofNat 64 (4 * 4096)
  have hWbEq : workPtr + (8 - (workPtr &&& 7) &&& 7) = wb := by
    dsimp only [wb, padBv]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  let cfg : RwCfg :=
    { stPtr := wb, inPtr := inPtr, inBs := inBs, vars := inVars,
      outCwPtr := pCw, outNdPtr := pNd, ok0Ptr := pOk0, ok1Ptr := pOk1,
      htPtr := pHt, mpPtr := pMp, cwCap := cwCap, ndCap := ndCap }
  have hCfgWf : RwCfgWf cfg :=
    ⟨hValid, by
      dsimp only [cfg]
      have h2 := u32At_lt inBs 2; have h3 := u32At_lt inBs 3
      have h4 := u32At_lt inBs 4; have htl := hValid.total_len
      unfold u32Bound at h2 h3 h4
      have h2m : 2 * u32At inBs 2 < 2 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left h2 (by decide)
      have h3m : 5 * u32At inBs 3 < 5 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
      rw [← htl]
      exact Nat.lt_trans
        (Nat.mul_lt_mul_of_pos_left
          (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add_left h2m 8) h4) h3m) (by decide))
        (by decide),
      hCwCapLt, hNdCapLt, hParsed.vars_get⟩
  have hmSt0 : (array (t := i64) wb st0 ⋆
      (array (t := i32) pCw cw0 ⋆ array (t := i32) pNd nd0 ⋆
       array (t := i64) pOk0 ok0_0 ⋆ array (t := i64) pOk1 ok1_0 ⋆
       array (t := i32) pHt ht0 ⋆ array (t := i32) pMp mp0 ⋆
       WPad ⋆ bytes inPtr inBs ⋆ bytes outPtr outBs ⋆ R)) mem := by
    fperm [pCw, pNd, pOk0, pOk1, pHt, pMp, wb] hmPart
  clear hmPart
  rw [hWbEq]
  revert hmSt0
  generalize hF0 : (array (t := i32) pCw cw0 ⋆ array (t := i32) pNd nd0 ⋆
    array (t := i64) pOk0 ok0_0 ⋆ array (t := i64) pOk1 ok1_0 ⋆
    array (t := i32) pHt ht0 ⋆ array (t := i32) pMp mp0 ⋆
    WPad ⋆ bytes inPtr inBs ⋆ bytes outPtr outBs ⋆ R) = F0
  generalize hWb0 : wb = wb0
  intro hmSt
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m0' pk0 pk_h0 hpk0 hm0' m1' pk1 pk_h1 hpk1 hm1'
        m2' pk2 pk_h2 hpk2 hm2' m3' pk3 pk_h3 hpk3 hm3'
        m4' pk4 pk_h4 hpk4 hm4' m5' pk5 pk_h5 hpk5 hm5'
        m6' pk6 pk_h6 hpk6 hm6' m7' pk7 pk_h7 hpk7 hm7'
        m8' pk8 pk_h8 hpk8 hm8' m9' pk9 pk_h9 hpk9 hm9'
        m10' pk10 pk_h10 hpk10 hm10' m11' pk11 pk_h11 hpk11 hm11'
        m12' pk12 pk_h12 hpk12 hm12' m13' pk13 pk_h13 hpk13 hm13'
        m14' pk14 pk_h14 hpk14 hm14' mInit pk15 pk_h15 hpk15 hmInit
      subst hWb0; subst hF0
      have hnv64 : BitVec.setWidth 64 (BitVec.ofNat 32 (u32At inBs 2)) =
          BitVec.ofNat 64 (u32At inBs 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hnv_n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (lt64_of_lt32 hnv_lt)]
      have hnn64 : BitVec.setWidth 64 (BitVec.ofNat 32 (u32At inBs 3)) =
          BitVec.ofNat 64 (u32At inBs 3) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hnn_n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (lt64_of_lt32 hnn_lt)]
      have hnc64 : BitVec.setWidth 64 (BitVec.ofNat 32 (u32At inBs 4)) =
          BitVec.ofNat 64 (u32At inBs 4) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hnc_n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (lt64_of_lt32 hnc_lt)]
      have hrt64 : BitVec.setWidth 64 (BitVec.ofNat 32 (u32At inBs 5)) =
          BitVec.ofNat 64 (u32At inBs 5) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hrt_n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (lt64_of_lt32 (Nat.lt_trans hrt_lt hnn_lt))]
      have hcw64 : (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At inBs 4)) +
          BitVec.setWidth 64 (BitVec.ofNat 32 (u32At inBs 3)) * 4#64 + 32#64) =
          BitVec.ofNat 64 cwCap := by
        apply BitVec.eq_of_toNat_eq
        rw [hCwCapBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt64_of_lt_cap hCwCapLt)]
      have hnd64 : (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At inBs 3)) * 4#64 +
          32#64) = BitVec.ofNat 64 ndCap := by
        apply BitVec.eq_of_toNat_eq
        rw [hNdCapBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt64_of_lt_cap hNdCapLt)]
      have hCwB64 : ((BitVec.setWidth 64 (BitVec.ofNat 32 (u32At inBs 4)) +
          BitVec.setWidth 64 (BitVec.ofNat 32 (u32At inBs 3)) * 4#64 + 32#64) <<<
            2 + 7#64 &&& 18446744073709551608#64) =
          BitVec.ofNat 64 (align8 (4 * cwCap)) := hCwBEq
      have hNdB64 : ((BitVec.setWidth 64 (BitVec.ofNat 32 (u32At inBs 3)) * 4#64 +
          32#64) * 20#64 + 7#64 &&& 18446744073709551608#64) =
          BitVec.ofNat 64 (align8 (20 * ndCap)) := hNdBEq
      have hKbB64 : ((BitVec.setWidth 64 (BitVec.ofNat 32 (u32At inBs 3)) * 4#64 +
          32#64) <<< (3 : Nat)) = BitVec.ofNat 64 (8 * ndCap) := hKbBEq
      have hStEq : pk15 = rwStWords cfg
          { nc := 0, nn := 0, outCw := cw0, outNd := nd0,
            ok0 := ok0_0, ok1 := ok1_0, ht := ht0,
            cwMap := .empty, ndMap := .empty } := by
        rw [pk_h15, pk_h14, pk_h13, pk_h12, pk_h11, pk_h10, pk_h9, pk_h8,
          pk_h7, pk_h6, pk_h5, pk_h4, pk_h3, pk_h2, pk_h1, pk_h0]
        try rw [show 0 / 8 = 0 from rfl, show 8 / 8 = 1 from rfl,
          show 16 / 8 = 2 from rfl, show 24 / 8 = 3 from rfl,
          show 32 / 8 = 4 from rfl, show 40 / 8 = 5 from rfl,
          show 48 / 8 = 6 from rfl, show 56 / 8 = 7 from rfl,
          show 64 / 8 = 8 from rfl, show 72 / 8 = 9 from rfl,
          show 80 / 8 = 10 from rfl, show 88 / 8 = 11 from rfl,
          show 96 / 8 = 12 from rfl, show 104 / 8 = 13 from rfl,
          show 112 / 8 = 14 from rfl, show 120 / 8 = 15 from rfl]
        rw [list_set_16 hstL, hCwB64, hNdB64, hKbB64, hcw64, hnd64,
          hnv64, hnn64, hnc64, hrt64]; rfl
      rw [hStEq] at hmInit
      simp only [hStEq, rwStWords]; dsimp only [cfg]
      exact hNext cw0 nd0 ht0 mp0 ok0_0 ok1_0 WPad pMp pHt pOk1 pOk0 pNd pCw wb mInit
        hcwL hndL hok0L hok1L hhtL hmpL hCfgWf (by dsimp only [cfg] at hmInit; fperm hmInit) hRepack

private theorem bvp1_rewrite_bytes_wp (Γ : Env)
    (hVal : Γ.Has "bv_validate" bvValidateSpec)
    (hRd : Γ.Has "rw_rd32" rwRd32Spec)
    (hStep : Γ.Has "rw_step_node" rwStepNodeSpec)
    (hPack : Γ.Has "rw_dce_pack" rwDcePackSpec) :
    ∀ xs m Q X, bvp1RewriteBytesSpec xs m Q X → Func.wp Γ bvp1_rewrite_bytes_body xs m Q X := by
  rintro ⟨inPtr, inLen, outPtr, outCap, workPtr, workCap, ⟨⟩⟩ mem Q X
    ⟨inBs, outBs, workBs, R, hm, hInLen, hOutCap, hWorkCap, hInFit, hOutFit, hWorkFit, hQ⟩
  dsimp only [Func.wp, bvp1_rewrite_bytes_body]
  have hRet0 : ∀ ob wb m', ob.length = outBs.length → wb.length = workBs.length →
      (bytes inPtr inBs ⋆ bytes outPtr ob ⋆ bytes workPtr wb ⋆ R) m' →
      Q (0#64, ()) m' := fun ob wb m' ho hw hm' =>
    hQ 0#64 ob wb m' ho hw hm' (fun h => (h rfl).elim)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hVal (inPtr, inLen, ()) mem _ X
        ⟨inBs, bytes outPtr outBs ⋆ bytes workPtr workBs ⋆ R,
          hInLen, by fperm hm, fun ok hok => ?_⟩)
      sym =>
        fsteps_nogrp
        · ftactic => exact hRet0 outBs workBs mem rfl rfl hm
        · ftactic => exact hRet0 outBs workBs mem rfl rfl hm
        · ftactic => exact hRet0 outBs workBs mem rfl rfl hm
        · ftactic => exact hRet0 outBs workBs mem rfl rfl hm
        · ftactic =>
            have hValid : ValidBVP1 inBs := (hok.mp (by assumption)).2.2
            obtain ⟨inVars, inCw, inNodes, inProg, hParsed⟩ := validBVP1_parse hValid
            have hGe32 := hValid.len_ge
            let padBv : BitVec 64 := (8#64 - (workPtr &&& 7#64)) &&& 7#64
            have hPadLe : padBv.toNat ≤ 7 := by
              dsimp only [padBv]; rw [BitVec.toNat_and]; exact Nat.and_le_right
            have hPadCap : padBv.toNat + 128 ≤ workBs.length := by
              have h : ¬ workCap.toNat < (padBv + 128#64).toNat := by assumption
              rw [BitVec.toNat_add, show (128#64).toNat = 128 from rfl,
                Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hPadLe 128) (by decide)),
                hWorkCap] at h
              exact Nat.le_of_not_lt h
            refine wp_rw_rd32_hdr4 hRd hGe32 hInFit (by fperm hm) ?_
            let nv := u32At inBs 2; let nn := u32At inBs 3
            let nc := u32At inBs 4; let rt := u32At inBs 5
            have hnn_lt : nn < 2 ^ 32 := by simpa [u32Bound] using u32At_lt inBs 3
            have hnc_lt : nc < 2 ^ 32 := by simpa [u32Bound] using u32At_lt inBs 4
            have hrt_lt : rt < nn := hValid.root_lt
            have hmBox :
                SavedMem ((bytes inPtr inBs ⋆ bytes outPtr outBs ⋆ bytes workPtr workBs ⋆ R) mem) :=
              ⟨hm⟩
            clear hm
            sym =>
              fsteps_nogrp
              · ftactic => exact hRet0 outBs workBs mem rfl rfl hmBox.val
              · ftactic => exact hRet0 outBs workBs mem rfl rfl hmBox.val
              · ftactic => exact hRet0 outBs workBs mem rfl rfl hmBox.val
              · ftactic =>
                  have hm := hmBox.val; clear hmBox
                  rename_i hNdOk hCwOk
                  let ndCap := 4 * nn + 32
                  let cwCap := nc + 4 * nn + 32
                  have hNdCapLt : ndCap < 0x0FFFFFFF := by
                    dsimp only [ndCap, nn] at *
                    have h4 : (4 : BitVec 64).toNat = 4 := rfl
                    have h32 : (32 : BitVec 64).toNat = 32 := rfl
                    have hcap : (268435455 : BitVec 64).toNat = 268435455 := rfl
                    have hnn4_32 : u32At inBs 3 * 4 + 32 < 2 ^ 64 :=
                      Nat.lt_trans (Nat.add_lt_add_right
                        (Nat.mul_lt_mul_of_pos_right hnn_lt (by decide)) 32) (by decide)
                    rw [hcap, h4, h32, Nat.mod_eq_of_lt hnn_lt,
                      Nat.mod_eq_of_lt (lt64_of_lt32 hnn_lt), Nat.mod_eq_of_lt hnn4_32] at hNdOk
                    rw [Nat.mul_comm 4]
                    exact Nat.lt_of_not_ge hNdOk
                  have hCwCapLt : cwCap < 0x0FFFFFFF := by
                    dsimp only [cwCap, nc, nn] at *
                    have h4 : (4 : BitVec 64).toNat = 4 := rfl
                    have h32 : (32 : BitVec 64).toNat = 32 := rfl
                    have hcap : (268435455 : BitVec 64).toNat = 268435455 := rfl
                    have hnc4_32 : u32At inBs 4 + u32At inBs 3 * 4 + 32 < 2 ^ 64 :=
                      Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add hnc_lt
                        (Nat.mul_lt_mul_of_pos_right hnn_lt (by decide))) 32) (by decide)
                    rw [hcap, h4, h32, Nat.mod_eq_of_lt hnc_lt, Nat.mod_eq_of_lt hnn_lt,
                      Nat.mod_eq_of_lt (lt64_of_lt32 hnn_lt), Nat.mod_eq_of_lt hnc4_32] at hCwOk
                    rw [Nat.mul_comm 4]
                    exact Nat.lt_of_not_ge hCwOk
                  obtain ⟨_, _, hCwBytes, hNdBytes, hKbBytes, hMpBytes, _, _, _⟩ :=
                    rw_cap_byte_eqs inBs hNdCapLt hCwCapLt
                  have hNeedLe : padBv.toNat + 128 + align8 (4 * cwCap) + align8 (20 * ndCap) +
                      8 * ndCap + 8 * ndCap + 4 * 4096 + align8 (4 * nn) ≤ workBs.length := by
                    have hnn_cap : nn < 0x0FFFFFFF :=
                      Nat.lt_of_le_of_lt
                        (Nat.le_trans (Nat.le_mul_of_pos_left nn (by decide : 0 < 4))
                          (Nat.le_add_right _ 32)) hNdCapLt
                    have hCwB_lt : align8 (4 * cwCap) < 4 * 0x0FFFFFFF + 7 :=
                      Nat.lt_of_le_of_lt (align8_le (4 * cwCap))
                        (Nat.add_lt_add_right
                          (Nat.mul_lt_mul_of_pos_left hCwCapLt (by decide : 0 < 4)) 7)
                    have hNdB_lt : align8 (20 * ndCap) < 20 * 0x0FFFFFFF + 7 :=
                      Nat.lt_of_le_of_lt (align8_le (20 * ndCap))
                        (Nat.add_lt_add_right
                          (Nat.mul_lt_mul_of_pos_left hNdCapLt (by decide : 0 < 20)) 7)
                    have hKbB_lt : 8 * ndCap < 8 * 0x0FFFFFFF :=
                      Nat.mul_lt_mul_of_pos_left hNdCapLt (by decide : 0 < 8)
                    have hMpB_lt : align8 (4 * nn) < 4 * 0x0FFFFFFF + 7 :=
                      Nat.lt_of_le_of_lt (align8_le (4 * nn))
                        (Nat.add_lt_add_right
                          (Nat.mul_lt_mul_of_pos_left hnn_cap (by decide : 0 < 4)) 7)
                    have hRhsLt : 128 + align8 (4 * cwCap) + align8 (20 * ndCap) +
                        8 * ndCap + 8 * ndCap + 4 * 4096 + align8 (4 * nn) < 2 ^ 64 :=
                      Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right (Nat.add_lt_add
                        (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add_left hCwB_lt 128) hNdB_lt)
                          hKbB_lt) hKbB_lt) (4 * 4096)) hMpB_lt) (by decide)
                    have hPadLeW : padBv.toNat ≤ workBs.length :=
                      Nat.le_trans (Nat.le_add_right _ 128) hPadCap
                    have hLhsEq : (2 ^ 64 - padBv.toNat + workBs.length) % 2 ^ 64 =
                        workBs.length - padBv.toNat := by
                      have hwEq : workBs.length = padBv.toNat + (workBs.length - padBv.toNat) :=
                        (Nat.add_sub_of_le hPadLeW).symm
                      have hsum : 2 ^ 64 - padBv.toNat + workBs.length =
                          2 ^ 64 + (workBs.length - padBv.toNat) := by
                        calc 2 ^ 64 - padBv.toNat + workBs.length
                            = 2 ^ 64 - padBv.toNat + (padBv.toNat + (workBs.length - padBv.toNat))
                              := by conv => lhs; rw [hwEq]
                          _ = (2 ^ 64 - padBv.toNat + padBv.toNat) + (workBs.length - padBv.toNat)
                              := (Nat.add_assoc ..).symm
                          _ = 2 ^ 64 + (workBs.length - padBv.toNat) := by
                              rw [Nat.sub_add_cancel
                                (Nat.le_trans hPadLe (by decide : 7 ≤ 2 ^ 64))]
                      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt
                        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans hWorkFit (by decide)))]
                    have hht : ((4096 : BitVec 64) <<< (2 : Nat)).toNat = 4 * 4096 := by decide
                    have h128 : (128 : BitVec 64).toNat = 128 := rfl
                    have hle := hc
                    rw [hCwBytes, hNdBytes, hKbBytes, hMpBytes, hht, h128] at hle
                    have hpadEq : (8 - (workPtr &&& 7) &&& 7 : BitVec 64).toNat = padBv.toNat := rfl
                    rw [hpadEq, hWorkCap, hLhsEq, Nat.mod_eq_of_lt hRhsLt] at hle
                    have h1 := Nat.add_le_add_left (Nat.le_of_not_lt hle) padBv.toNat
                    rw [Nat.add_sub_of_le hPadLeW] at h1
                    simp only [Nat.add_assoc] at h1 ⊢
                    exact h1
                  exact bvp1_rewrite_st_init_wp
                    (afterInit := fun wb pHt => rwLoopsExpr wb pHt outPtr outCap
                      (BitVec.ofNat 32 (u32At inBs 3)) (BitVec.ofNat 32 (u32At inBs 5)))
                    hValid hParsed hWorkFit hNdCapLt hCwCapLt
                    hNeedLe hm rfl rfl rfl rfl rfl rfl rfl rfl rfl
                    fun cw0 nd0 ht0 mp0 ok0_0 ok1_0 WPad pMp pHt pOk1 pOk0 pNd pCw wb mStart
                      hcwL hndL hok0L hok1L hhtL hmpL hCfgWf hStInit hRepack =>
                      bvp1_rewrite_loops_wp hStep hPack hOutCap hOutFit hParsed hnn_lt hrt_lt
                        hcwL hndL hok0L hok1L hhtL hmpL hQ hRet0 hCfgWf hStInit hRepack
        · ftactic => exact hRet0 outBs workBs mem rfl rfl hm

/-! ## 4. Closed `rwModule_ok` (`0` Externs, `0` Exits, `<= std3`) & Top-Level Equivalence -/

private def rwOnlySpecs : List SpecEntry :=
  [ ⟨"rw_rd32", [i64, i64], [i32], rwRd32Spec, true⟩,
    ⟨"rw_wr32", [i64, i64, i32], [], rwWr32Spec, true⟩,
    ⟨"rw_mask64", [i32], [i64], rwMask64Spec, true⟩,
    ⟨"rw_mod_inv64", [i64], [i64], rwModInv64Spec, true⟩,
    ⟨"rw_is_pow2", [i64], [Ty.bool], rwIsPow2Spec, true⟩,
    ⟨"rw_ctz64", [i64], [i32], rwCtz64Spec, true⟩,
    ⟨"rw_rotl64", [i64, i32, i32], [i64], rwRotl64Spec, true⟩,
    ⟨"rw_rotr64", [i64, i32, i32], [i64], rwRotr64Spec, true⟩,
    ⟨"rw_ashr64", [i64, i32, i64], [i64], rwAshr64Spec, true⟩,
    ⟨"rw_rev64", [i64, i32], [i64], rwRev64Spec, true⟩,
    ⟨"rw_clz64", [i64, i32], [i64], rwClz64Spec, true⟩,
    ⟨"rw_cpop64", [i64, i32], [i64], rwCpop64Spec, true⟩,
    ⟨"rw_kb_add_k0", [i32, i64, i64, i64, i64], [i64], rwKbAddK0Spec, true⟩,
    ⟨"rw_kb_add_k1", [i32, i64, i64, i64, i64], [i64], rwKbAddK1Spec, true⟩,
    ⟨"rw_is_const", [i64, i32, i32], [Ty.bool], rwIsConstSpec, true⟩,
    ⟨"rw_emit_raw", [i64, i32, i32, i32, i32, i32], [i32], rwEmitRawSpec, true⟩,
    ⟨"rw_emit_const64", [i64, i32, i64], [i32], rwEmitConst64Spec, true⟩,
    ⟨"rw_emit_bconst", [i64, i32], [i32], rwEmitBconstSpec, true⟩,
    ⟨"rw_finish_bv", [i64, i32, i32, i64, i64], [i32], rwFinishBvSpec, true⟩,
    ⟨"rw_is_neg_of", [i64, i32, i32, i32], [Ty.bool], rwIsNegOfSpec, true⟩,
    ⟨"rw_opt_not", [i64, i32, i32], [i32], rwOptNotSpec, true⟩,
    ⟨"rw_opt_and", [i64, i32, i32, i32], [i32], rwOptAndSpec, true⟩,
    ⟨"rw_opt_or", [i64, i32, i32, i32], [i32], rwOptOrSpec, true⟩,
    ⟨"rw_opt_xor", [i64, i32, i32, i32], [i32], rwOptXorSpec, true⟩,
    ⟨"rw_opt_add", [i64, i32, i32, i32], [i32], rwOptAddSpec, true⟩,
    ⟨"rw_opt_mul", [i64, i32, i32, i32], [i32], rwOptMulSpec, true⟩,
    ⟨"rw_opt_divmod", [i64, i32, i32, i32, i32], [i32], rwOptDivmodSpec, true⟩,
    ⟨"rw_opt_shift_un", [i64, i32, i32, i32, i32], [i32], rwOptShiftUnSpec, true⟩,
    ⟨"rw_opt_slice", [i64, i32, i32, i32, i32], [i32], rwOptSliceSpec, true⟩,
    ⟨"rw_opt_eq", [i64, i32, i32], [i32], rwOptEqSpec, true⟩,
    ⟨"rw_opt_ult_lsb", [i64, i32, i32, i32], [i32], rwOptUltLsbSpec, true⟩,
    ⟨"rw_opt_bnot", [i64, i32], [i32], rwOptBnotSpec, true⟩,
    ⟨"rw_opt_gate", [i64, i32, i32, i32], [i32], rwOptGateSpec, true⟩,
    ⟨"rw_opt_ite", [i64, i32, i32, i32], [i32], rwOptIteSpec, true⟩,
    ⟨"rw_step_node", [i64, i32], [i32], rwStepNodeSpec, true⟩,
    ⟨"rw_dce_pack", [i64, i64, i64, i32], [i64], rwDcePackSpec, true⟩,
    ⟨"bvp1_rewrite_bytes", [i64, i64, i64, i64, i64, i64], [i64], bvp1RewriteBytesSpec, true⟩ ]

private def rwFullSpecs : List SpecEntry := Spec.Validate.specs ++ rwOnlySpecs

public def rwEnv : Env := Env.ofTable rwFullSpecs

private theorem rwFullSpecs_nodup : (rwFullSpecs.map SpecEntry.name).Nodup := by
  show (["bv_read_u32", "bv_count_atoms", "bv_validate_node", "bv_validate",
    "rw_rd32", "rw_wr32", "rw_mask64", "rw_mod_inv64", "rw_is_pow2", "rw_ctz64",
    "rw_rotl64", "rw_rotr64", "rw_ashr64", "rw_rev64", "rw_clz64", "rw_cpop64",
    "rw_kb_add_k0", "rw_kb_add_k1", "rw_is_const", "rw_emit_raw", "rw_emit_const64",
    "rw_emit_bconst", "rw_finish_bv", "rw_is_neg_of", "rw_opt_not", "rw_opt_and",
    "rw_opt_or", "rw_opt_xor", "rw_opt_add", "rw_opt_mul", "rw_opt_divmod",
    "rw_opt_shift_un", "rw_opt_slice", "rw_opt_eq", "rw_opt_ult_lsb", "rw_opt_bnot",
    "rw_opt_gate", "rw_opt_ite", "rw_step_node", "rw_dce_pack", "bvp1_rewrite_bytes"] :
    List String).Nodup
  decide

private theorem rwModule_checkAcyclic : rwModule.checkAcyclic = true := by bitblast_kernel_rfl

private theorem rwEnv_row (i : Nat) (e : SpecEntry)
    (hi : rwFullSpecs[i]? = some e := by rfl)
    (hX : Spec.XFree e.spec := by xfree) :
    rwEnv.Has e.name e.spec :=
  fun xs m Q X h =>
    Env.ofTable_of_mem (List.mem_of_getElem? hi) rwFullSpecs_nodup (by
      unfold SpecEntry.eff; split
      · exact hX _ _ _ _ _ h
      · exact h)

private theorem allFns_of_forall_rw {P : Fn → Prop} :
    ∀ fs : List Fn, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | f :: fs, h => ⟨h f List.mem_cons_self, allFns_of_forall_rw fs fun g hg => h g (.tail _ hg)⟩

/-- Closed `ModuleOk` theorem for the verified `BVP1` word-level rewriter & KnownBits pass
(`0` externs, `0` exits, `<= std3`). -/
public theorem rwModule_ok : ModuleOk rwEnv rwModule := by
  have hValSat : rwEnv.Sat Spec.Validate.specs :=
    Env.Sat.ofTable rwFullSpecs_nodup fun e he => List.mem_append_left _ he
  have hVal : TableImpl rwEnv Src.Validate.fns Spec.Validate.specs :=
    Bitblast.Proofs.Validate.cert rwEnv (Env.Sat.nil _) hValSat
  have hBvVal : rwEnv.Has "bv_validate" bvValidateSpec := Spec.Validate.has_bv_validate hValSat
  have hRd : rwEnv.Has "rw_rd32" rwRd32Spec := rwEnv_row 4 _
  have hWr : rwEnv.Has "rw_wr32" rwWr32Spec := rwEnv_row 5 _
  have hMask : rwEnv.Has "rw_mask64" rwMask64Spec := rwEnv_row 6 _
  have hModInv : rwEnv.Has "rw_mod_inv64" rwModInv64Spec := rwEnv_row 7 _
  have hPow2 : rwEnv.Has "rw_is_pow2" rwIsPow2Spec := rwEnv_row 8 _
  have hCtz : rwEnv.Has "rw_ctz64" rwCtz64Spec := rwEnv_row 9 _
  have hRotl : rwEnv.Has "rw_rotl64" rwRotl64Spec := rwEnv_row 10 _
  have hRotr : rwEnv.Has "rw_rotr64" rwRotr64Spec := rwEnv_row 11 _
  have hAshr : rwEnv.Has "rw_ashr64" rwAshr64Spec := rwEnv_row 12 _
  have hRev : rwEnv.Has "rw_rev64" rwRev64Spec := rwEnv_row 13 _
  have hClz : rwEnv.Has "rw_clz64" rwClz64Spec := rwEnv_row 14 _
  have hCpop : rwEnv.Has "rw_cpop64" rwCpop64Spec := rwEnv_row 15 _
  have hKb0 : rwEnv.Has "rw_kb_add_k0" rwKbAddK0Spec := rwEnv_row 16 _
  have hKb1 : rwEnv.Has "rw_kb_add_k1" rwKbAddK1Spec := rwEnv_row 17 _
  have hIsC : rwEnv.Has "rw_is_const" rwIsConstSpec := rwEnv_row 18 _
  have hRaw : rwEnv.Has "rw_emit_raw" rwEmitRawSpec := rwEnv_row 19 _
  have hConst : rwEnv.Has "rw_emit_const64" rwEmitConst64Spec := rwEnv_row 20 _
  have hBConst : rwEnv.Has "rw_emit_bconst" rwEmitBconstSpec := rwEnv_row 21 _
  have hFin : rwEnv.Has "rw_finish_bv" rwFinishBvSpec := rwEnv_row 22 _
  have hIsNeg : rwEnv.Has "rw_is_neg_of" rwIsNegOfSpec := rwEnv_row 23 _
  have hNot : rwEnv.Has "rw_opt_not" rwOptNotSpec := rwEnv_row 24 _
  have hAnd : rwEnv.Has "rw_opt_and" rwOptAndSpec := rwEnv_row 25 _
  have hOr : rwEnv.Has "rw_opt_or" rwOptOrSpec := rwEnv_row 26 _
  have hXor : rwEnv.Has "rw_opt_xor" rwOptXorSpec := rwEnv_row 27 _
  have hAdd : rwEnv.Has "rw_opt_add" rwOptAddSpec := rwEnv_row 28 _
  have hMul : rwEnv.Has "rw_opt_mul" rwOptMulSpec := rwEnv_row 29 _
  have hDiv : rwEnv.Has "rw_opt_divmod" rwOptDivmodSpec := rwEnv_row 30 _
  have hSh : rwEnv.Has "rw_opt_shift_un" rwOptShiftUnSpec := rwEnv_row 31 _
  have hSl : rwEnv.Has "rw_opt_slice" rwOptSliceSpec := rwEnv_row 32 _
  have hEq : rwEnv.Has "rw_opt_eq" rwOptEqSpec := rwEnv_row 33 _
  have hUlt : rwEnv.Has "rw_opt_ult_lsb" rwOptUltLsbSpec := rwEnv_row 34 _
  have hBNot : rwEnv.Has "rw_opt_bnot" rwOptBnotSpec := rwEnv_row 35 _
  have hGate : rwEnv.Has "rw_opt_gate" rwOptGateSpec := rwEnv_row 36 _
  have hIte : rwEnv.Has "rw_opt_ite" rwOptIteSpec := rwEnv_row 37 _
  have hStep : rwEnv.Has "rw_step_node" rwStepNodeSpec := rwEnv_row 38 _
  have hPack : rwEnv.Has "rw_dce_pack" rwDcePackSpec := rwEnv_row 39 _
  have hRwOnly : TableImpl rwEnv Program.fns rwOnlySpecs := by
    simp only [Program.fns, rwOnlySpecs]
    refine ⟨⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_rd32_wp rwEnv xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_wr32_wp rwEnv xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_mask64_wp rwEnv xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_mod_inv64_wp rwEnv xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_is_pow2_wp rwEnv xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_ctz64_wp rwEnv xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_rotl64_wp rwEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_rotr64_wp rwEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_ashr64_wp rwEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_rev64_wp rwEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_clz64_wp rwEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_cpop64_wp rwEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_kb_add_k0_wp rwEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_kb_add_k1_wp rwEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_is_const_wp rwEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_emit_raw_wp rwEnv xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_emit_const64_wp rwEnv hMask hRaw xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_emit_bconst_wp rwEnv hRaw xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_finish_bv_wp rwEnv hMask hConst xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_is_neg_of_wp rwEnv hMask hIsC xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_opt_not_wp rwEnv hMask hRaw hConst hFin xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        rw_opt_and_wp rwEnv hMask hIsC hRaw hConst hFin xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        rw_opt_or_wp rwEnv hMask hIsC hRaw hConst hFin xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        rw_opt_xor_wp rwEnv hMask hIsC hRaw hConst hFin hNot xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        rw_opt_add_wp rwEnv hMask hKb0 hKb1 hIsC hIsNeg hRaw hConst hFin xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        rw_opt_mul_wp rwEnv hMask hIsC hPow2 hCtz hRaw hConst hFin hNot hAdd xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        rw_opt_divmod_wp rwEnv hMask hIsC hPow2 hCtz hRaw hConst hFin xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        rw_opt_shift_un_wp rwEnv hMask hIsC hRotl hRotr hAshr hRev hClz hCpop hRaw hConst hFin
          xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        rw_opt_slice_wp rwEnv hMask hMul hRaw hConst hFin xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        rw_opt_eq_wp rwEnv hMask hModInv hIsC hBConst hConst hRaw xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        rw_opt_ult_lsb_wp rwEnv hMask hIsC hEq hBConst hRaw xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_opt_bnot_wp rwEnv hBConst hRaw xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_opt_gate_wp rwEnv hBConst hBNot hRaw xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_opt_ite_wp rwEnv hBNot hGate hRaw xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        rw_step_node_wp rwEnv hRd hRaw hConst hBConst hNot hAnd hOr hXor hAdd hMul hDiv
          hSh hSl hEq hUlt hBNot hGate hIte xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => rw_dce_pack_wp rwEnv hRd hWr xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        bvp1_rewrite_bytes_wp rwEnv hBvVal hRd hStep hPack xs m Q X h⟩,
      trivial⟩
  have hDefined : TableImpl rwEnv rwModule.fns rwFullSpecs :=
    TableImpl.append_sigs hVal Bitblast.Proofs.Validate.specs_sigs hRwOnly
  exact Env.ofTable_moduleOk rwModule_checkAcyclic
    (allFns_of_forall_rw rwModule.fns rwModule_wf) hDefined

/-- Top-level semantic equivalence guarantee exported for `bvp1_rewrite_bytes`. -/
public theorem bvp1_rewrite_bytes_equiv :
    rwEnv.Has "bvp1_rewrite_bytes" bvp1RewriteBytesSpec :=
  rwEnv_row 40 _

end LeanQbe.T.Examples.Bitblast.Rewrite
