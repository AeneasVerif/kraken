/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdCheckSdd
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdStepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ObbtDualRadius
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.DepthPsdInit`: Verified DepthPSD Init & SDD AM–GM WPs (`<= std3`)

FrameCalc V2 WP proofs for the initialization & SDD AM–GM certification half of
`bwen_l0_card_depth_psd.h`:
1. `l0c1_psd_extra_bytes_wp`: exact 8-byte-aligned extra workspace tail size.
2. `l0c1_psd_init_wp`: zero-initializes `BwenL0C1PsdState` and carves its 8 backing arrays from
   `bytes tail (l0c1PsdExtraBytes n p)`, establishing `L0C1PsdMem`, `L0C1PsdLayout`, and
   `PsdActiveInv`.
3. `l0c1_psd_check_sdd_wp`: re-exported from `DepthPsdCheckSdd` (1-pass outward-rounded SDD AM–GM
   residual verification establishing `sdd_psd_split_quad_ge`).
4. `l0c1_step_node_psd_wp`: verifies `OP_NODE_PSD` (tag 18), caching `y2_lo`, `col_norm_hi`,
   `xty_lo/hi`, parsing `B_diag` & lower-triangular `L`, certifying SDD AM–GM, and activating
   `PsdActiveInv` at `owner_sp = st->sp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdInit

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.RegionBytes
open FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdCheckSdd
  (d_true n_sub_succ_lt n_lt_succ_ne zext32_toNat array64_chunk_off array64_cons_off)
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdStepHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtDualRadius
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure & Region-Carving Helpers -/

private theorem bv64_align8_eq (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [bwenAlign8_bv_eq x hx, BitVec.toNat_ofNat]
  have hle : bwenAlign8 x.toNat < 2 ^ 64 := by unfold bwenAlign8; omega
  exact (Nat.mod_eq_of_lt hle).symm

private theorem bv64_toNat_512 : ((512 : BitVec 64)).toNat = 512 := rfl
private theorem bv64_toNat_144 : ((144 : BitVec 64)).toNat = 144 := rfl
private theorem bv64_toNat_2 : ((2 : BitVec 64)).toNat = 2 := rfl
private theorem bv64_144_align : (((144 : BitVec 64) + 7) &&& ~~~7) = 144 := by decide
private theorem bv64_151_align : ((151#64 : BitVec 64) &&& ~~~7#64) = 144#64 := by decide

private theorem mc_bv_toNat_eq (n p mc : BitVec 64)
    (hmc : mc.toNat = l0c1PsdMc n.toNat p.toNat) :
    mc = BitVec.ofNat 64 (l0c1PsdMc n.toNat p.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hle := l0c1PsdMc_le_max n.toNat p.toNat
  unfold l0c1MaxPsdM at hle
  rw [hmc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem psd_extra_bytes_bv_eq {mc : BitVec 64} {n p : Nat}
    (hmc : mc.toNat = l0c1PsdMc n p) (hge2 : 2 ≤ mc.toNat) :
    144#64 + ((mc * 4#64 + 7#64) &&& ~~~7#64) + mc * mc * 8#64 + 6#64 * mc * 8#64 =
      BitVec.ofNat 64 (l0c1PsdExtraBytes n p) := by
  have hmcLe : l0c1PsdMc n p ≤ 512 := l0c1PsdMc_le_max n p
  have hmc4 : (mc * 4#64).toNat = 4 * l0c1PsdMc n p := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hmc]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hal : ((mc * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (bwenAlign8 (4 * l0c1PsdMc n p)) := by
    rw [bv64_align8_eq (mc * 4#64) (by omega), hmc4]
  rw [hal]
  unfold l0c1PsdExtraBytes; dsimp only
  have hnotLt : ¬(l0c1PsdMc n p < 2) := by omega
  simp only [hnotLt, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  have hsq : l0c1PsdMc n p * l0c1PsdMc n p ≤ 512 * 512 := Nat.mul_le_mul hmcLe hmcLe
  have haLe : bwenAlign8 (4 * l0c1PsdMc n p) ≤ 4 * 512 + 7 := by unfold bwenAlign8; omega
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hmc,
    Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_mul_mod]

private theorem bytesOf_i8_map_ofNat : ∀ bs : List UInt8,
    bytesOf (t := i8) (bs.map fun b => BitVec.ofNat 8 b.toNat) = bs
  | [] => rfl
  | b :: tl => by
    simp only [List.map_cons, bytesOf, List.flatMap_cons]
    have ih := bytesOf_i8_map_ofNat tl
    simp only [bytesOf] at ih
    rw [ih]
    cases b with | ofBitVec bv =>
    have hti : (bv.toInt.take 8).toNat = bv.toNat := by
      have := bv.isLt
      simp only [Int.take, BitVec.toInt_eq_toNat_cond]; split <;> omega
    change Int.toBytes 1 (BitVec.ofNat 8 bv.toNat).toInt ++ tl = UInt8.ofBitVec bv :: tl
    simp only [Int.toBytes, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    apply congrArg UInt8.ofBitVec; apply BitVec.eq_of_toNat_eq
    simp [hti]

private theorem region_to_array_i8_frame {a : BitVec 64} {k : Nat} (hk : k ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a k ⋆ R) m) :
    ∃ xs : List (BitVec 8), xs.length = k ∧ (array (t := i8) a xs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, rfl, hd, h1, h2⟩
  rcases h1 with ⟨bs, hbsL, hbs⟩
  have h1' : array (t := i8) a (bs.map fun b => BitVec.ofNat 8 b.toNat) m1 := by
    have hArr : array (t := i8) a (bs.map fun b => BitVec.ofNat 8 b.toNat)
        ((bytesOf (t := i8) (bs.map fun b => BitVec.ofNat 8 b.toNat)).At a) :=
      array_bytes (t := i8) a _ (by rw [List.length_map]; change 1 * bs.length ≤ 2 ^ 64; omega)
    rw [bytesOf_i8_map_ofNat, ← hbs] at hArr
    exact hArr
  exact ⟨bs.map fun b => BitVec.ofNat 8 b.toNat, by rw [List.length_map, hbsL],
    sep_iff.mpr ⟨m1, m2, rfl, hd, h1', h2⟩⟩

private theorem carve_psd_region {tailPtr : BitVec 64} {n p : Nat} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hbsL : bs.length = l0c1PsdExtraBytes n p)
    (hm : (bytes tailPtr bs ⋆ R) m) :
    let mc := l0c1PsdMc n p
    ∃ (hdr0 : List (BitVec 64)) (pb0 : L0C1PsdBufs),
      hdr0.length = 18 ∧
      L0C1PsdBufsWf mc pb0 ∧
      (array64 tailPtr hdr0 ⋆
        (if 2 ≤ mc then
          let oCols := l0c1PsdStateBytes
          let oL := oCols + bwenAlign8 (4 * mc)
          let oLNorm := oL + mc * mc * 8
          let oRho := oLNorm + mc * 8
          let oRow := oRho + mc * 8
          let oXtyLo := oRow + mc * 8
          let oXtyHi := oXtyLo + mc * 8
          let oEta := oXtyHi + mc * 8
          array (t := i32) (tailPtr + BitVec.ofNat 64 oCols) pb0.colsUs ⋆
          array (t := i8) (tailPtr + BitVec.ofNat 64 oCols + BitVec.ofNat 64 (4 * mc))
            pb0.colsPadBs ⋆
          array64 (tailPtr + BitVec.ofNat 64 oL) pb0.lWs ⋆
          array64 (tailPtr + BitVec.ofNat 64 oLNorm) pb0.lNormHiWs ⋆
          array64 (tailPtr + BitVec.ofNat 64 oRho) pb0.rhoEffWs ⋆
          array64 (tailPtr + BitVec.ofNat 64 oRow) pb0.rowErrWs ⋆
          array64 (tailPtr + BitVec.ofNat 64 oXtyLo) pb0.xtyLoWs ⋆
          array64 (tailPtr + BitVec.ofNat 64 oXtyHi) pb0.xtyHiWs ⋆
          array64 (tailPtr + BitVec.ofNat 64 oEta) pb0.etaBufWs
         else emp) ⋆ R) m := by
  have hExLt : l0c1PsdExtraBytes n p < 2 ^ 24 := l0c1PsdExtraBytes_lt_2_24 n p
  have hmcLe : l0c1PsdMc n p ≤ 512 := l0c1PsdMc_le_max n p
  have hReg0 : (region tailPtr (l0c1PsdExtraBytes n p) ⋆ R) m :=
    sep_mono (fun _ h => hbsL ▸ bytes_to_region h) hm
  unfold l0c1PsdExtraBytes at hReg0 hExLt; dsimp only at hReg0 hExLt ⊢
  generalize l0c1PsdMc n p = mc at hReg0 hExLt hmcLe ⊢
  by_cases hlt2 : mc < 2
  · simp only [hlt2, ↓reduceIte] at hReg0 hExLt
    have hnotGe : ¬(2 ≤ mc) := by omega
    simp only [hnotGe, ↓reduceIte, sep_emp]
    obtain ⟨hdr0, h18, hArr⟩ := region_carve_array64_frame (cnt := 18) (rem := 144)
      (by decide) (by decide) hReg0
    rw [show (144 - 8 * 18 : Nat) = 0 by decide, region_zero, emp_sep] at hArr
    exact ⟨hdr0, ⟨[], [], [], [], [], [], [], [], []⟩, h18,
      by unfold L0C1PsdBufsWf; simp [hlt2], hArr⟩
  · simp only [hlt2, ↓reduceIte] at hReg0 hExLt
    have hge2 : 2 ≤ mc := by omega
    simp only [hge2, ↓reduceIte]
    have hAlGe : 4 * mc ≤ bwenAlign8 (4 * mc) := by
      unfold bwenAlign8
      have h1 := Nat.div_add_mod (4 * mc + 7) 8
      have h2 : (4 * mc + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      rw [Nat.mul_comm] at h1; omega
    have hFit : ∀ k, k ≤ 144 + bwenAlign8 (4 * mc) + mc * mc * 8 + 6 * mc * 8 → k ≤ 2 ^ 64 :=
      fun _ hk => Nat.le_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hk hExLt) (by decide))
    let tot := 144 + bwenAlign8 (4 * mc) + mc * mc * 8 + 6 * mc * 8
    have hAdd : ∀ x y : Nat, tailPtr + BitVec.ofNat 64 x + BitVec.ofNat 64 y =
        tailPtr + BitVec.ofNat 64 (x + y) := fun x y => by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    obtain ⟨hdr0, h18, hm1⟩ := region_carve_array64_frame (cnt := 18) (rem := tot)
      (by omega) (hFit _ (Nat.le_refl _)) hReg0
    obtain ⟨cols0, hColsL, hm2⟩ := region_carve_array32_frame (cnt := mc)
      (rem := tot - 8 * 18) (by omega) (hFit _ (by omega)) hm1
    have hPadOff : tailPtr + BitVec.ofNat 64 (8 * 18) + BitVec.ofNat 64 (4 * mc) =
        tailPtr + BitVec.ofNat 64 l0c1PsdStateBytes + BitVec.ofNat 64 (4 * mc) := rfl
    let padLen := bwenAlign8 (4 * mc) - 4 * mc
    have hSplitPad : region (tailPtr + BitVec.ofNat 64 (8 * 18) + BitVec.ofNat 64 (4 * mc))
          (tot - 8 * 18 - 4 * mc) =
        (region (tailPtr + BitVec.ofNat 64 (8 * 18) + BitVec.ofNat 64 (4 * mc)) padLen ⋆
         region (tailPtr + BitVec.ofNat 64 (l0c1PsdStateBytes + bwenAlign8 (4 * mc)))
           (mc * mc * 8 + 6 * mc * 8)) := by
      rw [region_split_eq (n1 := padLen) (n2 := mc * mc * 8 + 6 * mc * 8)
        (by dsimp only [padLen, tot]; omega) (hFit _ (by omega))]
      congr 1; congr 1
      rw [hAdd, hAdd]; congr 1
      dsimp only [padLen, l0c1PsdStateBytes]
      rw [show 8 * 18 + 4 * mc + (bwenAlign8 (4 * mc) - 4 * mc) =
        144 + bwenAlign8 (4 * mc) by omega]
    rw [hSplitPad, sep_assoc] at hm2
    obtain ⟨pad0, hPadL, hm3⟩ := region_to_array_i8_frame (k := padLen)
      (hFit _ (by dsimp only [padLen]; omega)) hm2
    have hm3' : (region (tailPtr + BitVec.ofNat 64 (l0c1PsdStateBytes + bwenAlign8 (4 * mc)))
        (mc * mc * 8 + 6 * mc * 8) ⋆
        (array (t := i8) (tailPtr + BitVec.ofNat 64 (8 * 18) + BitVec.ofNat 64 (4 * mc)) pad0 ⋆
          (array (t := i32) (tailPtr + BitVec.ofNat 64 (8 * 18)) cols0 ⋆
            (array64 tailPtr hdr0 ⋆ R)))) m := by
      fperm hm3
    obtain ⟨l0, hLL, hm4⟩ := region_carve_array64_frame (cnt := mc * mc)
      (rem := mc * mc * 8 + 6 * mc * 8) (by omega) (hFit _ (by omega)) hm3'
    rw [hAdd, show 8 * (mc * mc) = mc * mc * 8 by omega,
      show mc * mc * 8 + 6 * mc * 8 - mc * mc * 8 = 6 * mc * 8 by omega] at hm4
    obtain ⟨ln0, hLNL, hm5⟩ := region_carve_array64_frame (cnt := mc)
      (rem := 6 * mc * 8) (by omega) (hFit _ (by omega)) hm4
    rw [hAdd, show 8 * mc = mc * 8 by omega, show 6 * mc * 8 - mc * 8 = 5 * mc * 8 by omega] at hm5
    obtain ⟨rho0, hRhoL, hm6⟩ := region_carve_array64_frame (cnt := mc)
      (rem := 5 * mc * 8) (by omega) (hFit _ (by omega)) hm5
    rw [hAdd, show 8 * mc = mc * 8 by omega, show 5 * mc * 8 - mc * 8 = 4 * mc * 8 by omega] at hm6
    obtain ⟨row0, hRowL, hm7⟩ := region_carve_array64_frame (cnt := mc)
      (rem := 4 * mc * 8) (by omega) (hFit _ (by omega)) hm6
    rw [hAdd, show 8 * mc = mc * 8 by omega, show 4 * mc * 8 - mc * 8 = 3 * mc * 8 by omega] at hm7
    obtain ⟨xlo0, hXLoL, hm8⟩ := region_carve_array64_frame (cnt := mc)
      (rem := 3 * mc * 8) (by omega) (hFit _ (by omega)) hm7
    rw [hAdd, show 8 * mc = mc * 8 by omega, show 3 * mc * 8 - mc * 8 = 2 * mc * 8 by omega] at hm8
    obtain ⟨xhi0, hXHiL, hm9⟩ := region_carve_array64_frame (cnt := mc)
      (rem := 2 * mc * 8) (by omega) (hFit _ (by omega)) hm8
    rw [hAdd, show 8 * mc = mc * 8 by omega, show 2 * mc * 8 - mc * 8 = mc * 8 by omega] at hm9
    obtain ⟨eta0, hEtaL, hm10⟩ := region_carve_array64_frame (cnt := mc)
      (rem := mc * 8) (by omega) (hFit _ (by omega)) hm9
    rw [show mc * 8 - 8 * mc = 0 by omega, region_zero, emp_sep] at hm10
    refine ⟨hdr0, ⟨cols0, pad0, l0, ln0, rho0, row0, xlo0, xhi0, eta0⟩, h18,
      by unfold L0C1PsdBufsWf; simp only [hlt2, ↓reduceIte]
         exact ⟨hColsL, hPadL, hLL, hLNL, hRhoL, hRowL, hXLoL, hXHiL, hEtaL⟩, ?_⟩
    change (array64 tailPtr hdr0 ⋆
      (array (t := i32) (tailPtr + BitVec.ofNat 64 (8 * 18)) cols0 ⋆
       array (t := i8) (tailPtr + BitVec.ofNat 64 (8 * 18) + BitVec.ofNat 64 (4 * mc)) pad0 ⋆
       array64 (tailPtr + BitVec.ofNat 64 (l0c1PsdStateBytes + bwenAlign8 (4 * mc))) l0 ⋆
       array64 (tailPtr + BitVec.ofNat 64
          (l0c1PsdStateBytes + bwenAlign8 (4 * mc) + mc * mc * 8)) ln0 ⋆
       array64 (tailPtr + BitVec.ofNat 64
          (l0c1PsdStateBytes + bwenAlign8 (4 * mc) + mc * mc * 8 + mc * 8)) rho0 ⋆
       array64 (tailPtr + BitVec.ofNat 64
          (l0c1PsdStateBytes + bwenAlign8 (4 * mc) + mc * mc * 8 + mc * 8 + mc * 8)) row0 ⋆
       array64 (tailPtr + BitVec.ofNat 64
          (l0c1PsdStateBytes + bwenAlign8 (4 * mc) + mc * mc * 8 +
            mc * 8 + mc * 8 + mc * 8)) xlo0 ⋆
       array64 (tailPtr + BitVec.ofNat 64
          (l0c1PsdStateBytes + bwenAlign8 (4 * mc) + mc * mc * 8 +
            mc * 8 + mc * 8 + mc * 8 + mc * 8)) xhi0 ⋆
       array64 (tailPtr + BitVec.ofNat 64
          (l0c1PsdStateBytes + bwenAlign8 (4 * mc) + mc * mc * 8 +
            mc * 8 + mc * 8 + mc * 8 + mc * 8 + mc * 8)) eta0) ⋆
      R) m
    fperm hm10

/-! ## 2. `l0c1_psd_extra_bytes_wp` & `l0c1_psd_init_wp` -/

public section

theorem l0c1_psd_extra_bytes_wp (Γ : Env) :
    ∀ xs m Q X, l0c1PsdExtraBytesSpec xs m Q X →
      Func.wp Γ l0c1_psd_extra_bytes_body xs m Q X := by
  rintro ⟨n, p, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp l0c1_psd_extra_bytes_body
  dsimp only [l0c1PsdExtraBytesSpec] at hQ
  have h512 := bv64_toNat_512; have h144 := bv64_144_align; have h2 := bv64_toNat_2
  let mem0 := mem
  have hQ0 : Q (BitVec.ofNat 64 (l0c1PsdExtraBytes n.toNat p.toNat), ()) mem0 := hQ
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64])
        (fun (mc1, ()) m1 => m1 = mem0 ∧ mc1.toNat = min n.toNat l0c1MaxPsdM)
        (fun _ (mc1, ()) m1 ⟨hm1, hmc1⟩ => by
          subst hm1
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [i64])
                (fun (mc2, ()) m2 => m2 = mem0 ∧ mc2.toNat = l0c1PsdMc n.toNat p.toNat)
                (fun _ (mc2, ()) m2 ⟨hm2, hmc2⟩ => by
                  subst hm2
                  sym =>
                    fsteps
                    · tactic =>
                        have hlt : l0c1PsdMc n.toNat p.toNat < 2 := by omega
                        have hEx : l0c1PsdExtraBytes n.toNat p.toNat = 144 := by
                          unfold l0c1PsdExtraBytes; simp [hlt]
                        rw [hEx] at hQ0
                        rwa [h144]
                    · tactic =>
                        have hge : 2 ≤ mc2.toNat := by omega
                        have hEx := psd_extra_bytes_bv_eq hmc2 hge
                        rw [h144]
                        exact hEx.symm ▸ hQ0)
                (fun J2 hJ2 => by
                  sym =>
                    fsteps
                    · tactic => exact ⟨rfl, by unfold l0c1PsdMc; omega⟩
                    · tactic => exact ⟨rfl, by unfold l0c1PsdMc; omega⟩))
        (fun J1 hJ1 => by
          sym =>
            fsteps
            · tactic => exact ⟨rfl, by unfold l0c1MaxPsdM; omega⟩
            · tactic => exact ⟨rfl, by unfold l0c1MaxPsdM; omega⟩)

theorem l0c1_psd_init_wp (Γ : Env) :
    ∀ xs m Q X, l0c1PsdInitSpec xs m Q X →
      Func.wp Γ l0c1_psd_init_body xs m Q X := by
  rintro ⟨tailPtr, nBV, pBV, ⟨⟩⟩ mem Q X ⟨bs, R, hm0, hbsL, hQ⟩
  unfold Func.wp l0c1_psd_init_body
  obtain ⟨hdr0, pb0, h18, hpbWf, hmCarved⟩ := carve_psd_region hbsL hm0
  rcases hdr0 with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨w13,
    _ | ⟨w14, _ | ⟨w15, _ | ⟨w16, _ | ⟨w17, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at h18; done)
  let Rback : Mem 64 → Prop :=
    Shield ((if 2 ≤ l0c1PsdMc nBV.toNat pBV.toNat then
      let mc := l0c1PsdMc nBV.toNat pBV.toNat
      let oCols := l0c1PsdStateBytes
      let oL := oCols + bwenAlign8 (4 * mc)
      let oLNorm := oL + mc * mc * 8
      let oRho := oLNorm + mc * 8
      let oRow := oRho + mc * 8
      let oXtyLo := oRow + mc * 8
      let oXtyHi := oXtyLo + mc * 8
      let oEta := oXtyHi + mc * 8
      array (t := i32) (tailPtr + BitVec.ofNat 64 oCols) pb0.colsUs ⋆
      array (t := i8) (tailPtr + BitVec.ofNat 64 oCols + BitVec.ofNat 64 (4 * mc)) pb0.colsPadBs ⋆
      array64 (tailPtr + BitVec.ofNat 64 oL) pb0.lWs ⋆
      array64 (tailPtr + BitVec.ofNat 64 oLNorm) pb0.lNormHiWs ⋆
      array64 (tailPtr + BitVec.ofNat 64 oRho) pb0.rhoEffWs ⋆
      array64 (tailPtr + BitVec.ofNat 64 oRow) pb0.rowErrWs ⋆
      array64 (tailPtr + BitVec.ofNat 64 oXtyLo) pb0.xtyLoWs ⋆
      array64 (tailPtr + BitVec.ofNat 64 oXtyHi) pb0.xtyHiWs ⋆
      array64 (tailPtr + BitVec.ofNat 64 oEta) pb0.etaBufWs
     else emp) ⋆ R)
  have hmStart : (array64 tailPtr [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
      w14, w15, w16, w17] ⋆ Rback) mem := by
    dsimp only [Rback]; unfold Shield; fperm hmCarved
  clear hm0 hmCarved
  have h512 := bv64_toNat_512; have h144 := bv64_144_align; have h2 := bv64_toNat_2
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64])
        (fun (mc1, ()) m1 =>
          (array64 tailPtr [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
            0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ⋆ Rback) m1 ∧
          mc1.toNat = min nBV.toNat l0c1MaxPsdM)
        (fun _ (mc1, ()) m1 ⟨hm1, hmc1⟩ => by
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [i64])
                (fun (mc2, ()) m2 =>
                  (array64 tailPtr [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
                    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ⋆ Rback) m2 ∧
                  mc2.toNat = l0c1PsdMc nBV.toNat pBV.toNat)
                (fun _ (mc2, ()) m2 ⟨hm2, hmc2⟩ => by
                  sym =>
                    fsteps
                    · tactic =>
                        have hge2 : 2 ≤ l0c1PsdMc nBV.toNat pBV.toNat := by omega
                        have hnotLt : ¬(l0c1PsdMc nBV.toNat pBV.toNat < 2) := by omega
                        have hmcLe : l0c1PsdMc nBV.toNat pBV.toNat ≤ 512 :=
                          l0c1PsdMc_le_max nBV.toNat pBV.toNat
                        let mc := l0c1PsdMc nBV.toNat pBV.toNat
                        let oCols := l0c1PsdStateBytes
                        let oL := oCols + bwenAlign8 (4 * mc)
                        let oLNorm := oL + mc * mc * 8
                        let oRho := oLNorm + mc * 8
                        let oRow := oRho + mc * 8
                        let oXtyLo := oRow + mc * 8
                        let oXtyHi := oXtyLo + mc * 8
                        let oEta := oXtyHi + mc * 8
                        have hmcEq : mc2 = BitVec.ofNat 64 mc := mc_bv_toNat_eq nBV pBV mc2 hmc2
                        have hmc4 : (mc2 * 4#64).toNat = 4 * mc := by
                          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hmc2]
                          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                        have hal4 : ((mc2 * 4#64 + 7#64) &&& ~~~7#64) =
                            BitVec.ofNat 64 (bwenAlign8 (4 * mc)) := by
                          rw [bv64_align8_eq (mc2 * 4#64) (by omega), hmc4]
                        have hsq : mc * mc ≤ 512 * 512 := Nat.mul_le_mul hmcLe hmcLe
                        have h8m : 8 % 2 ^ 64 = 8 := rfl
                        have hmcSq8 : mc2 * mc2 * 8#64 = BitVec.ofNat 64 (mc * mc * 8) := by
                          apply BitVec.eq_of_toNat_eq
                          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hmc2, h8m,
                            Nat.mod_mul_mod]
                          rfl
                        have hmc8 : mc2 * 8#64 = BitVec.ofNat 64 (mc * 8) := by
                          apply BitVec.eq_of_toNat_eq
                          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hmc2, h8m]
                          rfl
                        have hOfAdd : ∀ x y : Nat,
                            BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) :=
                          fun x y => by
                            apply BitVec.eq_of_toNat_eq
                            simp [BitVec.toNat_add, BitVec.toNat_ofNat]
                        let ps1 : BwenL0C1PsdStateStruct :=
                          ⟨tailPtr + BitVec.ofNat 64 oCols,
                           tailPtr + BitVec.ofNat 64 oL,
                           tailPtr + BitVec.ofNat 64 oLNorm,
                           tailPtr + BitVec.ofNat 64 oRho,
                           tailPtr + BitVec.ofNat 64 oRow,
                           tailPtr + BitVec.ofNat 64 oXtyLo,
                           tailPtr + BitVec.ofNat 64 oXtyHi,
                           tailPtr + BitVec.ofNat 64 oEta,
                           BitVec.ofNat 64 mc,
                           0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
                        have hm1Cap : ps1.mCap.toNat = mc := by
                          dsimp only [ps1]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        have h151 := bv64_151_align
                        have hArrEq :
                            [tailPtr + (151#64 &&& ~~~7#64),
                             tailPtr + ((151#64 &&& ~~~7#64) + ((mc2 * 4#64 + 7#64) &&& ~~~7#64)),
                             tailPtr + ((151#64 &&& ~~~7#64) +
                               ((mc2 * 4#64 + 7#64) &&& ~~~7#64) + mc2 * mc2 * 8#64),
                             tailPtr + ((151#64 &&& ~~~7#64) +
                               ((mc2 * 4#64 + 7#64) &&& ~~~7#64) + mc2 * mc2 * 8#64 +
                               mc2 * 8#64),
                             tailPtr + ((151#64 &&& ~~~7#64) +
                               ((mc2 * 4#64 + 7#64) &&& ~~~7#64) + mc2 * mc2 * 8#64 +
                               mc2 * 8#64 + mc2 * 8#64),
                             tailPtr + ((151#64 &&& ~~~7#64) +
                               ((mc2 * 4#64 + 7#64) &&& ~~~7#64) + mc2 * mc2 * 8#64 +
                               mc2 * 8#64 + mc2 * 8#64 + mc2 * 8#64),
                             tailPtr + ((151#64 &&& ~~~7#64) +
                               ((mc2 * 4#64 + 7#64) &&& ~~~7#64) + mc2 * mc2 * 8#64 +
                               mc2 * 8#64 + mc2 * 8#64 + mc2 * 8#64 + mc2 * 8#64),
                             tailPtr + ((151#64 &&& ~~~7#64) +
                               ((mc2 * 4#64 + 7#64) &&& ~~~7#64) + mc2 * mc2 * 8#64 +
                               mc2 * 8#64 + mc2 * 8#64 + mc2 * 8#64 + mc2 * 8#64 + mc2 * 8#64),
                             mc2, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
                             0#64] = ps1.toWords := by
                          rw [h151, hal4, hmcSq8, hmc8, hmcEq]
                          change [tailPtr + BitVec.ofNat 64 144,
                            tailPtr + (BitVec.ofNat 64 144 + BitVec.ofNat 64 (bwenAlign8 (4 * mc))),
                            tailPtr + (BitVec.ofNat 64 144 +
                              BitVec.ofNat 64 (bwenAlign8 (4 * mc)) +
                              BitVec.ofNat 64 (mc * mc * 8)),
                            tailPtr + (BitVec.ofNat 64 144 +
                              BitVec.ofNat 64 (bwenAlign8 (4 * mc)) +
                              BitVec.ofNat 64 (mc * mc * 8) + BitVec.ofNat 64 (mc * 8)),
                            tailPtr + (BitVec.ofNat 64 144 +
                              BitVec.ofNat 64 (bwenAlign8 (4 * mc)) +
                              BitVec.ofNat 64 (mc * mc * 8) + BitVec.ofNat 64 (mc * 8) +
                              BitVec.ofNat 64 (mc * 8)),
                            tailPtr + (BitVec.ofNat 64 144 +
                              BitVec.ofNat 64 (bwenAlign8 (4 * mc)) +
                              BitVec.ofNat 64 (mc * mc * 8) + BitVec.ofNat 64 (mc * 8) +
                              BitVec.ofNat 64 (mc * 8) + BitVec.ofNat 64 (mc * 8)),
                            tailPtr + (BitVec.ofNat 64 144 +
                              BitVec.ofNat 64 (bwenAlign8 (4 * mc)) +
                              BitVec.ofNat 64 (mc * mc * 8) + BitVec.ofNat 64 (mc * 8) +
                              BitVec.ofNat 64 (mc * 8) + BitVec.ofNat 64 (mc * 8) +
                              BitVec.ofNat 64 (mc * 8)),
                            tailPtr + (BitVec.ofNat 64 144 +
                              BitVec.ofNat 64 (bwenAlign8 (4 * mc)) +
                              BitVec.ofNat 64 (mc * mc * 8) + BitVec.ofNat 64 (mc * 8) +
                              BitVec.ofNat 64 (mc * 8) + BitVec.ofNat 64 (mc * 8) +
                              BitVec.ofNat 64 (mc * 8) + BitVec.ofNat 64 (mc * 8)),
                            BitVec.ofNat 64 mc, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
                            0#64, 0#64, 0#64] = _
                          simp only [hOfAdd]; rfl
                        have hLay : L0C1PsdLayout tailPtr nBV.toNat pBV.toNat ps1 := by
                          unfold L0C1PsdLayout; dsimp only; simp only [hnotLt, ↓reduceIte]
                          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                        have hcur : ∀ mF, (array64 tailPtr ps1.toWords ⋆ Rback) mF →
                            (L0C1PsdMem tailPtr ps1 pb0 ⋆ R) mF := by
                          intro mF hF
                          dsimp only [Rback] at hF; unfold Shield at hF
                          simp only [hge2, ↓reduceIte] at hF
                          unfold L0C1PsdMem BwenL0C1PsdStateMem
                          have hge2' : 2 ≤ mc := hge2
                          rw [hm1Cap]; simp only [hge2', ↓reduceIte]
                          dsimp only [ps1]; fperm hF
                        exact hQ ps1 pb0 _ (hcur _ (by rw [← hArrEq]; assumption)) hLay hpbWf
                          (hm1Cap ▸ hpbWf) (hm1Cap ▸ Nat.le_refl _) rfl rfl
                          (fun _ _ => psdActiveInv_of_inactive (fun h => absurd rfl h) rfl)
                    · tactic =>
                        let ps0 : BwenL0C1PsdStateStruct :=
                          ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
                           0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
                        have hlt : l0c1PsdMc nBV.toNat pBV.toNat < 2 := by omega
                        have hnotGe : ¬(2 ≤ l0c1PsdMc nBV.toNat pBV.toNat) := by omega
                        have hMem : (L0C1PsdMem tailPtr ps0 pb0 ⋆ R) m2 := by
                          dsimp only [Rback] at hm2; unfold Shield at hm2
                          simp only [hnotGe, ↓reduceIte, emp_sep] at hm2
                          unfold L0C1PsdMem BwenL0C1PsdStateMem BwenL0C1PsdStateStruct.toWords
                          simp only [ps0, BitVec.toNat_ofNat, show ¬(2 ≤ 0 % 2 ^ 64) by decide,
                            ↓reduceIte, sep_emp]
                          exact hm2
                        have hLay : L0C1PsdLayout tailPtr nBV.toNat pBV.toNat ps0 := by
                          unfold L0C1PsdLayout; dsimp only; simp [hlt, ps0]
                        have hWf0 : L0C1PsdBufsWf ps0.mCap.toNat pb0 := by
                          unfold L0C1PsdBufsWf at hpbWf ⊢
                          simp only [hlt, ↓reduceIte] at hpbWf
                          simp only [ps0, BitVec.toNat_ofNat, show 0 % 2 ^ 64 < 2 by decide,
                            ↓reduceIte]
                          exact hpbWf
                        exact hQ ps0 pb0 m2 hMem hLay hpbWf hWf0 (Nat.zero_le _) rfl rfl
                          (fun _ _ => psdActiveInv_of_inactive (fun h => absurd rfl h) rfl))
                (fun J2 hJ2 => by
                  sym =>
                    fsteps
                    · tactic => exact ⟨by fperm, by unfold l0c1PsdMc; omega⟩
                    · tactic => exact ⟨by fperm, by unfold l0c1PsdMc; omega⟩))
        (fun J1 hJ1 => by
          sym =>
            fsteps
            · tactic => exact ⟨by fperm, by unfold l0c1MaxPsdM; omega⟩
            · tactic => exact ⟨by fperm, by unfold l0c1MaxPsdM; omega⟩)

end

/-! ## 3. Re-export of `l0c1_psd_check_sdd_wp` -/

public theorem l0c1_psd_check_sdd_wp {Γ : Env}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec) :
    ∀ xs m Q X, l0c1PsdCheckSddSpec xs m Q X →
      Func.wp Γ l0c1_psd_check_sdd_body xs m Q X :=
  DepthPsdCheckSdd.l0c1_psd_check_sdd_wp hAddLo hAddHi hSubLo hSubHi hMulHi hDotNorm

/-! ## 4. `OP_NODE_PSD` Subspace Setup & SDD Certification (`l0c1_step_node_psd_wp`) -/

/-! ### Phase 3: Cache `col_norm_hi`, `xty_lo/hi`, `B_diag`, `row_err = 0` -/

private theorem step_psd_cache_dot_eq {P : UnifiedProb} {ps : BwenL0C1ProbStruct}
    {pb : L0C1ProbBufs} {colF : Fin P.p} (hVal : ValidatedL0C1Prob ps pb P)
    (hxyFin : ∀ i : Fin ps.n.toNat,
      f64IsFinite (((pb.xWs.drop (colF.val * P.n)).take P.n).getD i.val 0#64) = true ∧
      f64IsFinite (pb.yWs.getD i.val 0#64) = true) :
    dot (fun i : Fin ps.n.toNat =>
        f64ValRat (((pb.xWs.drop (colF.val * P.n)).take P.n).getD i.val 0#64))
      (fun i : Fin ps.n.toNat => f64ValRat (pb.yWs.getD i.val 0#64)) =
      dot (P.col colF) P.y := by
  have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
      dot (fun i : Fin n' =>
          f64ValRat (((pb.xWs.drop (colF.val * P.n)).take P.n).getD i.val 0#64))
        (fun i : Fin n' => f64ValRat (pb.yWs.getD i.val 0#64)) =
      dot (P.col colF) P.y := by
    intro n' hnE; subst hnE; unfold dot UnifiedProb.col
    refine finSum_congr fun i => ?_
    have hxFi : f64IsFinite (pb.xWs.getD (colF.val * P.n + i.val) 0#64) = true := by
      have h := (hxyFin ⟨i.val, hVal.hn.symm ▸ i.isLt⟩).1
      rw [col_take_getD i.isLt] at h; exact h
    dsimp only; rw [col_take_getD i.isLt, hVal.hxVal i colF hxFi, (hVal.hyFin i).2]
  exact hfn ps.n.toNat hVal.hn

private theorem step_psd_cache_col_norm_ok {P : UnifiedProb} {ps : BwenL0C1ProbStruct}
    {pb : L0C1ProbBufs} {mN aN : Nat} {colF : Fin P.p}
    {colsUs : List (BitVec 32)} {cnHi : List (BitVec 64)} {cnOk : List (BitVec 8)}
    {cn2Hi cnHiNew : BitVec 64}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hcnHiL : cnHi.length = P.p) (hcnOkL : cnOk.length = bwenAlign8 P.p)
    (hCnA : ColNormCacheOk P pb cnHi cnOk)
    (hxColFin : ∀ i : Fin ps.n.toNat,
      f64IsFinite (((pb.xWs.drop (colF.val * P.n)).take P.n).getD i.val 0#64) = true)
    (hcn2HiGe : normSq (fun i : Fin ps.n.toNat =>
      f64ValRat (((pb.xWs.drop (colF.val * P.n)).take P.n).getD i.val 0#64)) ≤ f64ValRat cn2Hi)
    (hcnF : f64IsFinite cnHiNew = true) (hcnNN : 0 ≤ f64ValRat cnHiNew)
    (hcnSq : f64ValRat cn2Hi ≤ ratSq (f64ValRat cnHiNew))
    (hPrevOk : ∀ k : Fin mN, k.val < aN → cnOk.getD (colsUs.getD k.val 0#32).toNat 0#8 ≠ 0#8) :
    ColNormCacheOk P pb (cnHi.set colF.val cnHiNew) (cnOk.set colF.val 1#8) ∧
    (cnOk.set colF.val 1#8).getD colF.val 0#8 ≠ 0#8 ∧
    (∀ k : Fin mN, k.val < aN →
      (cnOk.set colF.val 1#8).getD (colsUs.getD k.val 0#32).toNat 0#8 ≠ 0#8) := by
  have hStrGeP : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have hxAllFin : ∀ i : Fin P.n,
      f64IsFinite (pb.xWs.getD (colF.val * P.n + i.val) 0#64) = true := by
    intro i; have h := hxColFin ⟨i.val, hVal.hn.symm ▸ i.isLt⟩
    rw [col_take_getD i.isLt] at h; exact h
  have hColEq : normSq (fun i : Fin ps.n.toNat =>
      f64ValRat (((pb.xWs.drop (colF.val * P.n)).take P.n).getD i.val 0#64)) =
      normSq (P.col colF) := by
    unfold normSq UnifiedProb.col
    have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
        finSum (fun i : Fin n' =>
          ratSq (f64ValRat (((pb.xWs.drop (colF.val * P.n)).take P.n).getD i.val 0#64))) =
        finSum (fun i : Fin P.n => ratSq (P.X i colF)) := by
      intro n' hnE; subst hnE; refine finSum_congr fun i => ?_
      rw [col_take_getD i.isLt, hVal.hxVal i colF (hxAllFin i)]
    exact hfn ps.n.toNat hVal.hn
  rw [hColEq] at hcn2HiGe
  have hColNorm : normSq (P.col colF) ≤ ratSq (f64ValRat cnHiNew) :=
    Rat.le_trans hcn2HiGe hcnSq
  have hcolLtOk : colF.val < cnOk.length := hcnOkL.symm ▸ Nat.lt_of_lt_of_le colF.isLt hStrGeP
  have hcolLtHi : colF.val < cnHi.length := hcnHiL.symm ▸ colF.isLt
  refine ⟨?_, ?_, ?_⟩
  · intro j hjOk
    rw [list_set_getD_eq _ _ _ _ _ hcolLtOk] at hjOk
    rw [list_set_getD_eq _ _ _ _ _ hcolLtHi]
    by_cases hjc : j.val = colF.val
    · have hjf : j = colF := Fin.ext hjc; subst hjf
      simp only [↓reduceIte]; exact ⟨hcnF, hcnNN, hxAllFin, hColNorm⟩
    · simp only [hjc, ↓reduceIte] at hjOk ⊢; exact hCnA j hjOk
  · rw [list_set_getD_eq _ _ _ _ _ hcolLtOk, ite_eq_left rfl]; decide
  · intro k hk
    rw [list_set_getD_eq _ _ _ _ _ hcolLtOk]
    by_cases hkc : (colsUs.getD k.val 0#32).toNat = colF.val
    · simp only [hkc, ↓reduceIte]; decide
    · simp only [hkc, ↓reduceIte]; exact hPrevOk k hk

private theorem step_psd_cache_step_done {P : UnifiedProb} {mN aN : Nat}
    {colsUs : List (BitVec 32)} {rhoW rowW xloW xhiW : List (BitVec 64)} {cnOkC : List (BitVec 8)}
    {xyLo xyHi bdW : BitVec 64}
    (hColsLt : ∀ a : Fin mN, (colsUs.getD a.val 0#32).toNat < P.p)
    (haLt : aN < mN)
    (haRho : aN < rhoW.length) (haRow : aN < rowW.length)
    (haXLo : aN < xloW.length) (haXHi : aN < xhiW.length)
    (hOkColC : cnOkC.getD (colsUs.getD aN 0#32).toNat 0#8 ≠ 0#8)
    (hxyLoF : f64IsFinite xyLo = true) (hxyHiF : f64IsFinite xyHi = true)
    (hxyLoLe : f64ValRat xyLo ≤
      dot (P.col ⟨(colsUs.getD aN 0#32).toNat, hColsLt ⟨aN, haLt⟩⟩) P.y)
    (hxyHiGe : dot (P.col ⟨(colsUs.getD aN 0#32).toNat, hColsLt ⟨aN, haLt⟩⟩) P.y ≤
      f64ValRat xyHi)
    (hbdF : f64IsFinite bdW = true)
    (hOkPrevC : ∀ k : Fin mN, k.val < aN → cnOkC.getD (colsUs.getD k.val 0#32).toNat 0#8 ≠ 0#8)
    (hDoneA : ∀ k : Fin mN, k.val < aN →
      f64IsFinite (xloW.getD k.val 0#64) = true ∧ f64IsFinite (xhiW.getD k.val 0#64) = true ∧
      f64ValRat (xloW.getD k.val 0#64) ≤
        dot (P.col ⟨(colsUs.getD k.val 0#32).toNat, hColsLt k⟩) P.y ∧
      dot (P.col ⟨(colsUs.getD k.val 0#32).toNat, hColsLt k⟩) P.y ≤
        f64ValRat (xhiW.getD k.val 0#64) ∧
      f64IsFinite (rhoW.getD k.val 0#64) = true ∧ f64IsFinite (rowW.getD k.val 0#64) = true ∧
      f64ValRat (rowW.getD k.val 0#64) = 0) :
    ∀ k : Fin mN, k.val < aN + 1 →
      cnOkC.getD (colsUs.getD k.val 0#32).toNat 0#8 ≠ 0#8 ∧
      f64IsFinite ((xloW.set aN xyLo).getD k.val 0#64) = true ∧
      f64IsFinite ((xhiW.set aN xyHi).getD k.val 0#64) = true ∧
      f64ValRat ((xloW.set aN xyLo).getD k.val 0#64) ≤
        dot (P.col ⟨(colsUs.getD k.val 0#32).toNat, hColsLt k⟩) P.y ∧
      dot (P.col ⟨(colsUs.getD k.val 0#32).toNat, hColsLt k⟩) P.y ≤
        f64ValRat ((xhiW.set aN xyHi).getD k.val 0#64) ∧
      f64IsFinite ((rhoW.set aN bdW).getD k.val 0#64) = true ∧
      f64IsFinite ((rowW.set aN 0#64).getD k.val 0#64) = true ∧
      f64ValRat ((rowW.set aN 0#64).getD k.val 0#64) = 0 := by
  intro k hk
  rw [list_set_getD_eq _ _ _ _ _ haXLo, list_set_getD_eq _ _ _ _ _ haXHi,
    list_set_getD_eq _ _ _ _ _ haRho, list_set_getD_eq _ _ _ _ _ haRow]
  by_cases hka : k.val = aN
  · have hkf : k = ⟨aN, haLt⟩ := Fin.ext hka; subst hkf
    simp only [↓reduceIte]
    exact ⟨hOkColC, hxyLoF, hxyHiF, hxyLoLe, hxyHiGe, hbdF, f64IsFinite_zero, f64ValRat_zero⟩
  · simp only [hka, ↓reduceIte]
    exact ⟨hOkPrevC k (n_lt_succ_ne hk hka), hDoneA k (n_lt_succ_ne hk hka)⟩

private theorem step_psd_cache_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hCheckSdd : Γ.Has "l0c1_psd_check_sdd" l0c1PsdCheckSddSpec)
    {probPtr certWPtr clenW stPtr psdPtr mBV tlo0 thi0 y2Ok1 y2Lo1 : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {psd0 : BwenL0C1PsdStateStruct} {psdb0 : L0C1PsdBufs}
    {colsUs : List (BitVec 32)} {R Pcert : Mem 64 → Prop} {m0 : Mem 64}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hFlag : l0c1HasNodePsd st0.flags = true) (hPsdNe : psdPtr ≠ 0#64)
    (hSpPos : 0 < st0.sp.toNat) (hTc0 : st0.tileCnt = 0#64)
    (hCsN : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCn0 : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hmCapLe : psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p)
    (hm2 : 2 ≤ mBV.toNat) (hmLeCap : mBV.toNat ≤ psd0.mCap.toNat)
    (hmLeN : mBV.toNat ≤ P.n) (hmLeP : mBV.toNat ≤ P.p) (hm512 : mBV.toNat ≤ l0c1MaxPsdM)
    (hPosFit : st0.curPos.toNat + mBV.toNat + mBV.toNat * (mBV.toNat + 1) / 2 ≤ certWs.length)
    (hColsL : colsUs.length = psd0.mCap.toNat)
    (hPadL : psdb0.colsPadBs.length = bwenAlign8 (4 * psd0.mCap.toNat) - 4 * psd0.mCap.toNat)
    (hLL0 : psdb0.lWs.length = psd0.mCap.toNat * psd0.mCap.toNat)
    (hLNL0 : psdb0.lNormHiWs.length = psd0.mCap.toNat)
    (hRhoL0 : psdb0.rhoEffWs.length = psd0.mCap.toNat)
    (hRowL0 : psdb0.rowErrWs.length = psd0.mCap.toNat)
    (hXLoL0 : psdb0.xtyLoWs.length = psd0.mCap.toNat)
    (hXHiL0 : psdb0.xtyHiWs.length = psd0.mCap.toNat)
    (hEtaL : psdb0.etaBufWs.length = psd0.mCap.toNat)
    (hy2OkNe : y2Ok1 ≠ 0#64)
    (hy2Bd : f64IsFinite y2Lo1 = true ∧ f64ValRat y2Lo1 ≤ dot P.y P.y)
    (hColsLt : ∀ a : Fin mBV.toNat, (colsUs.getD a.val 0#32).toNat < P.p)
    (hSorted : SortedCols (fun a : Fin mBV.toNat => ⟨(colsUs.getD a.val 0#32).toNat, hColsLt a⟩))
    (hRejCert : ∀ (B : Mem 64 → Prop) (m' : Mem 64),
      (B ⋆ (array64 certWPtr certWs ⋆ Pcert)) m' → (B ⋆ R) m')
    (hm0 :
      ((stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs) ⋆
        stepStCells stPtr st0 st0.cert.err_code tlo0 thi0 st0.curPos ⋆
        array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
        Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
          array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
          array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
          array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
          array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
          array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
          array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs) ⋆
        stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
        array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pL psdb0.lWs ⋆
        array64 psd0.pLNormHi psdb0.lNormHiWs ⋆ array64 psd0.pRhoEff psdb0.rhoEffWs ⋆
        array64 psd0.pRowErr psdb0.rowErrWs ⋆ array64 psd0.pXtyLo psdb0.xtyLoWs ⋆
        array64 psd0.pXtyHi psdb0.xtyHiWs ⋆
        Shield (array (t := i8)
          (psd0.pCols + BitVec.ofNat 64 (4 * psd0.mCap.toNat)) psdb0.colsPadBs ⋆
          array64 psd0.pEtaBuf psdb0.etaBufWs)) ⋆
        (array64 certWPtr certWs ⋆ Pcert)) m0)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
      (psd' : BwenL0C1PsdStateStruct) (psdb' : L0C1PsdBufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.w2nWs = sb0.w2nWs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
      sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
      sb'.tileClGWs = sb0.tileClGWs → sb'.tileMpMaxWs = sb0.tileMpMaxWs →
      sb'.tileMpCntWs = sb0.tileMpCntWs → sb'.cjWs = sb0.cjWs →
      sb'.tmpBetaWs = sb0.tmpBetaWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      L0C1PsdPtEq psd' psd0 →
      (psdPtr ≠ 0#64 → L0C1PsdBufsWf psd0.mCap.toNat psdb') →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆
        L0C1PsdOptMem psdPtr psd' psdb' ⋆ R) m' →
      (ok = true →
        l0c1HasNodePsd st0.flags = true ∧ psdPtr ≠ 0#64 ∧
        0 < st0.sp.toNat ∧ st0.tileCnt = 0#64 ∧
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + psd'.m.toNat +
          psd'.m.toNat * (psd'.m.toNat + 1) / 2 ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        psd'.active = 1#64 ∧ psd'.ownerSp = st0.sp ∧
        PsdActiveInv P psd' psdb' st0.sp.toNat) →
      Q (ok, ()) m') :
    wp Γ Q X (stepPsdCacheLoopSub probPtr certWPtr stPtr psdPtr st0.curPos ps.n mBV) m0 := by
  unfold stepPsdCacheLoopSub
  have hPn := hVal.hn; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hStrGeP : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have hge2Cap : 2 ≤ psd0.mCap.toNat := Nat.le_trans hm2 hmLeCap
  have hnotLtCap : ¬(psd0.mCap.toNat < 2) := by omega
  let mN := mBV.toNat
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
      array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  let RpsdSh : Mem 64 → Prop :=
    Shield (array (t := i8) (psd0.pCols + BitVec.ofNat 64 (4 * psd0.mCap.toNat)) psdb0.colsPadBs ⋆
      array64 psd0.pEtaBuf psdb0.etaBufWs)
  let Rfix : Mem 64 → Prop :=
    Shield (RprobSh ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ RsbSh ⋆
      array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆ RpsdSh)
  have hmStart : (stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      stepStCells stPtr st0 st0.cert.err_code tlo0 thi0 st0.curPos ⋆
      array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
      array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pRhoEff psdb0.rhoEffWs ⋆
      array64 psd0.pRowErr psdb0.rowErrWs ⋆ array64 psd0.pXtyLo psdb0.xtyLoWs ⋆
      array64 psd0.pXtyHi psdb0.xtyHiWs ⋆ Rfix ⋆ array64 certWPtr certWs ⋆ Pcert) m0 := by
    dsimp only [Rfix, RprobSh, RsbSh, RpsdSh]
    unfold Shield at hm0 ⊢; fperm hm0
  have hFailC : ∀ (errC tlo thi : BitVec 64)
      (cnHi rhoW rowW xloW xhiW : List (BitVec 64)) (cnOk : List (BitVec 8)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p →
      rhoW.length = psd0.mCap.toNat → rowW.length = psd0.mCap.toNat →
      xloW.length = psd0.mCap.toNat → xhiW.length = psd0.mCap.toNat →
      (stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        stepStCells stPtr st0 errC tlo thi st0.curPos ⋆
        array64 st0.pColNormHi cnHi ⋆ array (t := i8) st0.pColNormOk cnOk ⋆
        stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
        array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pRhoEff rhoW ⋆
        array64 psd0.pRowErr rowW ⋆ array64 psd0.pXtyLo xloW ⋆
        array64 psd0.pXtyHi xhiW ⋆ Rfix ⋆ array64 certWPtr certWs ⋆ Pcert) m' →
      Q (false, ()) m' := by
    intro errC tlo thi cnHi rhoW rowW xloW xhiW cnOk m' h1 h2 h3 h4 h5 h6 hm'
    refine hQ false
      { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
      { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk }
      { psd0 with y2Ok := y2Ok1, y2Lo := y2Lo1 }
      ⟨colsUs, psdb0.colsPadBs, psdb0.lWs, psdb0.lNormHiWs, rhoW, rowW, xloW, xhiW, psdb0.etaBufWs⟩
      m' (l0c1PtEq_refl st0) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (step_psd_mk_sb_wf hsbWf h1 h2) (l0c1PsdPtEq_refl psd0)
      (fun _ => by unfold L0C1PsdBufsWf; simp only [hnotLtCap, ↓reduceIte]
                   exact ⟨hColsL, hPadL, hLL0, hLNL0, h3, h4, h5, h6, hEtaL⟩)
      ?_ (fun h => nomatch h)
    unfold L0C1PsdOptMem; rw [ite_eq_left hPsdNe]
    have hR := hRejCert
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
          { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk } ⋆
        L0C1PsdMem psdPtr { psd0 with y2Ok := y2Ok1, y2Lo := y2Lo1 }
          ⟨colsUs, psdb0.colsPadBs, psdb0.lWs, psdb0.lNormHiWs, rhoW, rowW, xloW, xhiW,
            psdb0.etaBufWs⟩) m'
    have hR' := hR (by
      unfold L0C1ProbMem L0C1StateMem L0C1PsdMem
      simp only [hge2Cap, ↓reduceIte]
      rw [probMem_split_step, ← stMem_join_step stPtr st0 errC tlo thi st0.curPos,
        ← psdMem_join_step psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1]
      dsimp only [Rfix, RprobSh, RsbSh, RpsdSh] at hm'; unfold Shield at hm'; fperm hm')
    fperm hR'
  clear hm0
  refine wp_loop_inv (ts := [i64])
    (fun (aBV, ()) mA =>
      ∃ (tloA thiA : BitVec 64)
        (cnHi rhoW rowW xloW xhiW : List (BitVec 64)) (cnOk : List (BitVec 8)),
        (stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          stepStCells stPtr st0 st0.cert.err_code tloA thiA st0.curPos ⋆
          array64 st0.pColNormHi cnHi ⋆ array (t := i8) st0.pColNormOk cnOk ⋆
          stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
          array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pRhoEff rhoW ⋆
          array64 psd0.pRowErr rowW ⋆ array64 psd0.pXtyLo xloW ⋆
          array64 psd0.pXtyHi xhiW ⋆ Rfix ⋆ array64 certWPtr certWs ⋆ Pcert) mA ∧
        cnHi.length = P.p ∧ cnOk.length = bwenAlign8 P.p ∧
        rhoW.length = psd0.mCap.toNat ∧ rowW.length = psd0.mCap.toNat ∧
        xloW.length = psd0.mCap.toNat ∧ xhiW.length = psd0.mCap.toNat ∧
        aBV.toNat ≤ mN ∧ ColNormCacheOk P pb cnHi cnOk ∧
        (∀ k : Fin mN, k.val < aBV.toNat →
          cnOk.getD (colsUs.getD k.val 0#32).toNat 0#8 ≠ 0#8 ∧
          f64IsFinite (xloW.getD k.val 0#64) = true ∧
          f64IsFinite (xhiW.getD k.val 0#64) = true ∧
          f64ValRat (xloW.getD k.val 0#64) ≤
            dot (P.col ⟨(colsUs.getD k.val 0#32).toNat, hColsLt k⟩) P.y ∧
          dot (P.col ⟨(colsUs.getD k.val 0#32).toNat, hColsLt k⟩) P.y ≤
            f64ValRat (xhiW.getD k.val 0#64) ∧
          f64IsFinite (rhoW.getD k.val 0#64) = true ∧
          f64IsFinite (rowW.getD k.val 0#64) = true ∧
          f64ValRat (rowW.getD k.val 0#64) = 0))
    (fun (aBV, ()) _ => mN - aBV.toNat)
    (fun Ja hJa => by
      sym => fsteps; tactic =>
        exact ⟨tlo0, thi0, sb0.colNormHiWs, psdb0.rhoEffWs, psdb0.rowErrWs, psdb0.xtyLoWs,
          psdb0.xtyHiWs, sb0.colNormOkBs, hmStart, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
          hRhoL0, hRowL0, hXLoL0, hXHiL0, Nat.zero_le _, hCn0,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun Ja (aBV, ()) mA ⟨tloA, thiA, cnHi, rhoW, rowW, xloW, xhiW, cnOk, hmA,
      hcnHiL, hcnOkL, hrhoL, hrowL, hxloL, hxhiL, haLe, hCnA, hDoneA⟩ ihA => ?_)
  by_cases haDone : mN ≤ aBV.toNat
  · have haEq : aBV.toNat = mN := Nat.le_antisymm haLe haDone
    have hmParse : ((stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        RprobSh ⋆ stepStCells stPtr st0 st0.cert.err_code tloA thiA st0.curPos ⋆
        array64 st0.pColNormHi cnHi ⋆ array (t := i8) st0.pColNormOk cnOk ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ RsbSh ⋆
        stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
        array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pL psdb0.lWs ⋆
        array64 psd0.pLNormHi psdb0.lNormHiWs ⋆ array64 psd0.pRhoEff rhoW ⋆
        array64 psd0.pRowErr rowW ⋆ array64 psd0.pXtyLo xloW ⋆ array64 psd0.pXtyHi xhiW ⋆
        RpsdSh) ⋆ (array64 certWPtr certWs ⋆ Pcert)) mA := by
      dsimp only [Rfix] at hmA; unfold Shield at hmA; fperm hmA
    sym =>
      fsteps_nogrp
      tactic =>
        have hCnOkAll : ∀ a : Fin mN, cnOk.getD (colsUs.getD a.val 0#32).toNat 0#8 ≠ 0#8 :=
          fun a => (hDoneA a (Nat.lt_of_lt_of_eq a.isLt haEq.symm)).1
        have hXtyAll : ∀ a : Fin mN,
            f64IsFinite (xloW.getD a.val 0#64) = true ∧
            f64IsFinite (xhiW.getD a.val 0#64) = true ∧
            f64ValRat (xloW.getD a.val 0#64) ≤
              dot (P.col ⟨(colsUs.getD a.val 0#32).toNat, hColsLt a⟩) P.y ∧
            dot (P.col ⟨(colsUs.getD a.val 0#32).toNat, hColsLt a⟩) P.y ≤
              f64ValRat (xhiW.getD a.val 0#64) :=
          fun a => let h := hDoneA a (Nat.lt_of_lt_of_eq a.isLt haEq.symm)
                   ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
        have hInitAll : ∀ a : Fin mN,
            f64IsFinite (rhoW.getD a.val 0#64) = true ∧
            f64IsFinite (rowW.getD a.val 0#64) = true ∧
            f64ValRat (rowW.getD a.val 0#64) = 0 :=
          fun a => let h := hDoneA a (Nat.lt_of_lt_of_eq a.isLt haEq.symm)
                   ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
        fsplit_wp (step_psd_parse_L_wp hSubLo hMulHi hDivHi hSqrtHi hNorm hCheckSdd hVal
          hclenEq hclen58 hsbWf hFlag hPsdNe hSpPos hTc0 hCsN hmCapLe hm2 hmLeCap hmLeN hmLeP hm512
          hPosFit hcnHiL hcnOkL hCnA hColsL hPadL hLL0 hLNL0 hrhoL hrowL hxloL hxhiL hEtaL
          hy2OkNe hy2Bd hColsLt hSorted hCnOkAll hXtyAll hInitAll hRejCert hmParse hQ)
  · have haLt : aBV.toNat < mN := Nat.lt_of_not_ge haDone
    have haCap : aBV.toNat < psd0.mCap.toNat := Nat.lt_of_lt_of_le haLt hmLeCap
    have ha1 := bv64_add1_toNat aBV
      (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le haLt hm512)) (d_true rfl))
    let aF : Fin mN := ⟨aBV.toNat, haLt⟩
    have hcaElem : colsUs[aBV.toNat]'(hColsL ▸ haCap) = colsUs.getD aBV.toNat 0#32 :=
      getElem_eq_getD colsUs 0#32 (hColsL ▸ haCap) rfl
    let colF : Fin P.p := ⟨(colsUs.getD aBV.toNat 0#32).toNat, hColsLt aF⟩
    have hcolLtP : (colsUs[aBV.toNat]'(hColsL ▸ haCap)).toNat < P.p := by
      rw [hcaElem]; exact hColsLt aF
    have hcolLtStr : (colsUs[aBV.toNat]'(hColsL ▸ haCap)).toNat < cnOk.length :=
      hcnOkL ▸ Nat.lt_of_lt_of_le hcolLtP hStrGeP
    have hcolZext : (BitVec.setWidth 64 (colsUs[aBV.toNat]'(hColsL ▸ haCap))).toNat = colF.val := by
      rw [zext32_toNat, hcaElem]
    let xCol := (pb.xWs.drop (colF.val * P.n)).take P.n
    have hxColL : xCol.length = P.n := col_take_len hVal.hxL colF.isLt
    have hxColSplit := array64_col_split (base := ps.pX) hVal.hxL
      (jBV := BitVec.setWidth 64 (colsUs[aBV.toNat]'(hColsL ▸ haCap)))
      (by rw [hcolZext]; exact colF.isLt) hPn hnM hpM
    rw [hcolZext] at hxColSplit
    sym =>
      fsteps_nogrp
      tactic =>
        refine wp_join_group (ts := [])
          (fun () mC =>
            ∃ (tloC thiC : BitVec 64) (cnHiC : List (BitVec 64)) (cnOkC : List (BitVec 8)),
              (stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                stepStCells stPtr st0 st0.cert.err_code tloC thiC st0.curPos ⋆
                array64 st0.pColNormHi cnHiC ⋆ array (t := i8) st0.pColNormOk cnOkC ⋆
                stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
                array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pRhoEff rhoW ⋆
                array64 psd0.pRowErr rowW ⋆ array64 psd0.pXtyLo xloW ⋆
                array64 psd0.pXtyHi xhiW ⋆ Rfix ⋆ array64 certWPtr certWs ⋆ Pcert) mC ∧
              cnHiC.length = P.p ∧ cnOkC.length = bwenAlign8 P.p ∧
              ColNormCacheOk P pb cnHiC cnOkC ∧
              cnOkC.getD colF.val 0#8 ≠ 0#8 ∧
              (∀ k : Fin mN, k.val < aBV.toNat →
                cnOkC.getD (colsUs.getD k.val 0#32).toNat 0#8 ≠ 0#8))
          (fun _ () mC
            ⟨tloC, thiC, cnHiC, cnOkC, hmC, hcnHiCL, hcnOkCL, hCnC, hOkColC, hOkPrevC⟩ => by
            let RdotY : Mem 64 → Prop :=
              stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
              stepStNoTmp stPtr st0 st0.cert.err_code st0.curPos ⋆
              array64 st0.pColNormHi cnHiC ⋆ array (t := i8) st0.pColNormOk cnOkC ⋆
              stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
              array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pRhoEff rhoW ⋆
              array64 psd0.pRowErr rowW ⋆ array64 psd0.pXtyLo xloW ⋆
              array64 psd0.pXtyHi xhiW ⋆ Rfix ⋆ array64 certWPtr certWs ⋆ Pcert
            have hxcPtr :
                ps.pX + BitVec.setWidth 64 (colsUs[aBV.toNat]'(hColsL ▸ haCap)) * ps.n * 8#64 =
                ps.pX + BitVec.ofNat 64 (8 * (colF.val * P.n)) := by
              congr 1; apply BitVec.eq_of_toNat_eq
              have h8m : 8 % 2 ^ 64 = 8 := rfl
              simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hcolZext, hPn, h8m, Nat.mod_mul_mod]
              rw [Nat.mul_comm]
            have hxcFit : colF.val * P.n + P.n ≤ pb.xWs.length := by
              rw [hVal.hxL, Nat.mul_comm P.n P.p,
                show colF.val * P.n + P.n = (colF.val + 1) * P.n from (Nat.succ_mul _ _).symm]
              exact Nat.mul_le_mul_right P.n colF.isLt
            sym =>
              fsteps_nogrp
              tactic =>
                refine head_wp_call
                  (vs := (ps.pX +
                    BitVec.setWidth 64 (colsUs[aBV.toNat]'(hColsL ▸ haCap)) * ps.n * 8#64,
                    ps.pY, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
                  (hDot (ps.pX +
                    BitVec.setWidth 64 (colsUs[aBV.toNat]'(hColsL ▸ haCap)) * ps.n * 8#64,
                    ps.pY, ps.n, stPtr + 40#64, stPtr + 48#64, ()) mC _ X
                    ⟨xCol, pb.yWs, tloC, thiC, RdotY,
                    by dsimp only [RdotY, stepStNoTmp]; fperm hmC,
                    fun mR hmR =>
                      ⟨by rw [hxcPtr]
                          exact array64_slice_ro
                            (Rw := stepProbCells probPtr ps ⋆ array64 ps.pY pb.yWs ⋆
                            stepStNoTmp stPtr st0 st0.cert.err_code st0.curPos ⋆
                            array64 st0.pColNormHi cnHiC ⋆ array (t := i8) st0.pColNormOk cnOkC ⋆
                            stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
                            array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pRhoEff rhoW ⋆
                            array64 psd0.pRowErr rowW ⋆ array64 psd0.pXtyLo xloW ⋆
                            array64 psd0.pXtyHi xhiW ⋆ Rfix ⋆ array64 certWPtr certWs ⋆ Pcert)
                            (fperm% hmR) hxcFit,
                       ⟨stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆
                          stepStNoTmp stPtr st0 st0.cert.err_code st0.curPos ⋆
                          array64 st0.pColNormHi cnHiC ⋆ array (t := i8) st0.pColNormOk cnOkC ⋆
                          stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
                          array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pRhoEff rhoW ⋆
                          array64 psd0.pRowErr rowW ⋆ array64 psd0.pXtyLo xloW ⋆
                          array64 psd0.pXtyHi xhiW ⋆ Rfix ⋆ array64 certWPtr certWs ⋆ Pcert,
                        fperm% hmR⟩⟩,
                    hxColL.trans hPn.symm, hVal.hyL.trans hPn.symm,
                    Nat.lt_of_le_of_lt (hPn ▸ hnM) (d_true rfl),
                    fun okD xyLo xyHi mD hmD hokD => ?_⟩)
                have hmD' : (stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆
                    array64 ps.pY pb.yWs ⋆
                    stepStCells stPtr st0 st0.cert.err_code xyLo xyHi st0.curPos ⋆
                    array64 st0.pColNormHi cnHiC ⋆ array (t := i8) st0.pColNormOk cnOkC ⋆
                    stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
                    array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pRhoEff rhoW ⋆
                    array64 psd0.pRowErr rowW ⋆ array64 psd0.pXtyLo xloW ⋆
                    array64 psd0.pXtyHi xhiW ⋆ Rfix ⋆ array64 certWPtr certWs ⋆ Pcert) mD := by
                  dsimp only [RdotY] at hmD; rw [stepStCells_split_tmp]; fperm hmD
                clear hmD
                cases okD
                · sym => fsteps; tactic =>
                    exact hFailC 1#64 xyLo xyHi cnHiC rhoW rowW xloW xhiW cnOkC _ hcnHiCL hcnOkCL
                      hrhoL hrowL hxloL hxhiL (by fperm)
                obtain ⟨hxyLoF, hxyHiF, hxyFin, hxyLoLe, hxyHiGe⟩ := hokD rfl
                rw [step_psd_cache_dot_eq hVal hxyFin] at hxyLoLe hxyHiGe
                have hPosALt : aBV.toNat + st0.curPos.toNat < certWs.length := by
                  have := Nat.add_lt_add_left haLt st0.curPos.toNat
                  rw [Nat.add_comm]
                  exact Nat.lt_of_lt_of_le this (Nat.le_trans (Nat.le_add_right _ _) hPosFit)
                sym =>
                  fsteps
                  · tactic => rw [ha1]; exact n_sub_succ_lt haLt
                  · tactic =>
                      have hbdF :
                          f64IsFinite (certWs[aBV.toNat + st0.curPos.toNat]'hPosALt) = true :=
                        (f64IsFinite_iff_expMask _).mpr (by assumption)
                      refine ⟨xyLo, xyHi, cnHiC,
                        rhoW.set aBV.toNat (certWs[aBV.toNat + st0.curPos.toNat]'hPosALt),
                        rowW.set aBV.toNat 0#64, xloW.set aBV.toNat xyLo, xhiW.set aBV.toNat xyHi,
                        cnOkC, by subst_vars; fperm!, hcnHiCL, hcnOkCL,
                        by simp only [List.length_set, hrhoL],
                        by simp only [List.length_set, hrowL],
                        by simp only [List.length_set, hxloL],
                        by simp only [List.length_set, hxhiL], ha1 ▸ haLt, hCnC, ?_⟩
                      have hStep := step_psd_cache_step_done hColsLt haLt (hrhoL ▸ haCap)
                        (hrowL ▸ haCap) (hxloL ▸ haCap) (hxhiL ▸ haCap) hOkColC hxyLoF hxyHiF
                        hxyLoLe hxyHiGe hbdF hOkPrevC (fun k hk => (hDoneA k hk).2)
                      intro k hk; rw [ha1] at hk; exact hStep k hk
                  · tactic =>
                      exact hFailC 8#64 xyLo xyHi cnHiC rhoW rowW
                        (xloW.set aBV.toNat xyLo) (xhiW.set aBV.toNat xyHi) cnOkC _
                        hcnHiCL hcnOkCL hrhoL hrowL
                        (by simp only [List.length_set, hxloL])
                        (by simp only [List.length_set, hxhiL])
                        (by subst_vars; fperm!))
          (fun Jc hJc => by
            sym =>
              fsteps_nogrp
              · tactic =>
                  let RnormX : Mem 64 → Prop :=
                    stepProbCells probPtr ps ⋆
                    (array64 ps.pX (pb.xWs.take (colF.val * P.n)) ⋆
                     array64 (ps.pX + BitVec.ofNat 64 (8 * (colF.val * P.n + P.n)))
                       (pb.xWs.drop (colF.val * P.n + P.n))) ⋆
                    array64 ps.pY pb.yWs ⋆
                    stepStNoTmp stPtr st0 st0.cert.err_code st0.curPos ⋆
                    array64 st0.pColNormHi cnHi ⋆ array (t := i8) st0.pColNormOk cnOk ⋆
                    stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
                    array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pRhoEff rhoW ⋆
                    array64 psd0.pRowErr rowW ⋆ array64 psd0.pXtyLo xloW ⋆
                    array64 psd0.pXtyHi xhiW ⋆ Rfix ⋆ array64 certWPtr certWs ⋆ Pcert
                  refine head_wp_call
                    (vs := (ps.pX +
                      BitVec.setWidth 64 (colsUs[aBV.toNat]'(hColsL ▸ haCap)) * ps.n * 8#64,
                      ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
                    (hNorm (ps.pX +
                      BitVec.setWidth 64 (colsUs[aBV.toNat]'(hColsL ▸ haCap)) * ps.n * 8#64,
                      ps.n, stPtr + 40#64, stPtr + 48#64, ()) mA _ X
                      ⟨xCol, tloA, thiA, RnormX,
                      by rw [hxColSplit] at hmA; dsimp only [xCol, RnormX, stepStNoTmp]; fperm hmA,
                      hxColL.trans hPn.symm, Nat.lt_of_le_of_lt (hPn ▸ hnM) (d_true rfl),
                      fun okN cn2Lo cn2Hi mN2 hmN2 hokN => ?_⟩)
                  have hmN2' : (stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆
                      array64 ps.pY pb.yWs ⋆
                      stepStCells stPtr st0 st0.cert.err_code cn2Lo cn2Hi st0.curPos ⋆
                      array64 st0.pColNormHi cnHi ⋆ array (t := i8) st0.pColNormOk cnOk ⋆
                      stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
                      array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pRhoEff rhoW ⋆
                      array64 psd0.pRowErr rowW ⋆ array64 psd0.pXtyLo xloW ⋆
                      array64 psd0.pXtyHi xhiW ⋆ Rfix ⋆ array64 certWPtr certWs ⋆ Pcert) mN2 := by
                    dsimp only [RnormX, xCol] at hmN2
                    rw [hxColSplit, stepStCells_split_tmp]; fperm hmN2
                  clear hmN2
                  cases okN
                  · sym => fsteps; tactic =>
                      exact hFailC 1#64 cn2Lo cn2Hi cnHi rhoW rowW xloW xhiW cnOk _ hcnHiL hcnOkL
                        hrhoL hrowL hxloL hxhiL (by fperm)
                  obtain ⟨_, _, _, hxColFin, _, hcn2HiGe⟩ := hokN rfl
                  sym =>
                    fsteps_nogrp
                    fcall hSqrtHi; rename_i cnHiNew hCnHiNew
                    fsteps
                    · tactic =>
                        have hcnF : f64IsFinite cnHiNew = true :=
                          (f64IsFinite_iff_expMask cnHiNew).mpr (by assumption)
                        obtain ⟨_, _, hcnNN, hcnSq⟩ := hCnHiNew hcnF
                        obtain ⟨hCnNew, hOkNew, hPrevNew⟩ :=
                          step_psd_cache_col_norm_ok hVal hcnHiL hcnOkL hCnA hxColFin hcn2HiGe
                            hcnF hcnNN hcnSq (fun k hk => (hDoneA k hk).1)
                        exact ⟨cn2Lo, cn2Hi, cnHi.set colF.val cnHiNew, cnOk.set colF.val 1#8,
                          by dsimp only [colF]; rw [← hcaElem]; subst_vars; fperm!,
                          by simp only [List.length_set, hcnHiL],
                          by simp only [List.length_set, hcnOkL], hCnNew, hOkNew, hPrevNew⟩
                    · tactic =>
                        exact hFailC 1#64 cn2Lo cn2Hi cnHi rhoW rowW xloW xhiW cnOk _ hcnHiL hcnOkL
                          hrhoL hrowL hxloL hxhiL (by fperm)
              · tactic =>
                  have hOkNZ : cnOk.getD colF.val 0#8 ≠ 0#8 := by
                    have hne : BitVec.setWidth 32
                        (cnOk[(colsUs[aBV.toNat]'(hColsL ▸ haCap)).toNat]'hcolLtStr) ≠
                        BitVec.setWidth 32 0#8 := by assumption
                    have hne8 := bv8_ne_of_setWidth32_ne hne
                    rw [getElem_eq_getD cnOk 0#8 hcolLtStr rfl, hcaElem] at hne8; exact hne8
                  exact ⟨tloA, thiA, cnHi, cnOk, hmA, hcnHiL, hcnOkL, hCnA, hOkNZ,
                    fun k hk => (hDoneA k hk).1⟩)

/-! ### Phase 2: Optional `y2_lo = ‖y‖₂²` Caching -/

private theorem step_psd_y2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hCheckSdd : Γ.Has "l0c1_psd_check_sdd" l0c1PsdCheckSddSpec)
    {probPtr certWPtr clenW stPtr psdPtr mBV : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {psd0 : BwenL0C1PsdStateStruct} {psdb0 : L0C1PsdBufs}
    {colsUs : List (BitVec 32)} {R Pcert : Mem 64 → Prop} {m0 : Mem 64}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hFlag : l0c1HasNodePsd st0.flags = true) (hPsdNe : psdPtr ≠ 0#64)
    (hSpPos : 0 < st0.sp.toNat) (hTc0 : st0.tileCnt = 0#64)
    (hCsN : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCn0 : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hmCapLe : psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p)
    (hm2 : 2 ≤ mBV.toNat) (hmLeCap : mBV.toNat ≤ psd0.mCap.toNat)
    (hmLeN : mBV.toNat ≤ P.n) (hmLeP : mBV.toNat ≤ P.p) (hm512 : mBV.toNat ≤ l0c1MaxPsdM)
    (hPosFit : st0.curPos.toNat + mBV.toNat + mBV.toNat * (mBV.toNat + 1) / 2 ≤ certWs.length)
    (hy2Inv0 : psd0.y2Ok ≠ 0#64 → f64IsFinite psd0.y2Lo = true ∧ f64ValRat psd0.y2Lo ≤ dot P.y P.y)
    (hColsL : colsUs.length = psd0.mCap.toNat)
    (hPadL : psdb0.colsPadBs.length = bwenAlign8 (4 * psd0.mCap.toNat) - 4 * psd0.mCap.toNat)
    (hLL0 : psdb0.lWs.length = psd0.mCap.toNat * psd0.mCap.toNat)
    (hLNL0 : psdb0.lNormHiWs.length = psd0.mCap.toNat)
    (hRhoL0 : psdb0.rhoEffWs.length = psd0.mCap.toNat)
    (hRowL0 : psdb0.rowErrWs.length = psd0.mCap.toNat)
    (hXLoL0 : psdb0.xtyLoWs.length = psd0.mCap.toNat)
    (hXHiL0 : psdb0.xtyHiWs.length = psd0.mCap.toNat)
    (hEtaL : psdb0.etaBufWs.length = psd0.mCap.toNat)
    (hColsLt : ∀ a : Fin mBV.toNat, (colsUs.getD a.val 0#32).toNat < P.p)
    (hSorted : SortedCols (fun a : Fin mBV.toNat => ⟨(colsUs.getD a.val 0#32).toNat, hColsLt a⟩))
    (hRejCert : ∀ (B : Mem 64 → Prop) (m' : Mem 64),
      (B ⋆ (array64 certWPtr certWs ⋆ Pcert)) m' → (B ⋆ R) m')
    (hm0 :
      ((stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs) ⋆
        stepStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
        array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
        Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
          array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
          array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
          array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
          array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
          array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
          array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs) ⋆
        stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo ⋆
        array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pL psdb0.lWs ⋆
        array64 psd0.pLNormHi psdb0.lNormHiWs ⋆ array64 psd0.pRhoEff psdb0.rhoEffWs ⋆
        array64 psd0.pRowErr psdb0.rowErrWs ⋆ array64 psd0.pXtyLo psdb0.xtyLoWs ⋆
        array64 psd0.pXtyHi psdb0.xtyHiWs ⋆
        Shield (array (t := i8)
          (psd0.pCols + BitVec.ofNat 64 (4 * psd0.mCap.toNat)) psdb0.colsPadBs ⋆
          array64 psd0.pEtaBuf psdb0.etaBufWs)) ⋆
        (array64 certWPtr certWs ⋆ Pcert)) m0)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
      (psd' : BwenL0C1PsdStateStruct) (psdb' : L0C1PsdBufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.w2nWs = sb0.w2nWs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
      sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
      sb'.tileClGWs = sb0.tileClGWs → sb'.tileMpMaxWs = sb0.tileMpMaxWs →
      sb'.tileMpCntWs = sb0.tileMpCntWs → sb'.cjWs = sb0.cjWs →
      sb'.tmpBetaWs = sb0.tmpBetaWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      L0C1PsdPtEq psd' psd0 →
      (psdPtr ≠ 0#64 → L0C1PsdBufsWf psd0.mCap.toNat psdb') →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆
        L0C1PsdOptMem psdPtr psd' psdb' ⋆ R) m' →
      (ok = true →
        l0c1HasNodePsd st0.flags = true ∧ psdPtr ≠ 0#64 ∧
        0 < st0.sp.toNat ∧ st0.tileCnt = 0#64 ∧
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + psd'.m.toNat +
          psd'.m.toNat * (psd'.m.toNat + 1) / 2 ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        psd'.active = 1#64 ∧ psd'.ownerSp = st0.sp ∧
        PsdActiveInv P psd' psdb' st0.sp.toNat) →
      Q (ok, ()) m') :
    wp Γ Q X (stepPsdY2Sub probPtr certWPtr stPtr psdPtr st0.curPos ps.n mBV) m0 := by
  unfold stepPsdY2Sub
  have hPn := hVal.hn; have hnM := hVal.hnM
  have hge2Cap : 2 ≤ psd0.mCap.toNat := Nat.le_trans hm2 hmLeCap
  have hnotLtCap : ¬(psd0.mCap.toNat < 2) := by omega
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
      array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  let RpsdSh : Mem 64 → Prop :=
    Shield (array (t := i8) (psd0.pCols + BitVec.ofNat 64 (4 * psd0.mCap.toNat)) psdb0.colsPadBs ⋆
      array64 psd0.pEtaBuf psdb0.etaBufWs)
  refine wp_join_group (ts := [])
    (fun () m1 =>
      ∃ tlo1 thi1 y2Ok1 y2Lo1 : BitVec 64,
        ((stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
          stepStCells stPtr st0 st0.cert.err_code tlo1 thi1 st0.curPos ⋆
          array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
          array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ RsbSh ⋆
          stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
          array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pL psdb0.lWs ⋆
          array64 psd0.pLNormHi psdb0.lNormHiWs ⋆ array64 psd0.pRhoEff psdb0.rhoEffWs ⋆
          array64 psd0.pRowErr psdb0.rowErrWs ⋆ array64 psd0.pXtyLo psdb0.xtyLoWs ⋆
          array64 psd0.pXtyHi psdb0.xtyHiWs ⋆ RpsdSh) ⋆
          (array64 certWPtr certWs ⋆ Pcert)) m1 ∧
        y2Ok1 ≠ 0#64 ∧ f64IsFinite y2Lo1 = true ∧ f64ValRat y2Lo1 ≤ dot P.y P.y)
    (fun _ () m1 ⟨tlo1, thi1, y2Ok1, y2Lo1, hm1, hy2Ne, hy2F, hy2Le⟩ => by
      fsplit_wp (step_psd_cache_loop_wp hSubLo hMulHi hDivHi hSqrtHi hNorm hDot hCheckSdd hVal
        hclenEq hclen58 hsbWf hFlag hPsdNe hSpPos hTc0 hCsN hCn0 hmCapLe hm2 hmLeCap hmLeN hmLeP
        hm512 hPosFit hColsL hPadL hLL0 hLNL0 hRhoL0 hRowL0 hXLoL0 hXHiL0 hEtaL hy2Ne ⟨hy2F, hy2Le⟩
        hColsLt hSorted hRejCert hm1 hQ))
    (fun Jy hJy => by
      sym =>
        fsteps_nogrp
        · tactic =>
            let RnormY : Mem 64 → Prop :=
              stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ RprobSh ⋆
              stepStNoTmp stPtr st0 st0.cert.err_code st0.curPos ⋆
              array64 st0.pColNormHi sb0.colNormHiWs ⋆
              array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
              array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ RsbSh ⋆
              stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo ⋆
              array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pL psdb0.lWs ⋆
              array64 psd0.pLNormHi psdb0.lNormHiWs ⋆ array64 psd0.pRhoEff psdb0.rhoEffWs ⋆
              array64 psd0.pRowErr psdb0.rowErrWs ⋆ array64 psd0.pXtyLo psdb0.xtyLoWs ⋆
              array64 psd0.pXtyHi psdb0.xtyHiWs ⋆ RpsdSh ⋆ array64 certWPtr certWs ⋆ Pcert
            refine head_wp_call (vs := (ps.pY, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
              (hNorm (ps.pY, ps.n, stPtr + 40#64, stPtr + 48#64, ()) m0 _ X
                ⟨pb.yWs, st0.cert.tmp_lo, st0.cert.tmp_hi, RnormY,
                  by dsimp only [RnormY, stepStNoTmp]; fperm hm0,
                  hVal.hyL.trans hPn.symm, Nat.lt_of_le_of_lt (hPn ▸ hnM) (d_true rfl),
                  fun okY yLo yHi mY hmY hokY => ?_⟩)
            have hmY' : (stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                RprobSh ⋆ stepStCells stPtr st0 st0.cert.err_code yLo yHi st0.curPos ⋆
                array64 st0.pColNormHi sb0.colNormHiWs ⋆
                array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
                array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ RsbSh ⋆
                stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo ⋆
                array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pL psdb0.lWs ⋆
                array64 psd0.pLNormHi psdb0.lNormHiWs ⋆ array64 psd0.pRhoEff psdb0.rhoEffWs ⋆
                array64 psd0.pRowErr psdb0.rowErrWs ⋆ array64 psd0.pXtyLo psdb0.xtyLoWs ⋆
                array64 psd0.pXtyHi psdb0.xtyHiWs ⋆ RpsdSh ⋆
                array64 certWPtr certWs ⋆ Pcert) mY := by
              dsimp only [RnormY] at hmY; rw [stepStCells_split_tmp]; fperm hmY
            clear hmY
            cases okY
            · have hFailY : ∀ mF,
                  (stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                    RprobSh ⋆ stepStCells stPtr st0 1#64 yLo yHi st0.curPos ⋆
                    array64 st0.pColNormHi sb0.colNormHiWs ⋆
                    array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
                    array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ RsbSh ⋆
                    stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo ⋆
                    array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pL psdb0.lWs ⋆
                    array64 psd0.pLNormHi psdb0.lNormHiWs ⋆ array64 psd0.pRhoEff psdb0.rhoEffWs ⋆
                    array64 psd0.pRowErr psdb0.rowErrWs ⋆ array64 psd0.pXtyLo psdb0.xtyLoWs ⋆
                    array64 psd0.pXtyHi psdb0.xtyHiWs ⋆ RpsdSh ⋆
                    array64 certWPtr certWs ⋆ Pcert) mF →
                  Q (false, ()) mF := by
                intro mF hmF
                refine hQ false
                  { st0 with cert :=
                    { st0.cert with err_code := 1#64, tmp_lo := yLo, tmp_hi := yHi } }
                  sb0 psd0 { psdb0 with colsUs := colsUs } mF
                  (l0c1PtEq_refl st0) rfl rfl rfl rfl rfl
                  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsbWf
                  (l0c1PsdPtEq_refl psd0)
                  (fun _ => by unfold L0C1PsdBufsWf; simp only [hnotLtCap, ↓reduceIte]
                               exact ⟨hColsL, hPadL, hLL0, hLNL0, hRhoL0, hRowL0,
                                 hXLoL0, hXHiL0, hEtaL⟩)
                  ?_ (fun h => nomatch h)
                unfold L0C1PsdOptMem; rw [ite_eq_left hPsdNe]
                have hR := hRejCert (L0C1ProbMem probPtr ps pb ⋆
                    L0C1StateMem stPtr
                      { st0 with cert :=
                        { st0.cert with err_code := 1#64, tmp_lo := yLo, tmp_hi := yHi } } sb0 ⋆
                    L0C1PsdMem psdPtr psd0 { psdb0 with colsUs := colsUs }) mF
                have hR' := hR (by
                  unfold L0C1ProbMem L0C1StateMem L0C1PsdMem; simp only [hge2Cap, ↓reduceIte]
                  rw [probMem_split_step, ← stMem_join_step stPtr st0 1#64 yLo yHi st0.curPos,
                    ← psdMem_join_step psdPtr psd0
                      psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo]
                  dsimp only [RprobSh, RsbSh, RpsdSh] at hmF; unfold Shield at hmF; fperm hmF)
                fperm hR'
              sym => fsteps; tactic => exact hFailY _ (by fperm)
            obtain ⟨hyLoF, _, _, _, hyLoLe, _⟩ := hokY rfl
            have hyNormEq : normSq (fun i : Fin ps.n.toNat => f64ValRat (pb.yWs.getD i.val 0#64)) =
                dot P.y P.y := by
              have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
                  normSq (fun i : Fin n' => f64ValRat (pb.yWs.getD i.val 0#64)) = dot P.y P.y := by
                intro n' hnE; subst hnE; unfold normSq dot ratSq
                exact finSum_congr fun i => by dsimp only; rw [(hVal.hyFin i).2]
              exact hfn ps.n.toNat hPn
            rw [hyNormEq] at hyLoLe
            sym =>
              fsteps
              tactic =>
                exact ⟨yLo, yHi, 1#64, yLo, by fperm, by decide, hyLoF, hyLoLe⟩
        · tactic =>
            have hne : psd0.y2Ok ≠ 0#64 := by assumption
            obtain ⟨hy2F, hy2Le⟩ := hy2Inv0 hne
            exact ⟨st0.cert.tmp_lo, st0.cert.tmp_hi, psd0.y2Ok, psd0.y2Lo, hm0, hne, hy2F, hy2Le⟩)

/-! ### Phase 1: Scan `top[0..p)` into Sorted `psd->cols[0..m)` & Bounds Checks -/

private theorem step_psd_scan_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hCheckSdd : Γ.Has "l0c1_psd_check_sdd" l0c1PsdCheckSddSpec)
    {probPtr certWPtr clenW stPtr psdPtr : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {psd0 : BwenL0C1PsdStateStruct} {psdb0 : L0C1PsdBufs}
    {R Pcert : Mem 64 → Prop} {m0 : Mem 64}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hPosLeClen : st0.curPos.toNat ≤ clenW.toNat)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hSpLe : st0.sp.toNat ≤ st0.maxDepth.toNat) (hMdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hFlag : l0c1HasNodePsd st0.flags = true) (hPsdNe : psdPtr ≠ 0#64)
    (hSpPos : 0 < st0.sp.toNat) (hTc0 : st0.tileCnt = 0#64)
    (hCsN : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCn0 : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hmCap2 : 2 ≤ psd0.mCap.toNat)
    (hmCapLe : psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p)
    (hpsdbWf : L0C1PsdBufsWf psd0.mCap.toNat psdb0)
    (hy2Inv0 : psd0.y2Ok ≠ 0#64 → f64IsFinite psd0.y2Lo = true ∧ f64ValRat psd0.y2Lo ≤ dot P.y P.y)
    (hRejCert : ∀ (B : Mem 64 → Prop) (m' : Mem 64),
      (B ⋆ (array64 certWPtr certWs ⋆ Pcert)) m' → (B ⋆ R) m')
    (hm0 :
      ((stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs) ⋆
        stepStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
        array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
        Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
          array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
          array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
          array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
          array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
          array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
          array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs) ⋆
        stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo ⋆
        array (t := i32) psd0.pCols psdb0.colsUs ⋆ array64 psd0.pL psdb0.lWs ⋆
        array64 psd0.pLNormHi psdb0.lNormHiWs ⋆ array64 psd0.pRhoEff psdb0.rhoEffWs ⋆
        array64 psd0.pRowErr psdb0.rowErrWs ⋆ array64 psd0.pXtyLo psdb0.xtyLoWs ⋆
        array64 psd0.pXtyHi psdb0.xtyHiWs ⋆
        Shield (array (t := i8)
          (psd0.pCols + BitVec.ofNat 64 (4 * psd0.mCap.toNat)) psdb0.colsPadBs ⋆
          array64 psd0.pEtaBuf psdb0.etaBufWs)) ⋆
        (array64 certWPtr certWs ⋆ Pcert)) m0)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
      (psd' : BwenL0C1PsdStateStruct) (psdb' : L0C1PsdBufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.w2nWs = sb0.w2nWs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
      sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
      sb'.tileClGWs = sb0.tileClGWs → sb'.tileMpMaxWs = sb0.tileMpMaxWs →
      sb'.tileMpCntWs = sb0.tileMpCntWs → sb'.cjWs = sb0.cjWs →
      sb'.tmpBetaWs = sb0.tmpBetaWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      L0C1PsdPtEq psd' psd0 →
      (psdPtr ≠ 0#64 → L0C1PsdBufsWf psd0.mCap.toNat psdb') →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆
        L0C1PsdOptMem psdPtr psd' psdb' ⋆ R) m' →
      (ok = true →
        l0c1HasNodePsd st0.flags = true ∧ psdPtr ≠ 0#64 ∧
        0 < st0.sp.toNat ∧ st0.tileCnt = 0#64 ∧
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + psd'.m.toNat +
          psd'.m.toNat * (psd'.m.toNat + 1) / 2 ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        psd'.active = 1#64 ∧ psd'.ownerSp = st0.sp ∧
        PsdActiveInv P psd' psdb' st0.sp.toNat) →
      Q (ok, ()) m') :
    wp Γ Q X (stepPsdScanSub probPtr certWPtr clenW stPtr psdPtr st0.curPos ps.n ps.p
      (st0.pStackAssign + (st0.sp - 1#64) * st0.stride)) m0 := by
  unfold stepPsdScanSub
  have hPn := hVal.hn; have hPp := hVal.hp; have hpM := hVal.hpM
  have hStrGeP : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have hnotLtCap : ¬(psd0.mCap.toNat < 2) := by omega
  unfold L0C1PsdBufsWf at hpsdbWf; simp only [hnotLtCap, ↓reduceIte] at hpsdbWf
  rcases hpsdbWf with ⟨hColsL0, hPadL, hLL0, hLNL0, hRhoL0, hRowL0, hXLoL0, hXHiL0, hEtaL⟩
  have hSpSub : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by change 1 ≤ st0.sp.toNat; omega)]; rfl
  have hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := by
    unfold bwenAlign8 l0c1MaxP at *
    have h1 : st0.maxDepth.toNat ≤ 16386 := by omega
    have h2 : (P.p + 7) / 8 * 8 ≤ 16392 := by omega
    have := Nat.mul_le_mul h1 h2; omega
  have hTopSplit := array_i8_row_split (base := st0.pStackAssign) hsbWf.2.2.2.2.2.1
    (rBV := st0.sp - 1#64) (sBV := st0.stride) (by rw [hSpSub]; omega) hStrEq hProdStack
  let topRow :=
    (sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have hTopRowL : topRow.length = bwenAlign8 P.p := by
    dsimp only [topRow]; rw [List.length_take, List.length_drop, hsbWf.2.2.2.2.2.1]
    have h1 : ((st0.sp - 1#64).toNat + 1) * bwenAlign8 P.p ≤ st0.maxDepth.toNat * bwenAlign8 P.p :=
      Nat.mul_le_mul_right _ (by rw [hSpSub]; omega)
    rw [Nat.succ_mul] at h1; omega
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
      array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  let RpsdSh : Mem 64 → Prop :=
    Shield (array (t := i8) (psd0.pCols + BitVec.ofNat 64 (4 * psd0.mCap.toNat)) psdb0.colsPadBs ⋆
      array64 psd0.pEtaBuf psdb0.etaBufWs)
  let RscanRest : Mem 64 → Prop :=
    Shield (stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign
        (sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign +
          BitVec.ofNat 64 ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p)) ⋆
      RsbSh ⋆ array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
      array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr psdb0.rowErrWs ⋆
      array64 psd0.pXtyLo psdb0.xtyLoWs ⋆ array64 psd0.pXtyHi psdb0.xtyHiWs ⋆ RpsdSh ⋆
      array64 certWPtr certWs ⋆ Pcert)
  have hmScan0 :
      (stepStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
      stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo ⋆
      array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topRow ⋆
      array (t := i32) psd0.pCols psdb0.colsUs ⋆ RscanRest) m0 := by
    rw [hTopSplit] at hm0; dsimp only [topRow, RscanRest, RprobSh, RsbSh, RpsdSh]
    unfold Shield at hm0 ⊢; fperm hm0
  have hUnpackScan : ∀ (errC : BitVec 64) (colsCur : List (BitVec 32)) (m' : Mem 64),
      (stepStCells stPtr st0 errC st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
        stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topRow ⋆
        array (t := i32) psd0.pCols colsCur ⋆ RscanRest) m' →
      ((stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        stepStCells stPtr st0 errC st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
        array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ RsbSh ⋆
        stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo ⋆
        array (t := i32) psd0.pCols colsCur ⋆ array64 psd0.pL psdb0.lWs ⋆
        array64 psd0.pLNormHi psdb0.lNormHiWs ⋆ array64 psd0.pRhoEff psdb0.rhoEffWs ⋆
        array64 psd0.pRowErr psdb0.rowErrWs ⋆ array64 psd0.pXtyLo psdb0.xtyLoWs ⋆
        array64 psd0.pXtyHi psdb0.xtyHiWs ⋆ RpsdSh) ⋆
        (array64 certWPtr certWs ⋆ Pcert)) m' := by
    intro errC colsCur m' hm'
    rw [hTopSplit]; dsimp only [topRow, RscanRest] at hm'; unfold Shield at hm'; fperm hm'
  have hFailScan : ∀ (colsCur : List (BitVec 32)) (m' : Mem 64),
      colsCur.length = psd0.mCap.toNat →
      (stepStCells stPtr st0 8#64 st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
        stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topRow ⋆
        array (t := i32) psd0.pCols colsCur ⋆ RscanRest) m' →
      Q (false, ()) m' := by
    intro colsCur m' hcL hm'
    have h1 := hUnpackScan 8#64 colsCur m' hm'
    refine hQ false { st0 with cert := { st0.cert with err_code := 8#64 } } sb0 psd0
      { psdb0 with colsUs := colsCur } m' (l0c1PtEq_refl st0) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsbWf
      (l0c1PsdPtEq_refl psd0)
      (fun _ => by unfold L0C1PsdBufsWf; simp only [hnotLtCap, ↓reduceIte]
                   exact ⟨hcL, hPadL, hLL0, hLNL0, hRhoL0, hRowL0, hXLoL0, hXHiL0, hEtaL⟩)
      ?_ (fun h => nomatch h)
    unfold L0C1PsdOptMem; rw [ite_eq_left hPsdNe]
    have hR := hRejCert (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr { st0 with cert := { st0.cert with err_code := 8#64 } } sb0 ⋆
        L0C1PsdMem psdPtr psd0 { psdb0 with colsUs := colsCur }) m'
    have hR' := hR (by
      unfold L0C1ProbMem L0C1StateMem L0C1PsdMem; simp only [hmCap2, ↓reduceIte]
      rw [probMem_split_step,
        ← stMem_join_step stPtr st0 8#64 st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos,
        ← psdMem_join_step psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo]
      dsimp only [RprobSh, RsbSh, RpsdSh] at h1; unfold Shield at h1; fperm h1)
    fperm hR'
  clear hm0
  refine wp_loop_inv (ts := [i64, i64])
    (fun (mBV, jBV, ()) mJ =>
      ∃ colsCur : List (BitVec 32),
        (stepStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
          stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo ⋆
          array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topRow ⋆
          array (t := i32) psd0.pCols colsCur ⋆ RscanRest) mJ ∧
        colsCur.length = psd0.mCap.toNat ∧
        jBV.toNat ≤ P.p ∧ mBV.toNat ≤ jBV.toNat ∧ mBV.toNat ≤ psd0.mCap.toNat ∧
        (∀ a : Nat, a < mBV.toNat → (colsCur.getD a 0#32).toNat < jBV.toNat) ∧
        (∀ a b : Nat, a < b → b < mBV.toNat →
          (colsCur.getD a 0#32).toNat < (colsCur.getD b 0#32).toNat))
    (fun (_, jBV, ()) _ => P.p - jBV.toNat)
    (fun Js hJs => by
      sym => fsteps; tactic =>
        exact ⟨psdb0.colsUs, hmScan0, hColsL0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
          fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun Js (mBV, jBV, ()) mJ ⟨colsCur, hmJ, hColsL, hjLe, hmLeJ, hmLeCap, hLtJ, hSortJ⟩ ihJ => ?_)
  by_cases hjDone : P.p ≤ jBV.toNat
  · have hjEq : jBV.toNat = P.p := Nat.le_antisymm hjLe hjDone
    rw [hjEq] at hLtJ hmLeJ
    sym =>
      fsteps_nogrp
      tactic =>
        refine wp_join_group (ts := [])
          (fun () mF =>
            (stepStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
              stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo ⋆
              array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topRow ⋆
              array (t := i32) psd0.pCols colsCur ⋆ RscanRest) mF)
          (fun _ () mF hmF => by
            sym => fsteps; tactic => exact hFailScan colsCur _ hColsL (by fperm))
          (fun Jbad hJbad => by
            sym =>
              fsteps_nogrp
              · tactic => exact hmJ
              · tactic => exact hmJ
              · tactic => exact hmJ
              · tactic => exact hFailScan colsCur _ hColsL (by fperm)
              · tactic =>
                  have h2 := bv64_toNat_2; have h512 := bv64_toNat_512
                  have hm2 : 2 ≤ mBV.toNat := by omega
                  have hmLeN : mBV.toNat ≤ P.n := by omega
                  have hm512 : mBV.toNat ≤ l0c1MaxPsdM := by unfold l0c1MaxPsdM; omega
                  have hm1 : (mBV + 1).toNat = mBV.toNat + 1 := bv64_add1_toNat mBV (by omega)
                  have hTriBv : (mBV * (mBV + 1) / 2).toNat = mBV.toNat * (mBV.toNat + 1) / 2 := by
                    have hprod : mBV.toNat * (mBV.toNat + 1) ≤ 512 * 513 :=
                      Nat.mul_le_mul hm512 (Nat.succ_le_succ hm512)
                    simp only [BitVec.toNat_udiv, BitVec.toNat_mul, hm1, h2]
                    rw [Nat.mod_eq_of_lt (by omega)]
                  have hPosFit : st0.curPos.toNat + mBV.toNat +
                      mBV.toNat * (mBV.toNat + 1) / 2 ≤ certWs.length := by
                    have hprod : mBV.toNat * (mBV.toNat + 1) ≤ 512 * 513 :=
                      Nat.mul_le_mul hm512 (Nat.succ_le_succ hm512)
                    have hsum1 : (st0.curPos + mBV).toNat = st0.curPos.toNat + mBV.toNat := by
                      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                    have hsum2 : (st0.curPos + mBV + mBV * (mBV + 1) / 2).toNat =
                        st0.curPos.toNat + mBV.toNat + mBV.toNat * (mBV.toNat + 1) / 2 := by
                      rw [BitVec.toNat_add, hsum1, hTriBv, Nat.mod_eq_of_lt (by omega)]
                    have hle : (st0.curPos + mBV + mBV * (mBV + 1) / 2).toNat ≤ clenW.toNat := by
                      omega
                    omega
                  have hColsLt : ∀ a : Fin mBV.toNat, (colsCur.getD a.val 0#32).toNat < P.p :=
                    fun a => hLtJ a.val a.isLt
                  have hSorted : SortedCols (fun a : Fin mBV.toNat =>
                      ⟨(colsCur.getD a.val 0#32).toNat, hColsLt a⟩) :=
                    fun a b hab => hSortJ a.val b.val hab b.isLt
                  have hmY2 := hUnpackScan st0.cert.err_code colsCur mJ hmJ
                  fsplit_wp (step_psd_y2_wp hSubLo hMulHi hDivHi hSqrtHi hNorm hDot hCheckSdd
                    hVal hclenEq hclen58 hsbWf hFlag hPsdNe hSpPos hTc0 hCsN hCn0 hmCapLe
                    hm2 hmLeCap hmLeN hmLeJ hm512 hPosFit hy2Inv0 hColsL hPadL hLL0 hLNL0
                    hRhoL0 hRowL0 hXLoL0 hXHiL0 hEtaL hColsLt hSorted hRejCert hmY2 hQ))
  · have hjLt : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone
    have hj1 := bv64_add1_toNat jBV (by unfold l0c1MaxP at hpM; omega)
    have hjLtTop : jBV.toNat < topRow.length := hTopRowL ▸ Nat.lt_of_lt_of_le hjLt hStrGeP
    sym =>
      fsteps_nogrp
      tactic =>
        refine wp_join_group (ts := [i64])
          (fun (mNext, ()) mN1 =>
            ∃ colsNext : List (BitVec 32),
              (stepStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
                stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo ⋆
                array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topRow ⋆
                array (t := i32) psd0.pCols colsNext ⋆ RscanRest) mN1 ∧
              colsNext.length = psd0.mCap.toNat ∧
              mNext.toNat ≤ jBV.toNat + 1 ∧ mNext.toNat ≤ psd0.mCap.toNat ∧
              (∀ a : Nat, a < mNext.toNat → (colsNext.getD a 0#32).toNat < jBV.toNat + 1) ∧
              (∀ a b : Nat, a < b → b < mNext.toNat →
                (colsNext.getD a 0#32).toNat < (colsNext.getD b 0#32).toNat))
          (fun _ (mNext, ()) mN1 ⟨colsNext, hmN1, hcL, hmLeJ1, hmLeCap1, hLt1, hSort1⟩ => by
            sym =>
              fsteps
              · tactic => rw [hj1]; exact n_sub_succ_lt hjLt
              · tactic =>
                  exact ⟨colsNext, hmN1, hcL, hj1 ▸ hjLt, hj1 ▸ hmLeJ1, hmLeCap1,
                    hj1 ▸ hLt1, hSort1⟩)
          (fun Jstep hJstep => by
            sym =>
              fsteps
              · tactic => exact hFailScan colsCur _ hColsL (by fperm)
              · tactic =>
                  have hmLtCap : mBV.toNat < psd0.mCap.toNat := by omega
                  have hm1 := bv64_add1_toNat mBV
                    (by have := l0c1PsdMc_le_max P.n P.p; unfold l0c1MaxPsdM at this; omega)
                  have hj32 : (BitVec.truncate 32 jBV).toNat = jBV.toNat :=
                    trunc32_toNat_of_lt (by unfold l0c1MaxP at hpM; omega)
                  refine ⟨colsCur.set mBV.toNat (BitVec.truncate 32 jBV), by subst_vars; fperm!,
                    by simp [hColsL], by rw [hm1]; omega, hm1 ▸ hmLtCap, ?_, ?_⟩
                  · intro a ha
                    rw [hm1] at ha
                    rw [list_set_getD_eq _ _ _ _ _ (hColsL ▸ hmLtCap)]
                    by_cases ham : a = mBV.toNat
                    · simp only [ham, ↓reduceIte, hj32]; omega
                    · simp only [ham, ↓reduceIte]
                      exact Nat.lt_succ_of_lt (hLtJ a (n_lt_succ_ne ha ham))
                  · intro a b hab hb
                    rw [hm1] at hb
                    rw [list_set_getD_eq _ _ _ _ _ (hColsL ▸ hmLtCap),
                      list_set_getD_eq _ _ _ _ _ (hColsL ▸ hmLtCap)]
                    by_cases hbm : b = mBV.toNat
                    · have ham : a ≠ mBV.toNat := by omega
                      simp only [hbm, ham, ↓reduceIte, hj32]
                      exact hLtJ a (by omega)
                    · have hbLt : b < mBV.toNat := n_lt_succ_ne hb hbm
                      have ham : a ≠ mBV.toNat := by omega
                      simp only [hbm, ham, ↓reduceIte]
                      exact hSortJ a b hab hbLt
              · tactic =>
                  exact ⟨colsCur, hmJ, hColsL, by omega, hmLeCap,
                    fun a ha => Nat.lt_succ_of_lt (hLtJ a ha), hSortJ⟩)

/-! ### Top-Level WP: `l0c1_step_node_psd_wp` -/

public section

theorem l0c1_step_node_psd_wp {Γ : Env}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hCheckSdd : Γ.Has "l0c1_psd_check_sdd" l0c1PsdCheckSddSpec) :
    ∀ xs m Q X, l0c1StepNodePsdSpec xs m Q X →
      Func.wp Γ l0c1_step_node_psd_body xs m Q X := by
  rintro ⟨probPtr, certWPtr, clenW, stPtr, psdPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, certWs, st0, sb0, psd0, psdb0, R, hm0, hCertRo, hVal, hclenEq, hclen58,
     hPosLeClen, hsbWf, hStrEq, hSpLe, hMdLe, hCsN, hCn0, hPsdPre, hQ⟩
  unfold Func.wp l0c1_step_node_psd_body
  have hFailNoPsd : ∀ mF,
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr { st0 with cert := { st0.cert with err_code := 8#64 } } sb0 ⋆
        L0C1PsdOptMem psdPtr psd0 psdb0 ⋆ R) mF →
      Q (false, ()) mF := fun mF hmF =>
    hQ false { st0 with cert := { st0.cert with err_code := 8#64 } } sb0 psd0 psdb0 mF
      (l0c1PtEq_refl st0) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsbWf
      (l0c1PsdPtEq_refl psd0) (fun hne => (hPsdPre hne).2.1) hmF (fun h => nomatch h)
  by_cases hPsdNull : psdPtr = 0#64
  · let RnullSh : Mem 64 → Prop :=
      Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
        array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
        array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
        array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
        array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
        array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ L0C1PsdOptMem psdPtr psd0 psdb0 ⋆ R)
    have hmNull : (stepProbCells probPtr ps ⋆
        stepStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
        RnullSh) mem := by
      unfold L0C1ProbMem L0C1StateMem at hm0
      rw [probMem_split_step, stMem_split_step] at hm0
      dsimp only [RnullSh]; unfold Shield; fperm hm0
    have hPackNull : ∀ mF,
        (stepProbCells probPtr ps ⋆
          stepStCells stPtr st0 8#64 st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆ RnullSh) mF →
        Q (false, ()) mF := by
      intro mF hmF
      refine hFailNoPsd mF ?_
      unfold L0C1ProbMem L0C1StateMem
      rw [probMem_split_step,
        ← stMem_join_step stPtr st0 8#64 st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos]
      dsimp only [RnullSh] at hmF; unfold Shield at hmF; fperm hmF
    clear hm0
    sym =>
      fsteps
      tactic => exact hPackNull _ (by fperm)
  · have hPsdNe : psdPtr ≠ 0#64 := hPsdNull
    obtain ⟨hmCapLe, hpsdbWf, hPsdInv0⟩ := hPsdPre hPsdNe
    unfold L0C1PsdOptMem at hm0; rw [ite_eq_left hPsdNe] at hm0
    let RprobSh : Mem 64 → Prop :=
      Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)
    let RsbSh : Mem 64 → Prop :=
      Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
        array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
        array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
        array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
    let RpsdBack : Mem 64 → Prop :=
      Shield (if 2 ≤ psd0.mCap.toNat then
        array (t := i32) psd0.pCols psdb0.colsUs ⋆
        array (t := i8) (psd0.pCols + BitVec.ofNat 64 (4 * psd0.mCap.toNat)) psdb0.colsPadBs ⋆
        array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
        array64 psd0.pRhoEff psdb0.rhoEffWs ⋆ array64 psd0.pRowErr psdb0.rowErrWs ⋆
        array64 psd0.pXtyLo psdb0.xtyLoWs ⋆ array64 psd0.pXtyHi psdb0.xtyHiWs ⋆
        array64 psd0.pEtaBuf psdb0.etaBufWs
       else emp)
    have hm1 : (stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        stepStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
        array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ RsbSh ⋆
        stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo ⋆
        RpsdBack ⋆ R) mem := by
      unfold L0C1ProbMem L0C1StateMem L0C1PsdMem at hm0
      rw [probMem_split_step, stMem_split_step, psdMem_split_step] at hm0
      dsimp only [RprobSh, RsbSh, RpsdBack]; unfold Shield; fperm hm0
    have hFailHdr : ∀ mF,
        (stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
          stepStCells stPtr st0 8#64 st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
          array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
          array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ RsbSh ⋆
          stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo ⋆
          RpsdBack ⋆ R) mF →
        Q (false, ()) mF := by
      intro mF hmF
      refine hFailNoPsd mF ?_
      unfold L0C1PsdOptMem; rw [ite_eq_left hPsdNe]
      unfold L0C1ProbMem L0C1StateMem L0C1PsdMem
      rw [probMem_split_step,
        ← stMem_join_step stPtr st0 8#64 st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos,
        ← psdMem_join_step psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo]
      dsimp only [RprobSh, RsbSh, RpsdBack] at hmF; unfold Shield at hmF; fperm hmF
    clear hm0
    sym =>
      fsteps_nogrp
      tactic =>
        refine wp_join_group (ts := [])
          (fun () mF =>
            (stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
              stepStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
              array64 st0.pColNormHi sb0.colNormHiWs ⋆
              array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
              array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ RsbSh ⋆
              stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m psd0.y2Ok psd0.y2Lo ⋆
              RpsdBack ⋆ R) mF)
          (fun _ () mF hmF => by
            sym => fsteps; tactic => exact hFailHdr _ (by fperm))
          (fun Jhdr hJhdr => by
            sym =>
              fsteps_nogrp
              · tactic => exact hm1
              · tactic => exact hm1
              · tactic => exact hm1
              · tactic => exact hm1
              · tactic => exact hm1
              · tactic =>
                  have hFlag : l0c1HasNodePsd st0.flags = true := by
                    unfold l0c1HasNodePsd l0c1FlagNodePsd
                    have hne : (st0.flags &&& 64#64) ≠ 0#64 := by assumption
                    exact bne_iff_ne.mpr hne
                  have hSpPos : 0 < st0.sp.toNat := by
                    have hne : st0.sp ≠ 0#64 := by assumption
                    have : st0.sp.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
                    omega
                  have hTc0 : st0.tileCnt = 0#64 := by assumption
                  have h2 := bv64_toNat_2
                  have hmCap2 : 2 ≤ psd0.mCap.toNat := by omega
                  let RpsdSh : Mem 64 → Prop :=
                    Shield (array (t := i8)
          (psd0.pCols + BitVec.ofNat 64 (4 * psd0.mCap.toNat)) psdb0.colsPadBs ⋆
                      array64 psd0.pEtaBuf psdb0.etaBufWs)
                  have hmExp : ((stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆
                      array64 ps.pY pb.yWs ⋆ RprobSh ⋆
                      stepStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo
                        st0.cert.tmp_hi st0.curPos ⋆
                      array64 st0.pColNormHi sb0.colNormHiWs ⋆
                      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
                      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ RsbSh ⋆
                      stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m
                        psd0.y2Ok psd0.y2Lo ⋆
                      array (t := i32) psd0.pCols psdb0.colsUs ⋆
                      array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
                      array64 psd0.pRhoEff psdb0.rhoEffWs ⋆
                      array64 psd0.pRowErr psdb0.rowErrWs ⋆
                      array64 psd0.pXtyLo psdb0.xtyLoWs ⋆
                      array64 psd0.pXtyHi psdb0.xtyHiWs ⋆ RpsdSh) ⋆ R) mem := by
                    dsimp only [RpsdBack] at hm1; unfold Shield at hm1
                    simp only [hmCap2, ↓reduceIte] at hm1
                    dsimp only [RpsdSh]; unfold Shield; fperm hm1
                  obtain ⟨Pcert, hmCert, hRejCert⟩ := norm_ro_split hmExp hCertRo
                  fsplit_wp (step_psd_scan_wp hSubLo hMulHi hDivHi hSqrtHi hNorm hDot
                    hCheckSdd hVal hclenEq hclen58 hPosLeClen hsbWf hStrEq hSpLe hMdLe
                    hFlag hPsdNe hSpPos hTc0 hCsN hCn0 hmCap2 hmCapLe hpsdbWf hPsdInv0.1
                    hRejCert hmCert hQ))

end

#assert_std3 l0c1_psd_extra_bytes_wp
#assert_std3 l0c1_psd_init_wp
#assert_std3 l0c1_psd_check_sdd_wp
#assert_std3 l0c1_step_node_psd_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdInit
