/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.ShellExport
public import LeanQbe.T.Examples.BRep.Spec.ShellExport
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# FrameCalc V2 WP Proofs & Watertight Mesh Theorems for Stage 2b `ShellExport`
  (`BRep/Proofs/ShellExportWp.lean`)

Verifies all `3` pure-GPR dual-arch Stage-2b export guard functions in `BRep/Src/ShellExport.lean`
(`<= std3`, `0 sorry`, `#assert_std3`):
* `triMeshWatertight_zero_naked_edges`: every directed edge `(u, v)` has a unique
  oppositely-directed twin `(v, u)` in a fixed-point-free involution (zero naked edges!).
* `brep_check_export_loops_wp` (`1`)
* `brep_check_mesh_watertight_wp` (`2`)
* `brep_check_uv_tris_jacobian_wp` (`3`)
* `brepShellExportSegCert : SegCert brepTier0Specs brepShellExport_fns brepShellExportSpecs`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.ShellExport
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Pure Topological Corollary: Zero Naked Edges (`<= std3`) -/

/-- A `TriMeshWatertight` mesh has **0 naked edges**: every directed half-edge `e` pairs with
a distinct oppositely-directed half-edge `tw ≠ e` in a different triangle whose own twin is `e`
with distinct opposite vertices (excluding 2-triangle pancakes), and every triangle has 3 distinct
in-bounds vertices (`0` degenerate triangles). -/
public theorem triMeshWatertight_zero_naked_edges {nVerts : Nat}
    {tris : List TriIdxModel} {twins : List Nat}
    (hW : TriMeshWatertight nVerts tris twins) :
    ∀ (e : Nat), e < 3 * tris.length →
      ∃ tw : Nat, tw < 3 * tris.length ∧ tw ≠ e ∧ twins.getD tw 0 = e ∧
        triHeSrc (tris.getD (tw / 3) default) (tw % 3) =
          triHeDst (tris.getD (e / 3) default) (e % 3) ∧
        triHeDst (tris.getD (tw / 3) default) (tw % 3) =
          triHeSrc (tris.getD (e / 3) default) (e % 3) := by
  intro e he
  obtain ⟨hLt, hNe, _, hInv, hSD, hDS, _⟩ := hW.2.2.2.2.2 e he
  exact ⟨twins.getD e 0, hLt, hNe, hInv, hSD, hDS⟩

#assert_std3 triMeshWatertight_zero_naked_edges

/-! ## 2. Private Load & BitVec Helpers -/

private theorem bv32_zext64_toNat_se (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem wp_load32_se {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load64_se {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem bv64_mul_eq (base i : BitVec 64) (c : Nat) :
    base + i * BitVec.ofNat 64 c = base + BitVec.ofNat 64 (c * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm,
    Nat.mod_mul_mod]

private theorem bv64_mul16_eq (base i : BitVec 64) :
    base + i * (16 : BitVec 64) = base + BitVec.ofNat 64 (16 * i.toNat) :=
  bv64_mul_eq base i 16

private theorem bv64_mul4_eq (base i : BitVec 64) :
    base + i * (4 : BitVec 64) = base + BitVec.ofNat 64 (4 * i.toNat) :=
  bv64_mul_eq base i 4

private theorem bv64_mul48_eq (base i : BitVec 64) :
    base + i * (48 : BitVec 64) = base + BitVec.ofNat 64 (48 * i.toNat) :=
  bv64_mul_eq base i 48

private theorem bv64_zext32_eq_iff_se {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 a) =
      BitVec.zeroExtend 64 (BitVec.ofNat 32 b)) ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_se a ha, bv32_zext64_toNat_se b hb] at this
    exact this
  · intro h; subst h; rfl

private theorem getD_eq_getElem_se {α : Type} [Inhabited α] (xs : List α) (i : Nat)
    (hi : i < xs.length) : xs.getD i default = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem bv64_ofInt_toInt_i64 (x : Int) (hxLo : -(2 ^ 63 : Int) ≤ x) (hxHi : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  dsimp only
  split <;> omega

private theorem bv64_ofInt_toInt_se (x : Int) (hx : x.natAbs < 2 ^ 60) :
    (BitVec.ofInt 64 x).toInt = x :=
  bv64_ofInt_toInt_i64 x (by omega) (by omega)

private theorem bv64_natAbs_lt_2_60 (x : Int) (hxLo : -(2 ^ 63 : Int) ≤ x) (hxHi : x < 2 ^ 63)
    (hGuard : ¬ (2305843009213693950 : BitVec 64).toNat <
      ((BitVec.ofInt 64 x).toNat + (1152921504606846975 : BitVec 64).toNat) % 2 ^ 64) :
    x.natAbs < 2 ^ 60 := by
  have hOfI : (BitVec.ofInt 64 x).toInt = x := bv64_ofInt_toInt_i64 x hxLo hxHi
  have hOfNat : (BitVec.ofInt 64 x).toNat =
      if 0 ≤ x then x.toNat else (x + 2 ^ 64).toNat := by
    have hcond := BitVec.toInt_eq_toNat_cond (x := BitVec.ofInt 64 x)
    rw [hOfI] at hcond
    have hlt := (BitVec.ofInt 64 x).isLt
    split at hcond <;> split <;> omega
  have hOff : (1152921504606846975 : BitVec 64).toNat = 1152921504606846975 := rfl
  have hSpan : (2305843009213693950 : BitVec 64).toNat = 2305843009213693950 := rfl
  rw [hOff, hSpan, hOfNat] at hGuard
  split at hGuard <;> omega

private theorem bv64_toInt_eq_one_or_neg_one (w : BitVec 64)
    (h : w = 1#64 ∨ w = BitVec.ofInt 64 (-1)) :
    w.toInt = 1 ∨ w.toInt = -1 := by
  rcases h with rfl | rfl
  · exact Or.inl (by decide)
  · exact Or.inr (by decide)

/-! ## 3. `brep_check_export_loops_wp` (`1`) -/

public theorem brep_check_export_loops_wp (Γ : Env) :
    ∀ xs m Q X, brepCheckExportLoopsSpec xs m Q X →
      Func.wp Γ brep_check_export_loops.body xs m Q X := by
  dsimp [brep_check_export_loops]
  rintro ⟨loopsPtr, nBv, ⟨⟩⟩ m Q X ⟨loops, rfl, ⟨hLen, hArr⟩, hQ⟩
  have hLen64 : (BitVec.ofNat 64 loops.length).toNat = loops.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp brep_check_export_loops_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => intro h; exact absurd h (by decide)
    · ftactic =>
      have hLoopsPos : 0 < loops.length := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 loops.length ≠ 0#64 := by assumption
        have hz : loops.length = 0 := by omega
        exact hne (by simp [hz])
      floop_inv
        (inv := fun (i, ()) ml =>
          ml = m ∧ i.toNat ≤ loops.length ∧
          ∀ (k : Nat), k < i.toNat → ∀ (hk : k < loops.length),
            exportLoopValid (loops[k]'hk))
        (μ := fun (i, ()) => loops.length - i.toNat)
      · fjump
        have h0 : (0 : BitVec 64).toNat = 0 := rfl
        exact ⟨rfl, Nat.zero_le _, fun k hk _ => by omega⟩
      · rename_i ih hiLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < loops.length := by
                have : i.toNat < (BitVec.ofNat 64 loops.length).toNat := by assumption
                omega
              have hi1Nat : (i + 1#64).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hLp := hArr i.toNat hiLt
              rw [← bv64_mul16_eq] at hLp
              rcases hLp with ⟨hSk, hNs, hIo, _hFl, lSk, lNs, lIo, _lFl⟩
              apply wp_load32_se lSk; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_se lNs; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_se lIo
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic => intro h; exact absurd h (by decide)
                · ftactic => exact Or.inr rfl
                · ftactic => intro h; exact absurd h (by decide)
                · ftactic =>
                  have hIoLe1 : (loops[i.toNat]'hiLt).isOuter ≤ 1 := by
                    have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
                  have hSkNe0 : (loops[i.toNat]'hiLt).surfKind ≠ 0 := by
                    have hne : ¬ BitVec.zeroExtend 64
                        (BitVec.ofNat 32 (loops[i.toNat]'hiLt).surfKind) = 0 := by assumption
                    intro h0; apply hne; apply BitVec.eq_of_toNat_eq
                    rw [bv32_zext64_toNat_se _ hSk, h0]; rfl
                  apply wp_join_group (ts := [])
                    (P := fun _ ml => m = ml ∧ exportLoopValid (loops[i.toNat]'hiLt))
                  · rintro _J0 ⟨⟩ ml ⟨rfl, hCur⟩
                    dsimp only [Blocks.get]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          change loops.length - (i + 1#64).toNat < loops.length - i.toNat; omega
                      · ftactic =>
                          refine ⟨rfl, by change (i + 1#64).toNat ≤ _; omega, fun k hk hkL => ?_⟩
                          change k < (i + 1#64).toNat at hk
                          by_cases hkeq : k = i.toNat
                          · subst hkeq; exact hCur
                          · exact hPrev k (by omega) hkL
                  · intro J0 hJ0
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic => intro h; exact absurd h (by decide)
                      · ftactic =>
                          have hSk1 : (loops[i.toNat]'hiLt).surfKind = 1 := by
                            have heq : BitVec.zeroExtend 64
                                (BitVec.ofNat 32 (loops[i.toNat]'hiLt).surfKind) = 1 := by
                              assumption
                            have := congrArg BitVec.toNat heq
                            rw [bv32_zext64_toNat_se _ hSk] at this; simpa using this
                          have hNs3 : 3 ≤ (loops[i.toNat]'hiLt).nSegs := by
                            have h3 : (3 : BitVec 64).toNat = 3 := rfl; omega
                          exact ⟨rfl, ⟨hIoLe1, hSkNe0, by simp [hSk1, hNs3]⟩⟩
                      · ftactic => exact Or.inr rfl
                      · ftactic => intro h; exact absurd h (by decide)
                      · ftactic =>
                          have hSkNe1 : (loops[i.toNat]'hiLt).surfKind ≠ 1 := by
                            have hne : ¬ BitVec.zeroExtend 64
                                (BitVec.ofNat 32 (loops[i.toNat]'hiLt).surfKind) = 1 := by
                              assumption
                            intro h1; apply hne; apply BitVec.eq_of_toNat_eq
                            rw [bv32_zext64_toNat_se _ hSk, h1]; rfl
                          have hNs2 : 2 ≤ (loops[i.toNat]'hiLt).nSegs := by
                            have h2 : (2 : BitVec 64).toNat = 2 := rfl; omega
                          exact ⟨rfl, ⟨hIoLe1, hSkNe0, by simp [hSkNe1, hNs2]⟩⟩
          · ftactic => exact Or.inl rfl
          · ftactic =>
              intro _
              have hEnd : i.toNat = loops.length := by
                have : ¬ i.toNat < (BitVec.ofNat 64 loops.length).toNat := by assumption
                omega
              exact ⟨hLoopsPos, fun k hk => hPrev k (by omega) hk⟩

#assert_std3 brep_check_export_loops_wp

/-! ## 4. `brep_check_mesh_watertight_wp` (`2`) -/

private theorem bv64_udiv3_toNat (x : BitVec 64) :
    (x / (3 : BitVec 64)).toNat = x.toNat / 3 := by
  rw [BitVec.toNat_udiv]; rfl

private def MeshEdgeOk (tris : List TriIdxModel) (twins : List Nat) (e : Nat) : Prop :=
  let tw := twins.getD e 0
  tw < 3 * tris.length ∧ tw ≠ e ∧ tw / 3 ≠ e / 3 ∧ twins.getD tw 0 = e ∧
  triHeSrc (tris.getD (tw / 3) default) (tw % 3) =
    triHeDst (tris.getD (e / 3) default) (e % 3) ∧
  triHeDst (tris.getD (tw / 3) default) (tw % 3) =
    triHeSrc (tris.getD (e / 3) default) (e % 3) ∧
  triHeOther (tris.getD (tw / 3) default) (tw % 3) ≠
    triHeOther (tris.getD (e / 3) default) (e % 3) ∧
  (∀ (j : Nat), j < 3 * tris.length → j ≠ e →
    ¬ (triHeSrc (tris.getD (j / 3) default) (j % 3) =
         triHeSrc (tris.getD (e / 3) default) (e % 3) ∧
       triHeDst (tris.getD (j / 3) default) (j % 3) =
         triHeDst (tris.getD (e / 3) default) (e % 3)))

private theorem bv64_ne_toNat_se {a b : BitVec 64} (h : a ≠ b) : a.toNat ≠ b.toNat :=
  fun heq => h (BitVec.eq_of_toNat_eq heq)

private theorem mesh_edge_uniq_step {tris : List TriIdxModel} {jt e src dst : Nat}
    (hjtLt : jt < tris.length)
    (hPrev : ∀ j : Nat, j < 3 * jt → j ≠ e →
      ¬ (triHeSrc (tris.getD (j / 3) default) (j % 3) = src ∧
         triHeDst (tris.getD (j / 3) default) (j % 3) = dst))
    (h0 : 3 * jt ≠ e → ¬ ((tris[jt]'hjtLt).v0 = src ∧ (tris[jt]'hjtLt).v1 = dst))
    (h1 : 3 * jt + 1 ≠ e → ¬ ((tris[jt]'hjtLt).v1 = src ∧ (tris[jt]'hjtLt).v2 = dst))
    (h2 : 3 * jt + 2 ≠ e → ¬ ((tris[jt]'hjtLt).v2 = src ∧ (tris[jt]'hjtLt).v0 = dst)) :
    ∀ j : Nat, j < 3 * (jt + 1) → j ≠ e →
      ¬ (triHeSrc (tris.getD (j / 3) default) (j % 3) = src ∧
         triHeDst (tris.getD (j / 3) default) (j % 3) = dst) := by
  intro j hj hjNe
  by_cases hlt : j < 3 * jt
  · exact hPrev j hlt hjNe
  · have hdiv : j / 3 = jt := by omega
    rw [hdiv, getD_eq_getElem_se tris jt hjtLt]
    have hmod : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · rw [hm]; exact h0 (by omega)
    · rw [hm]; exact h1 (by omega)
    · rw [hm]; exact h2 (by omega)

private theorem meshEdgeOk_step {tris : List TriIdxModel} {twins : List Nat}
    {t2 k twVal : Nat} (ht2Lt : t2 < tris.length) (hkLt : k < 3)
    (hTwLen : twins.length = 3 * tris.length)
    (hTwVal : twVal = twins[3 * t2 + k]'(by omega))
    (hTwLt : twVal < 3 * tris.length) (hTwNe : twVal ≠ 3 * t2 + k)
    (hTwTNe : twVal / 3 ≠ t2) (hTwInv : twins[twVal]'(by omega) = 3 * t2 + k)
    (hTwTLt : twVal / 3 < tris.length)
    (hSrcDst : triHeSrc (tris[twVal / 3]'hTwTLt) (twVal % 3) =
      triHeDst (tris[t2]'ht2Lt) k)
    (hDstSrc : triHeDst (tris[twVal / 3]'hTwTLt) (twVal % 3) =
      triHeSrc (tris[t2]'ht2Lt) k)
    (hOthDiff : triHeOther (tris[twVal / 3]'hTwTLt) (twVal % 3) ≠
      triHeOther (tris[t2]'ht2Lt) k)
    (hUniq : ∀ j : Nat, j < 3 * tris.length → j ≠ 3 * t2 + k →
      ¬ (triHeSrc (tris.getD (j / 3) default) (j % 3) = triHeSrc (tris[t2]'ht2Lt) k ∧
         triHeDst (tris.getD (j / 3) default) (j % 3) = triHeDst (tris[t2]'ht2Lt) k)) :
    MeshEdgeOk tris twins (3 * t2 + k) := by
  have hTwGetD : twins.getD (3 * t2 + k) 0 = twVal := by
    rw [hTwVal]; exact getD_eq_getElem_se twins (3 * t2 + k) (by omega)
  have hTwInvGetD : twins.getD twVal 0 = 3 * t2 + k := by
    rw [← hTwInv]; exact getD_eq_getElem_se twins twVal (by omega)
  have heDiv : (3 * t2 + k) / 3 = t2 := by omega
  have heMod : (3 * t2 + k) % 3 = k := by omega
  unfold MeshEdgeOk
  simp only [hTwGetD, hTwInvGetD, heDiv, heMod]
  rw [getD_eq_getElem_se tris (twVal / 3) hTwTLt, getD_eq_getElem_se tris t2 ht2Lt]
  exact ⟨hTwLt, hTwNe, hTwTNe, trivial, hSrcDst, hDstSrc, hOthDiff, hUniq⟩

private theorem tri_sel_eq1 {tr : TriIdxModel} {k : Nat} (hv0 : tr.v0 < 2 ^ 32)
    (hv1 : tr.v1 < 2 ^ 32) (hv2 : tr.v2 < 2 ^ 32) (hk : k = 1) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v1)).toNat = triHeSrc tr k ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v2)).toNat = triHeDst tr k ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v0)).toNat = triHeOther tr k := by
  simp [hk, triHeSrc, triHeDst, triHeOther,
    bv32_zext64_toNat_se _ hv0, bv32_zext64_toNat_se _ hv1, bv32_zext64_toNat_se _ hv2]

private theorem tri_sel_eq2 {tr : TriIdxModel} {k : Nat} (hv0 : tr.v0 < 2 ^ 32)
    (hv1 : tr.v1 < 2 ^ 32) (hv2 : tr.v2 < 2 ^ 32) (hk : k = 2) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v2)).toNat = triHeSrc tr k ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v0)).toNat = triHeDst tr k ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v1)).toNat = triHeOther tr k := by
  simp [hk, triHeSrc, triHeDst, triHeOther,
    bv32_zext64_toNat_se _ hv0, bv32_zext64_toNat_se _ hv1, bv32_zext64_toNat_se _ hv2]

private theorem tri_sel_eq0 {tr : TriIdxModel} {k : Nat} (hv0 : tr.v0 < 2 ^ 32)
    (hv1 : tr.v1 < 2 ^ 32) (hv2 : tr.v2 < 2 ^ 32) (hk : k = 0) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v0)).toNat = triHeSrc tr k ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v1)).toNat = triHeDst tr k ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v2)).toNat = triHeOther tr k := by
  simp [hk, triHeSrc, triHeDst, triHeOther,
    bv32_zext64_toNat_se _ hv0, bv32_zext64_toNat_se _ hv1, bv32_zext64_toNat_se _ hv2]

private theorem mesh_edge_check_not_eq {u v src dst : Nat} {idxBv eBv srcBv dstBv : BitVec 64}
    (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) (hSrc : srcBv.toNat = src) (hDst : dstBv.toNat = dst)
    (hDisj : idxBv = eBv ∨
      BitVec.zeroExtend 64 (BitVec.ofNat 32 u) ≠ srcBv ∨
      BitVec.zeroExtend 64 (BitVec.ofNat 32 v) ≠ dstBv) :
    idxBv.toNat ≠ eBv.toNat → ¬ (u = src ∧ v = dst) := by
  intro hIdx ⟨hU, hV⟩
  rcases hDisj with hE | hNeU | hNeV
  · exact hIdx (congrArg BitVec.toNat hE)
  · exact hNeU (BitVec.eq_of_toNat_eq (by rw [bv32_zext64_toNat_se _ hu, hSrc, hU]))
  · exact hNeV (BitVec.eq_of_toNat_eq (by rw [bv32_zext64_toNat_se _ hv, hDst, hV]))

private theorem zext32_ne_to_nat_se {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : ¬ BitVec.zeroExtend 64 (BitVec.ofNat 32 a) =
      BitVec.zeroExtend 64 (BitVec.ofNat 32 b)) : a ≠ b :=
  fun he => h ((bv64_zext32_eq_iff_se ha hb).mpr he)

private theorem twin_rem3_toNat {twBv : BitVec 64} {twVal : Nat} (hBv : twBv.toNat = twVal)
    (hLt : twVal < 2 ^ 60) :
    (twBv / (3 : BitVec 64)).toNat = twVal / 3 ∧
    (twBv - (twBv / (3 : BitVec 64)) * (3 : BitVec 64)).toNat = twVal % 3 := by
  have hDiv : (twBv / (3 : BitVec 64)).toNat = twVal / 3 := by rw [bv64_udiv3_toNat, hBv]
  have h3t : ((twBv / (3 : BitVec 64)) * (3 : BitVec 64)).toNat = 3 * (twVal / 3) := by
    rw [BitVec.toNat_mul, hDiv, show (3 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨hDiv, ?_⟩
  rw [BitVec.toNat_sub, hBv, h3t]; omega

private theorem tw_lt_3n_of_not_le {n tw : Nat} (hn : n ≤ 0x15555555) (htw : tw < 2 ^ 32)
    (hc : ¬ n % 2 ^ 64 * (3 : BitVec 64).toNat % 2 ^ 64 ≤ tw % 2 ^ 32 % 2 ^ 64) :
    tw < 3 * n := by
  rw [show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n * 3 < 2 ^ 64), Nat.mod_eq_of_lt htw,
    Nat.mod_eq_of_lt (by omega : tw < 2 ^ 64)] at hc
  omega

set_option maxHeartbeats 1600000 in
public theorem brep_check_mesh_watertight_wp (Γ : Env) :
    ∀ xs m Q X, brepCheckMeshWatertightSpec xs m Q X →
      Func.wp Γ brep_check_mesh_watertight.body xs m Q X := by
  dsimp [brep_check_mesh_watertight]
  rintro ⟨trisPtr, twinsPtr, nTrisBv, nVertsBv, ⟨⟩⟩ m Q X
    ⟨tris, twins, rfl, hTwLen, ⟨hTriLen, hTriArr⟩, ⟨hTwLen58, hTwArr⟩, hQ⟩
  have hTriLen64 : (BitVec.ofNat 64 tris.length).toNat = tris.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp brep_check_mesh_watertight_body
  sym =>
    fsteps_nogrp
    all_goals try (ftactic =>
      first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
    ftactic =>
      have hTrisPos : 0 < tris.length := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 tris.length ≠ 0#64 := by assumption
        have hz : tris.length = 0 := by omega
        exact hne (by simp [hz])
      have hTrisMax : tris.length ≤ 0x15555555 := by
        have hc : ¬ (0x15555555 : BitVec 64).toNat < (BitVec.ofNat 64 tris.length).toNat := by
          assumption
        have hM : (0x15555555 : BitVec 64).toNat = 0x15555555 := rfl
        rw [hTriLen64, hM] at hc; omega
      have hVertsGe3 : 3 ≤ nVertsBv.toNat := by
        have hc : ¬ nVertsBv.toNat < (3 : BitVec 64).toNat := by assumption
        have h3 : (3 : BitVec 64).toNat = 3 := rfl; omega
      -- Pass 1: verify all triangles have in-bounds distinct vertices
      floop_inv
        (inv := fun (t, ()) ml =>
          ml = m ∧ t.toNat ≤ tris.length ∧
          ∀ (j : Nat), j < t.toNat → ∀ (hj : j < tris.length),
            let tr := tris[j]'hj
            tr.v0 < nVertsBv.toNat ∧ tr.v1 < nVertsBv.toNat ∧ tr.v2 < nVertsBv.toNat ∧
            tr.v0 ≠ tr.v1 ∧ tr.v1 ≠ tr.v2 ∧ tr.v2 ≠ tr.v0)
        (μ := fun (t, ()) => tris.length - t.toNat)
      · fjump
        have h0 : (0 : BitVec 64).toNat = 0 := rfl
        exact ⟨rfl, Nat.zero_le _, fun j hj _ => by omega⟩
      · rename_i ih1 htLe1 hTrisOk1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have htLt : t.toNat < tris.length := by
                have : t.toNat < (BitVec.ofNat 64 tris.length).toNat := by assumption
                omega
              have ht1Nat : (t + 1#64).toNat = t.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hTr := hTriArr t.toNat htLt
              rw [← bv64_mul16_eq] at hTr
              rcases hTr with ⟨hv0, hv1, hv2, lv0, lv1, lv2⟩
              apply wp_load32_se lv0; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_se lv1; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_se lv2
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                · ftactic =>
                    change tris.length - (t + 1#64).toNat < tris.length - t.toNat; omega
                · ftactic =>
                    have h01 := zext32_ne_to_nat_se hv0 hv1 (by assumption)
                    have h12 := zext32_ne_to_nat_se hv1 hv2 (by assumption)
                    have h20 := zext32_ne_to_nat_se hv2 hv0 (by assumption)
                    refine ⟨rfl, by change (t + 1#64).toNat ≤ _; omega, fun j hj hjL => ?_⟩
                    change j < (t + 1#64).toNat at hj
                    by_cases hjeq : j = t.toNat
                    · subst hjeq; exact ⟨by omega, by omega, by omega, h01, h12, h20⟩
                    · exact hTrisOk1 j (by omega) hjL
          · ftactic =>
              have hAllTrisOk : ∀ (j : Nat) (hj : j < tris.length),
                  let tr := tris[j]'hj
                  tr.v0 < nVertsBv.toNat ∧ tr.v1 < nVertsBv.toNat ∧ tr.v2 < nVertsBv.toNat ∧
                  tr.v0 ≠ tr.v1 ∧ tr.v1 ≠ tr.v2 ∧ tr.v2 ≠ tr.v0 := by
                have hEnd : t.toNat = tris.length := by
                  have : ¬ t.toNat < (BitVec.ofNat 64 tris.length).toNat := by assumption
                  omega
                intro j hj; exact hTrisOk1 j (by omega) hj
              sym =>
                fsteps_nogrp
                ftactic =>
                  floop_inv
                    (inv := fun (t2, ()) ml =>
                      ml = m ∧ t2.toNat ≤ tris.length ∧
                      ∀ (e : Nat), e < 3 * t2.toNat → MeshEdgeOk tris twins e)
                    (μ := fun (t2, ()) => tris.length - t2.toNat)
                  · fjump
                    have h0 : (0 : BitVec 64).toNat = 0 := rfl
                    exact ⟨rfl, Nat.zero_le _, fun e he => by omega⟩
                  · rename_i ih2 htLe2 hEdgesOk2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have ht2Lt : t2.toNat < tris.length := by
                            have : t2.toNat < (BitVec.ofNat 64 tris.length).toNat := by assumption
                            omega
                          have ht21Nat : (t2 + 1#64).toNat = t2.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          have hBaseE : (t2 * (3 : BitVec 64)).toNat = 3 * t2.toNat := by
                            rw [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 from rfl,
                              Nat.mod_eq_of_lt (by omega)]; omega
                          have hTr := hTriArr t2.toNat ht2Lt
                          rw [← bv64_mul16_eq] at hTr
                          rcases hTr with ⟨hv0, hv1, hv2, lv0, lv1, lv2⟩
                          apply wp_load32_se lv0; sym => fsteps_nogrp; ftactic =>
                          apply wp_load32_se lv1; sym => fsteps_nogrp; ftactic =>
                          apply wp_load32_se lv2; sym => fsteps_nogrp; ftactic =>
                          floop_inv
                            (inv := fun (k, ()) ml =>
                              ml = m ∧ k.toNat ≤ 3 ∧
                              ∀ (e : Nat), e < 3 * t2.toNat + k.toNat → MeshEdgeOk tris twins e)
                            (μ := fun (k, ()) => 3 - k.toNat)
                          · fjump
                            have h0 : (0 : BitVec 64).toNat = 0 := rfl
                            exact ⟨rfl, by omega, fun e he => hEdgesOk2 e (by omega)⟩
                          · rename_i ihK hkLe hEdgesOkK
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hkLt : k.toNat < 3 := by
                                    have : k.toNat < (3 : BitVec 64).toNat := by assumption
                                    have h3 : (3 : BitVec 64).toNat = 3 := rfl; omega
                                  have hk1Nat : (k + 1#64).toNat = k.toNat + 1 := by
                                    rw [BitVec.toNat_add,
                                      show (1#64 : BitVec 64).toNat = 1 from rfl,
                                      Nat.mod_eq_of_lt (by omega)]
                                  let eBv : BitVec 64 := t2 * (3 : BitVec 64) + k
                                  have heNat : eBv.toNat = 3 * t2.toNat + k.toNat := by
                                    change (t2 * (3 : BitVec 64) + k).toNat = _
                                    rw [BitVec.toNat_add, hBaseE, Nat.mod_eq_of_lt (by omega)]
                                  have heLt : eBv.toNat < 3 * tris.length := by omega
                                  -- Join 1: select `(src, dst, cur_other)` for `k ∈ {0, 1, 2}`
                                  apply wp_join_group (ts := [i64, i64, i64])
                                    (P := fun (srcBv, dstBv, othBv, ()) ml =>
                                      m = ml ∧
                                      srcBv.toNat = triHeSrc (tris[t2.toNat]'ht2Lt) k.toNat ∧
                                      dstBv.toNat = triHeDst (tris[t2.toNat]'ht2Lt) k.toNat ∧
                                      othBv.toNat = triHeOther (tris[t2.toNat]'ht2Lt) k.toNat)
                                  · rintro _Jk ⟨srcBv, dstBv, othBv, ⟨⟩⟩ ml
                                      ⟨rfl, hSrcEq, hDstEq, hOthEq⟩
                                    dsimp only [Blocks.get]
                                    have hTwE := hTwArr eBv.toNat (by omega)
                                    rw [← bv64_mul4_eq] at hTwE
                                    rcases hTwE with ⟨hTwE32, lTwE⟩
                                    sym => fsteps_nogrp; ftactic =>
                                    apply wp_load32_se lTwE
                                    sym =>
                                      fsteps_nogrp
                                      all_goals try (ftactic =>
                                        first | exact Or.inr rfl
                                              | (intro h; exact absurd h (by decide)))
                                      ftactic =>
                                    let twVal : Nat := twins[eBv.toNat]'(by omega)
                                    have hTwLt : twVal < 3 * tris.length :=
                                      tw_lt_3n_of_not_le hTrisMax hTwE32 (by assumption)
                                    let twBv : BitVec 64 :=
                                      BitVec.zeroExtend 64 (BitVec.ofNat 32 twVal)
                                    have hTwBvNat : twBv.toNat = twVal :=
                                      bv32_zext64_toNat_se _ hTwE32
                                    have hTwNe : twVal ≠ eBv.toNat := by
                                      rw [← hTwBvNat]; exact bv64_ne_toNat_se (by assumption)
                                    have hTwTw := hTwArr twVal (by omega)
                                    have lTwTw : loadVal m i32 (twinsPtr + twBv * (4 : BitVec 64)) =
                                        some (BitVec.ofNat 32 (twins[twVal]'(by omega))) := by
                                      rw [bv64_mul4_eq, hTwBvNat]; exact hTwTw.2
                                    have hTwTw32 := hTwTw.1
                                    apply wp_load32_se lTwTw
                                    sym =>
                                      fsteps_nogrp
                                      all_goals try (ftactic =>
                                        first | exact Or.inr rfl
                                              | (intro h; exact absurd h (by decide)))
                                      ftactic =>
                                    have hTwInv : twins[twVal]'(by omega) = eBv.toNat := by
                                      have h1 := congrArg BitVec.toNat (by assumption :
                                        BitVec.zeroExtend 64
                                          (BitVec.ofNat 32 (twins[twVal]'(by omega))) = eBv)
                                      rw [bv32_zext64_toNat_se _ hTwTw32] at h1; exact h1
                                    let twTBv : BitVec 64 := twBv / (3 : BitVec 64)
                                    let twKBv : BitVec 64 := twBv - twTBv * (3 : BitVec 64)
                                    obtain ⟨hTwTNat, hTwKNat⟩ :=
                                      twin_rem3_toNat hTwBvNat (by omega)
                                    have hTwTNe : twVal / 3 ≠ t2.toNat := by
                                      rw [← hTwTNat]; exact bv64_ne_toNat_se (by assumption)
                                    have hTwTLt : twVal / 3 < tris.length := by omega
                                    have hTwTr := hTriArr (twVal / 3) hTwTLt
                                    have hTwTrPtr : trisPtr + twTBv * (16 : BitVec 64) =
                                        trisPtr + BitVec.ofNat 64 (16 * (twVal / 3)) := by
                                      rw [bv64_mul16_eq, hTwTNat]
                                    rw [← hTwTrPtr] at hTwTr
                                    rcases hTwTr with ⟨htv0, htv1, htv2, ltv0, ltv1, ltv2⟩
                                    apply wp_load32_se ltv0; sym => fsteps_nogrp; ftactic =>
                                    apply wp_load32_se ltv1; sym => fsteps_nogrp; ftactic =>
                                    apply wp_load32_se ltv2; sym => fsteps_nogrp; ftactic =>
                                    -- Join 2: select `(tw_src, tw_dst, tw_other)`
                                    apply wp_join_group (ts := [i64, i64, i64])
                                      (P := fun (twSrcBv, twDstBv, twOthBv, ()) ml =>
                                        m = ml ∧
                                        twSrcBv.toNat =
                                          triHeSrc (tris[twVal / 3]'hTwTLt) (twVal % 3) ∧
                                        twDstBv.toNat =
                                          triHeDst (tris[twVal / 3]'hTwTLt) (twVal % 3) ∧
                                        twOthBv.toNat =
                                          triHeOther (tris[twVal / 3]'hTwTLt) (twVal % 3))
                                    · rintro _Jtw ⟨twSrcBv, twDstBv, twOthBv, ⟨⟩⟩ ml
                                        ⟨rfl, hTwSrcEq, hTwDstEq, hTwOthEq⟩
                                      dsimp only [Blocks.get]
                                      sym =>
                                        fsteps_nogrp
                                        all_goals try (ftactic =>
                                          first | exact Or.inr rfl
                                                | (intro h; exact absurd h (by decide)))
                                        ftactic =>
                                      have hMatch1 : twSrcBv = dstBv := by assumption
                                      have hMatch2 : twDstBv = srcBv := by assumption
                                      have hOthNe : twOthBv ≠ othBv := by assumption
                                      have hSrcDst : triHeSrc (tris[twVal / 3]'hTwTLt) (twVal % 3) =
                                          triHeDst (tris[t2.toNat]'ht2Lt) k.toNat := by
                                        rw [← hTwSrcEq, ← hDstEq, hMatch1]
                                      have hDstSrc : triHeDst (tris[twVal / 3]'hTwTLt) (twVal % 3) =
                                          triHeSrc (tris[t2.toNat]'ht2Lt) k.toNat := by
                                        rw [← hTwDstEq, ← hSrcEq, hMatch2]
                                      have hOthDiff :
                                          triHeOther (tris[twVal / 3]'hTwTLt) (twVal % 3) ≠
                                          triHeOther (tris[t2.toNat]'ht2Lt) k.toNat := by
                                        intro h; apply hOthNe; apply BitVec.eq_of_toNat_eq
                                        rw [hTwOthEq, hOthEq, h]
                                      -- Inner uniqueness scan over all triangles `jt < n_tris`
                                      floop_inv
                                        (inv := fun (jt, ()) ml =>
                                          ml = m ∧ jt.toNat ≤ tris.length ∧
                                          ∀ j : Nat, j < 3 * jt.toNat → j ≠ eBv.toNat →
                                            ¬ (triHeSrc (tris.getD (j / 3) default) (j % 3) =
                                                 triHeSrc (tris[t2.toNat]'ht2Lt) k.toNat ∧
                                               triHeDst (tris.getD (j / 3) default) (j % 3) =
                                                 triHeDst (tris[t2.toNat]'ht2Lt) k.toNat))
                                        (μ := fun (jt, ()) => tris.length - jt.toNat)
                                      · fjump
                                        have h0 : (0 : BitVec 64).toNat = 0 := rfl
                                        exact ⟨rfl, Nat.zero_le _, fun j hj => by omega⟩
                                      · rename_i ihJt hjtLe hUniqCur
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hjtLt : jt.toNat < tris.length := by
                                                have : jt.toNat <
                                                    (BitVec.ofNat 64 tris.length).toNat := by
                                                  assumption
                                                omega
                                              have hjt1Nat : (jt + 1#64).toNat = jt.toNat + 1 := by
                                                rw [BitVec.toNat_add,
                                                  show (1#64 : BitVec 64).toNat = 1 from rfl,
                                                  Nat.mod_eq_of_lt (by omega)]
                                              have hJbE : (jt * (3 : BitVec 64)).toNat =
                                                  3 * jt.toNat := by
                                                rw [BitVec.toNat_mul,
                                                  show (3 : BitVec 64).toNat = 3 from rfl,
                                                  Nat.mod_eq_of_lt (by omega)]; omega
                                              have hJb1 : (jt * (3 : BitVec 64) + 1#64).toNat =
                                                  3 * jt.toNat + 1 := by
                                                rw [BitVec.toNat_add, hJbE,
                                                  show (1#64 : BitVec 64).toNat = 1 from rfl,
                                                  Nat.mod_eq_of_lt (by omega)]
                                              have hJb2 : (jt * (3 : BitVec 64) + 2#64).toNat =
                                                  3 * jt.toNat + 2 := by
                                                rw [BitVec.toNat_add, hJbE,
                                                  show (2#64 : BitVec 64).toNat = 2 from rfl,
                                                  Nat.mod_eq_of_lt (by omega)]
                                              have hJTr := hTriArr jt.toNat hjtLt
                                              rw [← bv64_mul16_eq] at hJTr
                                              rcases hJTr with ⟨hjv0, hjv1, hjv2, ljv0, ljv1, ljv2⟩
                                              apply wp_load32_se ljv0
                                              sym => fsteps_nogrp; ftactic =>
                                              apply wp_load32_se ljv1
                                              sym => fsteps_nogrp; ftactic =>
                                              apply wp_load32_se ljv2
                                              sym => fsteps_nogrp; ftactic =>
                                              let trJ := tris[jt.toNat]'hjtLt
                                              let curTr := tris[t2.toNat]'ht2Lt
                                              -- Join A: after edge 0 check `(jb_e, ja, jb)`
                                              apply wp_join_group (ts := [])
                                                (P := fun () ml => m = ml ∧
                                                  (3 * jt.toNat ≠ eBv.toNat →
                                                    ¬ (trJ.v0 = triHeSrc curTr k.toNat ∧
                                                       trJ.v1 = triHeDst curTr k.toNat)))
                                              · rintro _Ja ⟨⟩ ml ⟨rfl, hChk0⟩
                                                dsimp only [Blocks.get]
                                                -- Join B: after edge 1 check `(jb_e+1, jb, jc)`
                                                apply wp_join_group (ts := [])
                                                  (P := fun () ml => m = ml ∧
                                                    (3 * jt.toNat + 1 ≠ eBv.toNat →
                                                      ¬ (trJ.v1 = triHeSrc curTr k.toNat ∧
                                                         trJ.v2 = triHeDst curTr k.toNat)))
                                                · rintro _Jb ⟨⟩ ml ⟨rfl, hChk1⟩
                                                  sym =>
                                                    fsteps
                                                    all_goals try (ftactic =>
                                                      first | exact Or.inr rfl
                                                            | (intro h; exact absurd h (by decide))
                                                            | (change tris.length -
                                                                  (jt + 1#64).toNat <
                                                                  tris.length - jt.toNat; omega))
                                                    all_goals (ftactic =>
                                                      have hChk2 : 3 * jt.toNat + 2 ≠ eBv.toNat →
                                                          ¬ (trJ.v2 = triHeSrc curTr k.toNat ∧
                                                             trJ.v0 = triHeDst curTr k.toNat) := by
                                                        rw [← hJb2]
                                                        exact mesh_edge_check_not_eq hjv2 hjv0
                                                          hSrcEq hDstEq (by
                                                            first
                                                            | exact Or.inl (by assumption)
                                                            | exact Or.inr (Or.inl (by assumption))
                                                            | exact Or.inr (Or.inr (by assumption)))
                                                      refine ⟨rfl,
                                                        by change (jt + 1#64).toNat ≤ _; omega,
                                                        ?_⟩
                                                      change ∀ j < 3 * (jt + 1#64).toNat, _
                                                      rw [hjt1Nat]
                                                      exact mesh_edge_uniq_step hjtLt hUniqCur
                                                        hChk0 hChk1 hChk2)
                                                · intro Jb hJb
                                                  sym =>
                                                    fsteps_nogrp
                                                    all_goals try (ftactic =>
                                                      first | exact Or.inr rfl
                                                            | (intro h; exact absurd h (by decide)))
                                                    all_goals (ftactic =>
                                                      refine ⟨rfl, ?_⟩
                                                      rw [← hJb1]
                                                      exact mesh_edge_check_not_eq hjv1 hjv2
                                                        hSrcEq hDstEq (by
                                                          first
                                                          | exact Or.inl (by assumption)
                                                          | exact Or.inr (Or.inl (by assumption))
                                                          | exact Or.inr (Or.inr (by assumption))))
                                              · intro Ja hJa
                                                sym =>
                                                  fsteps_nogrp
                                                  all_goals try (ftactic =>
                                                    first | exact Or.inr rfl
                                                          | (intro h; exact absurd h (by decide)))
                                                  all_goals (ftactic =>
                                                    refine ⟨rfl, ?_⟩
                                                    rw [← hJbE]
                                                    exact mesh_edge_check_not_eq hjv0 hjv1
                                                      hSrcEq hDstEq (by
                                                        first
                                                        | exact Or.inl (by assumption)
                                                        | exact Or.inr (Or.inl (by assumption))
                                                        | exact Or.inr (Or.inr (by assumption))))
                                          · ftactic =>
                                              change 3 - (k + 1#64).toNat < 3 - k.toNat; omega
                                          · ftactic =>
                                              have hjtEnd : jt.toNat = tris.length := by
                                                have : ¬ jt.toNat <
                                                    (BitVec.ofNat 64 tris.length).toNat := by
                                                  assumption
                                                omega
                                              refine ⟨rfl, by change (k + 1#64).toNat ≤ 3; omega,
                                                fun e he => ?_⟩
                                              change e < 3 * t2.toNat + (k + 1#64).toNat at he
                                              by_cases heEq : e = 3 * t2.toNat + k.toNat
                                              · subst heEq
                                                exact meshEdgeOk_step ht2Lt hkLt hTwLen
                                                  (by dsimp [twVal]; simp [heNat]) hTwLt
                                                  (by rw [← heNat]; exact hTwNe) hTwTNe
                                                  (by simpa [heNat] using hTwInv) hTwTLt hSrcDst
                                                  hDstSrc hOthDiff
                                                  (fun j hj hjNe => hUniqCur j (by omega)
                                                    (by rw [heNat]; exact hjNe))
                                              · exact hEdgesOkK e (by omega)
                                    · intro Jtw hJtw
                                      sym =>
                                        fsteps
                                        · ftactic =>
                                            have hMod1 : twVal % 3 = 1 := by
                                              have htoN := congrArg BitVec.toNat
                                                (by assumption : twKBv = 1)
                                              rw [hTwKNat] at htoN; exact htoN
                                            exact ⟨rfl, tri_sel_eq1 htv0 htv1 htv2 hMod1⟩
                                        · ftactic =>
                                            have hMod2 : twVal % 3 = 2 := by
                                              have htoN := congrArg BitVec.toNat
                                                (by assumption : twKBv = 2)
                                              rw [hTwKNat] at htoN; exact htoN
                                            exact ⟨rfl, tri_sel_eq2 htv0 htv1 htv2 hMod2⟩
                                        · ftactic =>
                                            have hMod0 : twVal % 3 = 0 := by
                                              have h1 := bv64_ne_toNat_se
                                                (by assumption : twKBv ≠ 1)
                                              have h2 := bv64_ne_toNat_se
                                                (by assumption : twKBv ≠ 2)
                                              have ha1 : (1 : BitVec 64).toNat = 1 := rfl
                                              have ha2 : (2 : BitVec 64).toNat = 2 := rfl
                                              rw [hTwKNat, ha1] at h1; rw [hTwKNat, ha2] at h2
                                              omega
                                            exact ⟨rfl, tri_sel_eq0 htv0 htv1 htv2 hMod0⟩
                                  · intro Jk hJk
                                    sym =>
                                      fsteps
                                      · ftactic =>
                                          have hk1 : k.toNat = 1 :=
                                            congrArg BitVec.toNat (by assumption : k = 1)
                                          exact ⟨rfl, tri_sel_eq1 hv0 hv1 hv2 hk1⟩
                                      · ftactic =>
                                          have hk2 : k.toNat = 2 :=
                                            congrArg BitVec.toNat (by assumption : k = 2)
                                          exact ⟨rfl, tri_sel_eq2 hv0 hv1 hv2 hk2⟩
                                      · ftactic =>
                                          have hk0 : k.toNat = 0 := by
                                            have h1 := bv64_ne_toNat_se (by assumption : k ≠ 1)
                                            have h2 := bv64_ne_toNat_se (by assumption : k ≠ 2)
                                            have ha1 : (1 : BitVec 64).toNat = 1 := rfl
                                            have ha2 : (2 : BitVec 64).toNat = 2 := rfl
                                            omega
                                          exact ⟨rfl, tri_sel_eq0 hv0 hv1 hv2 hk0⟩
                              · ftactic =>
                                  change tris.length - (t2 + 1#64).toNat < tris.length - t2.toNat
                                  omega
                              · ftactic =>
                                  have hk3 : k.toNat = 3 := by
                                    have hge : ¬ k.toNat < (3 : BitVec 64).toNat := by assumption
                                    have h3 : (3 : BitVec 64).toNat = 3 := rfl; omega
                                  refine ⟨rfl, by change (t2 + 1#64).toNat ≤ _; omega,
                                    fun e he => ?_⟩
                                  change e < 3 * (t2 + 1#64).toNat at he
                                  exact hEdgesOkK e (by omega)
                      · ftactic => exact Or.inl rfl
                      · ftactic =>
                          intro _
                          have ht2End : t2.toNat = tris.length := by
                            have : ¬ t2.toNat < (BitVec.ofNat 64 tris.length).toNat := by assumption
                            omega
                          exact ⟨hTrisPos, hTrisMax, hVertsGe3, hTwLen, hAllTrisOk,
                            fun e he => hEdgesOk2 e (by omega)⟩

#assert_std3 brep_check_mesh_watertight_wp

/-! ## 5. `brep_check_uv_tris_jacobian_wp` (`3`) -/

public theorem brep_check_uv_tris_jacobian_wp (Γ : Env)
    (hOrient : Γ.Has "brep_orient2d_i128" brepOrient2dI128Spec) :
    ∀ xs m Q X, brepCheckUvTrisJacobianSpec xs m Q X →
      Func.wp Γ brep_check_uv_tris_jacobian.body xs m Q X := by
  dsimp [brep_check_uv_tris_jacobian]
  rintro ⟨uvPtr, nBv, wantBv, ⟨⟩⟩ m Q X ⟨uvTris, rfl, ⟨hLen, hArr⟩, hQ⟩
  have hLen64 : (BitVec.ofNat 64 uvTris.length).toNat = uvTris.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp brep_check_uv_tris_jacobian_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => intro h; exact absurd h (by decide)
    · ftactic =>
      have hTrisPos : 0 < uvTris.length := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 uvTris.length ≠ 0#64 := by assumption
        have hz : uvTris.length = 0 := by omega
        exact hne (by simp [hz])
      apply wp_join_group (ts := [])
        (P := fun _ ml => m = ml ∧ (wantBv = 1#64 ∨ wantBv = BitVec.ofInt 64 (-1)))
      · rintro _Jw ⟨⟩ ml ⟨rfl, hWantBits⟩
        dsimp only [Blocks.get]
        have hWantInt : wantBv.toInt = 1 ∨ wantBv.toInt = -1 :=
          bv64_toInt_eq_one_or_neg_one wantBv hWantBits
        sym =>
          fsteps_nogrp
          ftactic =>
            floop_inv
              (inv := fun (i, ()) ml =>
                ml = m ∧ i.toNat ≤ uvTris.length ∧
                ∀ (k : Nat), k < i.toNat → ∀ (hk : k < uvTris.length),
                  let ut := uvTris[k]'hk
                  Int.natAbs ut.u0 < 2 ^ 60 ∧ Int.natAbs ut.v0 < 2 ^ 60 ∧
                  Int.natAbs ut.u1 < 2 ^ 60 ∧ Int.natAbs ut.v1 < 2 ^ 60 ∧
                  Int.natAbs ut.u2 < 2 ^ 60 ∧ Int.natAbs ut.v2 < 2 ^ 60 ∧
                  intSign (orient2dDetInt ut.u0 ut.v0 ut.u1 ut.v1 ut.u2 ut.v2) = wantBv.toInt)
              (μ := fun (i, ()) => uvTris.length - i.toNat)
            · fjump
              have h0 : (0 : BitVec 64).toNat = 0 := rfl
              exact ⟨rfl, Nat.zero_le _, fun k hk _ => by omega⟩
            · rename_i ih hiLe hPrev
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hiLt : i.toNat < uvTris.length := by
                      have : i.toNat < (BitVec.ofNat 64 uvTris.length).toNat := by assumption
                      omega
                    have hi1Nat : (i + 1#64).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    have hUt := hArr i.toNat hiLt
                    rw [← bv64_mul48_eq] at hUt
                    rcases hUt with ⟨hu0L, hu0H, hv0L, hv0H, hu1L, hu1H, hv1L, hv1H,
                      hu2L, hu2H, hv2L, hv2H, lu0, lv0, lu1, lv1, lu2, lv2⟩
                    let ut := uvTris[i.toNat]'hiLt
                    apply wp_load64_se lu0; sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_se lv0; sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_se lu1; sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_se lv1; sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_se lu2; sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_se lv2
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic => intro h; exact absurd h (by decide)
                      · ftactic => exact Or.inr rfl
                      · ftactic => intro h; exact absurd h (by decide)
                      · ftactic => exact Or.inr rfl
                      · ftactic => intro h; exact absurd h (by decide)
                      · ftactic => exact Or.inr rfl
                      · ftactic => intro h; exact absurd h (by decide)
                      · ftactic => exact Or.inr rfl
                      · ftactic => intro h; exact absurd h (by decide)
                      · ftactic => exact Or.inr rfl
                      · ftactic => intro h; exact absurd h (by decide)
                      · ftactic =>
                    rename_i hcU0 hcV0 hcU1 hcV1 hcU2
                    have hu0 : (uvTris[i.toNat]'hiLt).u0.natAbs < 2 ^ 60 :=
                      bv64_natAbs_lt_2_60 _ hu0L hu0H hcU0
                    have hv0 : (uvTris[i.toNat]'hiLt).v0.natAbs < 2 ^ 60 :=
                      bv64_natAbs_lt_2_60 _ hv0L hv0H hcV0
                    have hu1 : (uvTris[i.toNat]'hiLt).u1.natAbs < 2 ^ 60 :=
                      bv64_natAbs_lt_2_60 _ hu1L hu1H hcU1
                    have hv1 : (uvTris[i.toNat]'hiLt).v1.natAbs < 2 ^ 60 :=
                      bv64_natAbs_lt_2_60 _ hv1L hv1H hcV1
                    have hu2 : (uvTris[i.toNat]'hiLt).u2.natAbs < 2 ^ 60 :=
                      bv64_natAbs_lt_2_60 _ hu2L hu2H hcU2
                    have hv2 : (uvTris[i.toNat]'hiLt).v2.natAbs < 2 ^ 60 :=
                      bv64_natAbs_lt_2_60 _ hv2L hv2H hc
                    have htiU0 := bv64_ofInt_toInt_se ut.u0 hu0
                    have htiV0 := bv64_ofInt_toInt_se ut.v0 hv0
                    have htiU1 := bv64_ofInt_toInt_se ut.u1 hu1
                    have htiV1 := bv64_ofInt_toInt_se ut.v1 hv1
                    have htiU2 := bv64_ofInt_toInt_se ut.u2 hu2
                    have htiV2 := bv64_ofInt_toInt_se ut.v2 hv2
                    apply wp_call_of_spec; apply hOrient; dsimp only [vals, Arg.val]
                    refine ⟨by rw [htiU1, htiU0]; dsimp only [ut]; omega,
                            by rw [htiV1, htiV0]; dsimp only [ut]; omega,
                            by rw [htiU2, htiU0]; dsimp only [ut]; omega,
                            by rw [htiV2, htiV0]; dsimp only [ut]; omega, ?_⟩
                    rw [htiU0, htiV0, htiU1, htiV1, htiU2, htiV2]
                    sym =>
                      fsteps
                      · ftactic => exact Or.inr rfl
                      · ftactic => intro h; exact absurd h (by decide)
                      · ftactic =>
                          change uvTris.length - (i + 1#64).toNat < uvTris.length - i.toNat; omega
                      · ftactic =>
                          have hEqBv : BitVec.ofInt 64
                              (intSign (orient2dDetInt ut.u0 ut.v0 ut.u1 ut.v1 ut.u2 ut.v2)) =
                              wantBv := by assumption
                          have hEqInt :
                              intSign (orient2dDetInt ut.u0 ut.v0 ut.u1 ut.v1 ut.u2 ut.v2) =
                              wantBv.toInt := by
                            have htoI := congrArg BitVec.toInt hEqBv
                            have hSgnAbs : (intSign
                                (orient2dDetInt ut.u0 ut.v0 ut.u1 ut.v1 ut.u2 ut.v2)).natAbs <
                                2 ^ 60 := by
                              unfold intSign
                              by_cases h1 : 0 < orient2dDetInt ut.u0 ut.v0 ut.u1 ut.v1 ut.u2 ut.v2
                              · simp [h1]
                              · by_cases h2 :
                                  orient2dDetInt ut.u0 ut.v0 ut.u1 ut.v1 ut.u2 ut.v2 < 0
                                · simp [h1, h2]
                                · simp [h1, h2]
                            rw [bv64_ofInt_toInt_se _ hSgnAbs] at htoI; exact htoI
                          refine ⟨rfl, by change (i + 1#64).toNat ≤ _; omega, fun k hk hkL => ?_⟩
                          change k < (i + 1#64).toNat at hk
                          by_cases hkeq : k = i.toNat
                          · subst hkeq
                            exact ⟨hu0, hv0, hu1, hv1, hu2, hv2, hEqInt⟩
                          · exact hPrev k (by omega) hkL
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    intro _
                    have hEnd : i.toNat = uvTris.length := by
                      have : ¬ i.toNat < (BitVec.ofNat 64 uvTris.length).toNat := by assumption
                      omega
                    exact ⟨hTrisPos, hWantInt, fun k hk => hPrev k (by omega) hk⟩
      · intro Jw hJw
        sym =>
          fsteps_nogrp
          · ftactic => exact Or.inr rfl
          · ftactic => intro h; exact absurd h (by decide)
          · ftactic =>
              have hNeg : wantBv = BitVec.ofInt 64 (-1) := by
                have hc : wantBv = -1 := by assumption
                exact hc
              exact ⟨rfl, Or.inr hNeg⟩
          · ftactic =>
              have hOne : wantBv = 1#64 := by assumption
              exact ⟨rfl, Or.inl hOne⟩

#assert_std3 brep_check_uv_tris_jacobian_wp

/-! ## 6. Reusable `SegCert` for All `3` Stage-2b Shell Export Guards -/

public theorem brepShellExport_allFns_wf : AllFns Fn.Wf brepShellExport_fns := by
  simp only [AllFns, brepShellExport_fns]
  exact ⟨brep_check_export_loops_wf, brep_check_mesh_watertight_wf,
    brep_check_uv_tris_jacobian_wf, trivial⟩

public theorem brepShellExportSpecs_sigs :
    brepShellExportSpecs.map SpecEntry.sig = brepShellExport_fns.map Fn.sig := rfl

public theorem brepShellExportSegCert :
    SegCert brepTier0Specs brepShellExport_fns brepShellExportSpecs := by
  intro Γ hDeps _
  have hOrient : Γ.Has "brep_orient2d_i128" brepOrient2dI128Spec :=
    hDeps.has (e := ⟨"brep_orient2d_i128", [i64, i64, i64, i64, i64, i64], [i64],
      brepOrient2dI128Spec, false⟩) (by simp [brepTier0Specs]) (by xfree)
  simp only [TableImpl, brepShellExport_fns, brepShellExportSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_check_export_loops_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_check_mesh_watertight_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_check_uv_tris_jacobian_wp Γ hOrient⟩,
    trivial⟩

#assert_std3 brepShellExport_allFns_wf
#assert_std3 brepShellExportSpecs_sigs
#assert_std3 brepShellExportSegCert

end LeanQbe.T.Examples.BRep.Proofs
