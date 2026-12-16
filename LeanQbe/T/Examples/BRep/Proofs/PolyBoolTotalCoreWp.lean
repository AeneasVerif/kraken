/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.PolyBoolTotal
public import LeanQbe.T.Examples.BRep.Spec.PolyBoolTotal
public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalMath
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
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Core WP Proofs for Track T1 Total Polyhedral Booleans
  (`BRep/Proofs/PolyBoolTotalCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats` overrides, `100%` `#assert_std3`) WP proofs for the `11` core
functions of `BRep/Src/PolyBoolTotal.lean`:
1. `brep_pbt_bi_cmp_mag_wp`, `brep_pbt_bi_cmp_wp`
2. `brep_pbt_mag_add_wp`, `brep_pbt_mag_sub_wp`, `brep_pbt_bi_add_sub_wp`, `brep_pbt_bi_mul_wp`
3. `brep_pbt_eval_plane_hom_wp`, `brep_pbt_plane_dot_sgn_wp`, `brep_pbt_hom_pt_eq_wp`,
   `brep_pbt_hom_edge_isect_wp`, `brep_pbt_copy_pt_wp`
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
open LeanQbe.T.Examples.BRep.Src.PolyBoolTotal
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Shared Load/Store, BitVec, & Separation-Logic Heap Helpers -/

public theorem wp_load64_pbt {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem wp_store64_pbt {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem wp_store64_imm_pbt {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem wp_load64_add_pbt {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {p a b c v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 (p + a + b) = some v) (hab : a + b = c := by decide)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (p + c)) k) m := by
  rw [← hab, ← BitVec.add_assoc]; exact ⟨v, h, hk⟩

public theorem wp_store64_add_pbt {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v p a b c : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 (p + a + b)) (hab : a + b = c := by decide)
    (hk : wp Γ Q X k (storeMem m i64 (p + a + b) v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var (p + c)) k) m := by
  rw [← hab, ← BitVec.add_assoc]; exact ⟨hok, hk⟩

public theorem bv64_idx32_0 (p : BitVec 64) : p + 0#64 * (32 : BitVec 64) = p := by simp
public theorem bv64_idx32_k (p k c : BitVec 64) (h : k * (32 : BitVec 64) = c := by decide) :
    p + k * (32 : BitVec 64) = p + c := by rw [h]

public theorem sep_eq_to_pred_pbt {P R : Mem 64 → Prop} {mR m : Mem 64}
    (hRm : R mR) (hm : (P ⋆ Eq mR) m) : (P ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, h1, rfl⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, mR, hu, hdj, h1, hRm⟩

public theorem bv64_mul8_pbt (base i : BitVec 64) :
    base + i * (8 : BitVec 64) = base + BitVec.ofNat 64 (8 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
public theorem bv64_mul32_pbt (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
public theorem bv64_mul64_pbt (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
public theorem bv64_mul80_pbt (base i : BitVec 64) :
    base + i * (80 : BitVec 64) = base + BitVec.ofNat 64 (80 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
public theorem bv64_mul128_pbt (base i : BitVec 64) :
    base + i * (128 : BitVec 64) = base + BitVec.ofNat 64 (128 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

public theorem array64_four_eq_pbt (p w0 w1 w2 w3 : BitVec 64) :
    array64 p [w0, w1, w2, w3] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
       cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) := by
  simp only [array64, sep_emp]; sep_perm!

public theorem array64_eight_eq_pbt (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
       cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) := by
  simp only [array64, sep_emp]; sep_perm!

private theorem pbt_numSlot_after_2stores {p : BitVec 64} {v0 v1 : BitVec 64}
    {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (PbtNumSlot p ⋆ P ⋆ Eq mR) m) :
    ∃ Q1 : Mem 64 → Prop,
      (Q1 ⋆ Eq mR) (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1) := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hws, harr⟩, h2⟩ :=
    sep_iff.mp (fperm% hm : (PbtNumSlot p ⋆ (P ⋆ Eq mR)) m)
  match ws, hws, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [array64_four_eq_pbt] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) ⋆ (P ⋆ Eq mR)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, harr, h2⟩
    obtain ⟨_, h1⟩ := store_cell64 v0 (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨_, h2'⟩ := store_cell64 v1 (fperm% h1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    exact ⟨_, fperm% h2'⟩

public theorem pbtU64ArrayAt_load {base : BitVec 64} {xs : List Nat} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hm : (PbtU64ArrayAt base xs ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some (BitVec.ofNat 64 (xs[i]'hi)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, harr⟩, h2⟩ := sep_iff.mp hm
  have hA : (array64 base (xs.map (BitVec.ofNat 64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, harr, h2⟩
  have hld := loadVal_array64 (i := i) (by simp [hi]) hA
  rwa [List.getElem_map] at hld

private theorem pbtU64ArrayAt_to_ro {base : BitVec 64} {xs : List Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : xs.length < 2 ^ 60)
    (hm : (PbtU64ArrayAt base xs ⋆ R) m) : PbtU64RoArrayAt base xs m := by
  obtain ⟨_, _, _, _, ⟨hbd, _⟩, _⟩ := sep_iff.mp hm
  exact ⟨hlen, fun i hi => ⟨hbd _ (List.getElem_mem hi), pbtU64ArrayAt_load hi hm⟩⟩

public theorem pbtU64ArrayAt_store {base : BitVec 64} {xs : List Nat} {i : Nat}
    (v : Nat) (hv : v < 2 ^ 64) (hi : i < xs.length)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtU64ArrayAt base xs ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * i)) ∧
    (PbtU64ArrayAt base (xs.set i v) ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 v)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hbd, harr⟩, h2⟩ := sep_iff.mp hm
  have hA : (array64 base (xs.map (BitVec.ofNat 64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, harr, h2⟩
  obtain ⟨hok, hm'⟩ := store_array64 (BitVec.ofNat 64 v) (i := i) (by simp [hi]) hA
  refine ⟨hok, ?_⟩
  rw [← List.map_set] at hm'
  obtain ⟨m1', m2', hu', hdj', harr', h2'⟩ := sep_iff.mp hm'
  refine sep_iff.mpr ⟨m1', m2', hu', hdj', ⟨?_, harr'⟩, h2'⟩
  intro x hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  by_cases hki : k = i
  · subst hki; rw [List.getElem_set_self]; exact hv
  · rw [List.getElem_set_ne (Ne.symm hki)]
    exact hbd _ (List.getElem_mem (by rw [List.length_set] at hk; exact hk))

public theorem pbtNumSlot_store {p : BitVec 64} (n : PbtNumModel)
    (hoff : n.off < 2 ^ 64) (hlen : n.len < 2 ^ 64)
    (hneg : n.neg < 2 ^ 64) (hpad : n.pad < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtNumSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 n.off)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 n.len)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 n.neg)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 n.pad)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    storeOk m2 i64 (p + 16#64) ∧ storeOk m3 i64 (p + 24#64) ∧
    (PbtNumAt p n ⋆ R) m4 := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hws, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [array64_four_eq_pbt] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_cell64 (BitVec.ofNat 64 n.off) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (BitVec.ofNat 64 n.len)
      (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (BitVec.ofNat 64 n.neg)
      (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (BitVec.ofNat 64 n.pad)
      (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ?_⟩
    have hmA : (array64 p [BitVec.ofNat 64 n.off, BitVec.ofNat 64 n.len,
        BitVec.ofNat 64 n.neg, BitVec.ofNat 64 n.pad] ⋆ R)
        (storeMem (storeMem (storeMem (storeMem m i64 p (BitVec.ofNat 64 n.off))
          i64 (p + 8#64) (BitVec.ofNat 64 n.len))
          i64 (p + 16#64) (BitVec.ofNat 64 n.neg))
          i64 (p + 24#64) (BitVec.ofNat 64 n.pad)) := by
      rw [array64_four_eq_pbt]; exact fperm% m4
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hmA
    exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨hoff, hlen, hneg, hpad, hA'⟩, hB'⟩

public theorem pbtNumAt_to_slot {p : BitVec 64} {n : PbtNumModel} {m : Mem 64}
    (h : PbtNumAt p n m) : PbtNumSlot p m := ⟨_, rfl, h.2.2.2.2⟩

public theorem pbtNumAt_to_slot_sep {p : BitVec 64} {n : PbtNumModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtNumAt p n ⋆ R) m) :
    (PbtNumSlot p ⋆ R) m :=
  sep_mono (fun _ => pbtNumAt_to_slot) hm

public theorem pbtNumAt_to_ro {p : BitVec 64} {n : PbtNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtNumAt p n ⋆ R) m) : PbtNumRoAt p n m := by
  obtain ⟨ma, mb, hu, hdj, ⟨h0, h1, h2, h3, harr⟩, hmb⟩ := sep_iff.mp hm
  have hA : (array64 p [BitVec.ofNat 64 n.off, BitVec.ofNat 64 n.len,
      BitVec.ofNat 64 n.neg, BitVec.ofNat 64 n.pad] ⋆ R) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  refine ⟨h0, h1, h2, h3, ?_, ?_, ?_, ?_⟩
  · simpa using loadVal_array64 (i := 0) (by simp) hA
  · simpa using loadVal_array64 (i := 1) (by simp) hA
  · simpa using loadVal_array64 (i := 2) (by simp) hA
  · simpa using loadVal_array64 (i := 3) (by simp) hA

public theorem pbtNumRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {n : PbtNumModel} (hm : (P ⋆ Eq mR) m) (hR : PbtNumRoAt p n mR) :
    PbtNumRoAt p n m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  rcases hR with ⟨h0, h1, h2, h3, l0, l1, l2, l3⟩
  exact ⟨h0, h1, h2, h3, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3⟩

public theorem pbtHomPtRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {pt : PbtHomPtModel} (hm : (P ⋆ Eq mR) m) (hR : PbtHomPtRoAt p pt mR) :
    PbtHomPtRoAt p pt m :=
  ⟨pbtNumRoAt_lift hm hR.1, pbtNumRoAt_lift hm hR.2.1,
   pbtNumRoAt_lift hm hR.2.2.1, pbtNumRoAt_lift hm hR.2.2.2⟩

public theorem pbtHomPlaneRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {pl : PbtHomPlaneModel} (hm : (P ⋆ Eq mR) m) (hR : PbtHomPlaneRoAt p pl mR) :
    PbtHomPlaneRoAt p pl m :=
  ⟨pbtNumRoAt_lift hm hR.1, pbtNumRoAt_lift hm hR.2.1,
   pbtNumRoAt_lift hm hR.2.2.1, pbtNumRoAt_lift hm hR.2.2.2⟩

public theorem pbtArenaLimbsAt_open {arenaPtr limbsPtr tmpPtr : BitVec 64} {st : PbtArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ R) m) :
    st.Wf ∧
    (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
     PbtU64ArrayAt limbsPtr st.limbs ⋆ R) m := by
  obtain ⟨ma, mb, hu, hdj, ⟨hwf, hinner⟩, hmb⟩ := sep_iff.mp hm
  exact ⟨hwf, fperm% (sep_iff.mpr ⟨ma, mb, hu, hdj, hinner, hmb⟩)⟩

private theorem pbtArenaLimbsAt_close {arenaPtr limbsPtr tmpPtr : BitVec 64} {st : PbtArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hwf : st.Wf)
    (hm : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
           PbtU64ArrayAt limbsPtr st.limbs ⋆ R) m) :
    (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ R) m := by
  have hm' : ((array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      PbtU64ArrayAt limbsPtr st.limbs) ⋆ R) m := by fperm hm
  obtain ⟨ma, mb, hu, hdj, hA, hB⟩ := sep_iff.mp hm'
  exact sep_iff.mpr ⟨ma, mb, hu, hdj, ⟨hwf, hA⟩, hB⟩

private theorem pbtArenaLimbsAt_store_len {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : PbtArenaState} (newLen : Nat) (hwf' : { st with len := newLen }.Wf)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
           PbtU64ArrayAt limbsPtr st.limbs ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr { st with len := newLen } ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 newLen)) := by
  have hmF : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      (PbtU64ArrayAt limbsPtr st.limbs ⋆ R)) m := by fperm hm
  obtain ⟨hok, hm'⟩ := store_array64 (BitVec.ofNat 64 newLen) (i := 1) (by simp) hmF
  have hm'' : (array64 arenaPtr
      [limbsPtr, BitVec.ofNat 64 newLen, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      PbtU64ArrayAt limbsPtr st.limbs ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 newLen)) := by
    simp only [List.set_cons_succ, List.set_cons_zero] at hm'; fperm hm'
  exact ⟨hok, pbtArenaLimbsAt_close hwf' hm''⟩

public theorem pbtNumInArena_extends {s1 s2 : PbtArenaState} {n : PbtNumModel}
    (hwf1 : s1.Wf) (hwf2 : s2.Wf) (hext : s1.Extends s2) (hn : PbtNumInArena s1 n) :
    PbtNumInArena s2 n ∧ pbtNumVal s2.limbs n = pbtNumVal s1.limbs n := by
  obtain ⟨hin, hwf, hval⟩ := pbtNumVal_extends hwf1 hwf2 hext hn.1 hn.2
  exact ⟨⟨hin, hwf⟩, hval⟩

public theorem pbtHomPtInArena_extends {s1 s2 : PbtArenaState} {p : PbtHomPtModel}
    (hwf1 : s1.Wf) (hwf2 : s2.Wf) (hext : s1.Extends s2) (hp : PbtHomPtInArena s1 p) :
    PbtHomPtInArena s2 p ∧ p.toHomPt3 s2.limbs = p.toHomPt3 s1.limbs := by
  obtain ⟨hx, hvx⟩ := pbtNumInArena_extends hwf1 hwf2 hext hp.1
  obtain ⟨hy, hvy⟩ := pbtNumInArena_extends hwf1 hwf2 hext hp.2.1
  obtain ⟨hz, hvz⟩ := pbtNumInArena_extends hwf1 hwf2 hext hp.2.2.1
  obtain ⟨hw, hvw⟩ := pbtNumInArena_extends hwf1 hwf2 hext hp.2.2.2
  exact ⟨⟨hx, hy, hz, hw⟩, by unfold PbtHomPtModel.toHomPt3; rw [hvx, hvy, hvz, hvw]⟩

public theorem pbtHomPlaneInArena_extends {s1 s2 : PbtArenaState} {pl : PbtHomPlaneModel}
    (hwf1 : s1.Wf) (hwf2 : s2.Wf) (hext : s1.Extends s2) (hp : PbtHomPlaneInArena s1 pl) :
    PbtHomPlaneInArena s2 pl ∧ pl.toHomPlane3 s2.limbs = pl.toHomPlane3 s1.limbs := by
  obtain ⟨ha, hva⟩ := pbtNumInArena_extends hwf1 hwf2 hext hp.1
  obtain ⟨hb, hvb⟩ := pbtNumInArena_extends hwf1 hwf2 hext hp.2.1
  obtain ⟨hc, hvc⟩ := pbtNumInArena_extends hwf1 hwf2 hext hp.2.2.1
  obtain ⟨hd, hvd⟩ := pbtNumInArena_extends hwf1 hwf2 hext hp.2.2.2
  exact ⟨⟨ha, hb, hc, hd⟩, by unfold PbtHomPlaneModel.toHomPlane3; rw [hva, hvb, hvc, hvd]⟩

/-! ## 2. `brep_pbt_bi_cmp_mag_wp` (`1`) & `brep_pbt_bi_cmp_wp` (`2`) -/

public theorem brep_pbt_bi_cmp_mag_wp (Γ : Env) :
    ∀ xs m Q X, brepPbtBiCmpMagSpec xs m Q X →
      Func.wp Γ brep_pbt_bi_cmp_mag.body xs m Q X := by
  dsimp [brep_pbt_bi_cmp_mag]
  rintro ⟨limbsPtr, offABv, lenABv, offBBv, lenBBv, ⟨⟩⟩ m Q X ⟨limbs, hArr, hWfA, hWfB, hQ⟩
  let na : PbtNumModel := ⟨offABv.toNat, lenABv.toNat, 0, 0⟩
  let nb : PbtNumModel := ⟨offBBv.toNat, lenBBv.toNat, 0, 0⟩
  have hLenLt := hArr.1
  have hSla : (pbtNumSlice limbs na).length = lenABv.toNat := pbtNumSlice_length hWfA.1 hWfA.2.1
  have hSlb : (pbtNumSlice limbs nb).length = lenBBv.toNat := pbtNumSlice_length hWfB.1 hWfB.2.1
  unfold Func.wp brep_pbt_bi_cmp_mag_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hltLen : lenABv.toNat < lenBBv.toNat := by assumption
      have hTopB : 0 < (pbtNumSlice limbs nb).getD ((pbtNumSlice limbs nb).length - 1) 0 := by
        rw [hSlb, pbtNumSlice_getD hWfB.1 hWfB.2.1 (by dsimp [nb]; omega)]
        have ht := hWfB.2.2.2.2.2 (by dsimp [nb]; omega)
        rwa [show nb.off + (nb.len - 1) = nb.off + nb.len - 1 by dsimp [nb]; omega]
      have hLtVal : pbtLimbsVal (pbtNumSlice limbs na) < pbtLimbsVal (pbtNumSlice limbs nb) :=
        pbtLimbsVal_lt_of_len_lt (pbt_slice_all_lt_base hWfA) hTopB
          (by rw [hSla, hSlb]; exact hltLen)
      have hSgn := pbt_intSign_lt (Int.ofNat_lt.mpr hLtVal)
      change Q ((0 : BitVec 64) - (1 : BitVec 64), ()) m
      rw [bv64_neg1_eq, ← hSgn]; exact hQ
    · ftactic =>
      have hgtLen : lenBBv.toNat < lenABv.toNat := by assumption
      have hTopA : 0 < (pbtNumSlice limbs na).getD ((pbtNumSlice limbs na).length - 1) 0 := by
        rw [hSla, pbtNumSlice_getD hWfA.1 hWfA.2.1 (by dsimp [na]; omega)]
        have ht := hWfA.2.2.2.2.2 (by dsimp [na]; omega)
        rwa [show na.off + (na.len - 1) = na.off + na.len - 1 by dsimp [na]; omega]
      have hLtVal : pbtLimbsVal (pbtNumSlice limbs nb) < pbtLimbsVal (pbtNumSlice limbs na) :=
        pbtLimbsVal_lt_of_len_lt (pbt_slice_all_lt_base hWfB) hTopA
          (by rw [hSla, hSlb]; exact hgtLen)
      have hSgn := pbt_intSign_gt (Int.ofNat_lt.mpr hLtVal)
      rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 by decide, ← hSgn]; exact hQ
    ftactic =>
    have hEqLen : lenABv.toNat = lenBBv.toNat := by omega
    floop_inv
      (inv := fun (i, ()) ml =>
        ml = m ∧ i.toNat ≤ lenABv.toNat ∧
        ∀ k, i.toNat ≤ k → k < lenABv.toNat →
          (pbtNumSlice limbs na).getD k 0 = (pbtNumSlice limbs nb).getD k 0)
      (μ := fun (i, ()) => i.toNat)
    · fjump; exact ⟨rfl, Nat.le_refl _, fun _ h1 h2 => by omega⟩
    · rename_i ih hiLe hEqHi
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hiPos : 0 < i.toNat := by omega
          have hSub := bv64_sub1_toNat_pbt hiPos
          let idx := i - 1#64
          have hIdxLt : idx.toNat < lenABv.toNat := by dsimp [idx]; omega
          have hAIdxLt : offABv.toNat + idx.toNat < limbs.length := by
            have := hWfA.1; have := hWfA.2.1; dsimp [na] at this; omega
          have hBIdxLt : offBBv.toNat + idx.toNat < limbs.length := by
            have := hWfB.1; have := hWfB.2.1; dsimp [nb] at this; omega
          have hOffAAdd : (offABv + idx).toNat = offABv.toNat + idx.toNat := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          have hOffBAdd : (offBBv + idx).toNat = offBBv.toNat + idx.toNat := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          have hLdA : loadVal m i64 (limbsPtr + (offABv + idx) * (8 : BitVec 64)) =
              some (BitVec.ofNat 64 (limbs[offABv.toNat + idx.toNat]'hAIdxLt)) := by
            rw [bv64_mul8_pbt, hOffAAdd]; exact (hArr.2 _ hAIdxLt).2
          have hLdB : loadVal m i64 (limbsPtr + (offBBv + idx) * (8 : BitVec 64)) =
              some (BitVec.ofNat 64 (limbs[offBBv.toNat + idx.toNat]'hBIdxLt)) := by
            rw [bv64_mul8_pbt, hOffBAdd]; exact (hArr.2 _ hBIdxLt).2
          have hLa64 := bv64_ofNat_toNat_pbt (hArr.2 _ hAIdxLt).1
          have hLb64 := bv64_ofNat_toNat_pbt (hArr.2 _ hBIdxLt).1
          have hSlAGet : (pbtNumSlice limbs na).getD idx.toNat 0 =
              limbs[offABv.toNat + idx.toNat]'hAIdxLt := by
            rw [pbtNumSlice_getD hWfA.1 hWfA.2.1 hIdxLt, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hAIdxLt]; rfl
          have hSlBGet : (pbtNumSlice limbs nb).getD idx.toNat 0 =
              limbs[offBBv.toNat + idx.toNat]'hBIdxLt := by
            rw [pbtNumSlice_getD hWfB.1 hWfB.2.1 (by dsimp [nb]; omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hBIdxLt]; rfl
          apply wp_load64_pbt hLdA; sym => fsteps_nogrp; ftactic =>
          apply wp_load64_pbt hLdB; sym =>
            fsteps_nogrp
            · ftactic =>
              have hLtVal : pbtLimbsVal (pbtNumSlice limbs na) <
                pbtLimbsVal (pbtNumSlice limbs nb) :=
                pbtLimbsVal_lt_of_hi_diff (k := idx.toNat) (by rw [hSla, hSlb]; exact hEqLen)
                  (by rw [hSla]; exact hIdxLt) (pbt_slice_all_lt_base hWfA)
                  (fun k hk1 hk2 =>
                    hEqHi k (by dsimp [idx] at hk1; omega) (by rw [hSla] at hk2; exact hk2))
                  (by rw [hSlAGet, hSlBGet]; omega)
              have hSgn := pbt_intSign_lt (Int.ofNat_lt.mpr hLtVal)
              change Q ((0 : BitVec 64) - (1 : BitVec 64), ()) m
              rw [bv64_neg1_eq, ← hSgn]; exact hQ
            · ftactic =>
              have hLtVal : pbtLimbsVal (pbtNumSlice limbs nb) <
                pbtLimbsVal (pbtNumSlice limbs na) :=
                pbtLimbsVal_lt_of_hi_diff (k := idx.toNat) (by rw [hSla, hSlb]; exact hEqLen.symm)
                  (by rw [hSlb]; omega) (pbt_slice_all_lt_base hWfB)
                  (fun k hk1 hk2 =>
                    (hEqHi k (by dsimp [idx] at hk1; omega) (by rw [hSlb] at hk2; omega)).symm)
                  (by rw [hSlAGet, hSlBGet]; omega)
              have hSgn := pbt_intSign_gt (Int.ofNat_lt.mpr hLtVal)
              rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 by decide, ← hSgn]; exact hQ
            · ftactic => dsimp [idx]; omega
            · ftactic =>
              refine ⟨rfl, by dsimp [idx]; omega, fun k hk1 hk2 => ?_⟩
              by_cases hki : k = idx.toNat
              · subst hki; rw [hSlAGet, hSlBGet]; omega
              · exact hEqHi k (by
                  have hIdxEq : (i - 1).toNat = i.toNat - 1 := hSub
                  have hIdxEq2 : idx.toNat = i.toNat - 1 := hSub
                  omega) hk2
        · ftactic =>
          have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
          have hi0 : i.toNat = 0 := by omega
          have hSlEq : pbtNumSlice limbs na = pbtNumSlice limbs nb := by
            apply List.ext_getElem (by rw [hSla, hSlb]; exact hEqLen)
            intro k hka hkb
            have heq := hEqHi k (by omega) (by rw [hSla] at hka; exact hka)
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkb] at heq
            simpa using heq
          rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 by decide,
            ← pbt_intSign_eq (congrArg (fun l => (pbtLimbsVal l : Int)) hSlEq)]
          exact hQ

#assert_std3 brep_pbt_bi_cmp_mag_wp

public theorem brep_pbt_bi_cmp_wp (Γ : Env)
    (hMag : Γ.Has "brep_pbt_bi_cmp_mag" brepPbtBiCmpMagSpec) :
    ∀ xs m Q X, brepPbtBiCmpSpec xs m Q X →
      Func.wp Γ brep_pbt_bi_cmp.body xs m Q X := by
  dsimp [brep_pbt_bi_cmp]
  rintro ⟨limbsPtr, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨limbs, a, b, hArr, hARo, hBRo, hWfA, hWfB, hQ⟩
  rcases hARo with ⟨haO, haL, haN, _, laO, laL, laN, _⟩
  rcases hBRo with ⟨hbO, hbL, hbN, _, lbO, lbL, lbN, _⟩
  have haL64 := bv64_ofNat_toNat_pbt haL; have hbL64 := bv64_ofNat_toNat_pbt hbL
  have haN64 := bv64_ofNat_toNat_pbt haN; have hbN64 := bv64_ofNat_toNat_pbt hbN
  have haO64 := bv64_ofNat_toNat_pbt haO; have hbO64 := bv64_ofNat_toNat_pbt hbO
  unfold Func.wp brep_pbt_bi_cmp_body
  apply wp_load64_pbt laL; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt lbL; sym => fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := []) (P := fun () ml => ml = m ∧ ¬ (a.len = 0 ∧ b.len = 0))
  · rintro _J ⟨⟩ ml ⟨rfl, hNotBoth0⟩
    apply wp_load64_pbt laN; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_pbt lbN; sym =>
      fsteps_nogrp
      · ftactic =>
        have ha0 := bv64_eq0_nat haL (by assumption)
        have hva := (pbtNumVal_eq_zero_iff hWfA).mpr ha0
        have hvb := (pbtNumVal_lt_zero_iff hWfB).mpr
          ⟨Nat.pos_of_ne_zero fun h => hNotBoth0 ⟨ha0, h⟩, bv64_eq1_nat hbN (by assumption)⟩
        have hSgn := pbt_intSign_gt (by omega : pbtNumVal limbs b < pbtNumVal limbs a)
        rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 by decide, ← hSgn]; exact hQ
      · ftactic =>
        have ha0 := bv64_eq0_nat haL (by assumption)
        have hva := (pbtNumVal_eq_zero_iff hWfA).mpr ha0
        have hvb := (pbtNumVal_gt_zero_iff hWfB).mpr
          ⟨Nat.pos_of_ne_zero fun h =>
            hNotBoth0 ⟨ha0, h⟩, bv64_ne1_zero_of_le1 hWfB.2.2.1 (by assumption)⟩
        have hSgn := pbt_intSign_lt (by omega : pbtNumVal limbs a < pbtNumVal limbs b)
        change Q ((0 : BitVec 64) - (1 : BitVec 64), ()) ml
        rw [bv64_neg1_eq, ← hSgn]; exact hQ
      · ftactic =>
        have hb0 := bv64_eq0_nat hbL (by assumption)
        have hvb := (pbtNumVal_eq_zero_iff hWfB).mpr hb0
        have hva := (pbtNumVal_lt_zero_iff hWfA).mpr
          ⟨Nat.pos_of_ne_zero fun h => hNotBoth0 ⟨h, hb0⟩, bv64_eq1_nat haN (by assumption)⟩
        have hSgn := pbt_intSign_lt (by omega : pbtNumVal limbs a < pbtNumVal limbs b)
        change Q ((0 : BitVec 64) - (1 : BitVec 64), ()) ml
        rw [bv64_neg1_eq, ← hSgn]; exact hQ
      · ftactic =>
        have hb0 := bv64_eq0_nat hbL (by assumption)
        have hvb := (pbtNumVal_eq_zero_iff hWfB).mpr hb0
        have hva := (pbtNumVal_gt_zero_iff hWfA).mpr
          ⟨Nat.pos_of_ne_zero fun h =>
            hNotBoth0 ⟨h, hb0⟩, bv64_ne1_zero_of_le1 hWfA.2.2.1 (by assumption)⟩
        have hSgn := pbt_intSign_gt (by omega : pbtNumVal limbs b < pbtNumVal limbs a)
        rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 by decide, ← hSgn]; exact hQ
      · ftactic =>
        have haNeg1 := bv64_eq1_nat haN (by assumption)
        have hbNeg0 : b.neg = 0 := Classical.byContradiction fun h0 => by
          have hne : BitVec.ofNat 64 a.neg ≠ BitVec.ofNat 64 b.neg := by assumption
          have : b.neg = 1 := by have := hWfB.2.2.1; omega
          exact hne (by rw [haNeg1, this])
        have hva := (pbtNumVal_lt_zero_iff hWfA).mpr ⟨bv64_ne0_pos (by assumption), haNeg1⟩
        have hvb := (pbtNumVal_gt_zero_iff hWfB).mpr ⟨bv64_ne0_pos (by assumption), hbNeg0⟩
        have hSgn := pbt_intSign_lt (by omega : pbtNumVal limbs a < pbtNumVal limbs b)
        change Q ((0 : BitVec 64) - (1 : BitVec 64), ()) ml
        rw [bv64_neg1_eq, ← hSgn]; exact hQ
      · ftactic =>
        have haNeg0 := bv64_ne1_zero_of_le1 hWfA.2.2.1 (by assumption)
        have hbNeg1 : b.neg = 1 := Classical.byContradiction fun h1 => by
          have hne : BitVec.ofNat 64 a.neg ≠ BitVec.ofNat 64 b.neg := by assumption
          have : b.neg = 0 := by have := hWfB.2.2.1; omega
          exact hne (by rw [haNeg0, this])
        have hva := (pbtNumVal_gt_zero_iff hWfA).mpr ⟨bv64_ne0_pos (by assumption), haNeg0⟩
        have hvb := (pbtNumVal_lt_zero_iff hWfB).mpr ⟨bv64_ne0_pos (by assumption), hbNeg1⟩
        have hSgn := pbt_intSign_gt (by omega : pbtNumVal limbs b < pbtNumVal limbs a)
        rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 by decide, ← hSgn]; exact hQ
      ftactic =>
      have hNegEq : a.neg = b.neg := by
        have := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 a.neg =
          BitVec.ofNat 64 b.neg)
        rwa [haN64, hbN64] at this
      apply wp_load64_pbt laO; sym => fsteps_nogrp; ftactic =>
      apply wp_load64_pbt lbO; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMag
      dsimp only [vals, Arg.val, brepPbtBiCmpMagSpec]
      refine ⟨limbs, hArr, ?_, ?_, ?_⟩
      · rw [haO64, haL64]; exact ⟨hWfA.1, hWfA.2.1, Nat.zero_le _, fun _ =>
          rfl, hWfA.2.2.2.2.1, hWfA.2.2.2.2.2⟩
      · rw [hbO64, hbL64]; exact ⟨hWfB.1, hWfB.2.1, Nat.zero_le _, fun _ =>
          rfl, hWfB.2.2.2.2.1, hWfB.2.2.2.2.2⟩
      · simp only [haO64, haL64, hbO64, hbL64]
        change wp _ _ _ _ _
        sym =>
          fsteps_nogrp
          · ftactic =>
            have haNeg1 := bv64_eq1_nat haN (by assumption)
            have hbNeg1 : b.neg = 1 := hNegEq.symm.trans haNeg1
            have hSgn : pbtIntSign (pbtNumVal limbs a - pbtNumVal limbs b) =
                -pbtIntSign ((pbtLimbsVal (pbtNumSlice limbs a) : Int) -
                  (pbtLimbsVal (pbtNumSlice limbs b) : Int)) := by
              unfold pbtNumVal pbtIntSign; dsimp only; simp only [haNeg1, hbNeg1, ↓reduceIte]
              split <;> (try split) <;> (try split) <;> omega
            have hNegBv : (0 : BitVec 64) -
                BitVec.ofInt 64 (pbtIntSign ((pbtLimbsVal (pbtNumSlice limbs a) : Int) -
                  (pbtLimbsVal (pbtNumSlice limbs b) : Int))) =
                BitVec.ofInt 64 (pbtIntSign (pbtNumVal limbs a - pbtNumVal limbs b)) := by
              rw [hSgn]; unfold pbtIntSign; split <;> (try split) <;> decide
            change Q ((0 : BitVec 64) - BitVec.ofInt 64 (pbtIntSign
              ((pbtLimbsVal (pbtNumSlice limbs a) : Int) - (pbtLimbsVal (pbtNumSlice limbs b) :
                Int))), ()) ml
            rw [hNegBv]; exact hQ
          · ftactic =>
            have haNeg0 := bv64_ne1_zero_of_le1 hWfA.2.2.1 (by assumption)
            have hbNeg0 : b.neg = 0 := hNegEq.symm.trans haNeg0
            have hSgn : pbtIntSign (pbtNumVal limbs a - pbtNumVal limbs b) =
                pbtIntSign ((pbtLimbsVal (pbtNumSlice limbs a) : Int) -
                  (pbtLimbsVal (pbtNumSlice limbs b) : Int)) := by
              unfold pbtNumVal; simp only [haNeg0, hbNeg0, show (0 = 1) = False by decide,
                ↓reduceIte]
            change Q (BitVec.ofInt 64 (pbtIntSign ((pbtLimbsVal (pbtNumSlice limbs a) : Int) -
              (pbtLimbsVal (pbtNumSlice limbs b) : Int))), ()) ml
            rw [← hSgn]; exact hQ
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hva := (pbtNumVal_eq_zero_iff hWfA).mpr (bv64_eq0_nat haL (by assumption))
        have hvb := (pbtNumVal_eq_zero_iff hWfB).mpr (bv64_eq0_nat hbL (by assumption))
        rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 by decide,
          ← pbt_intSign_eq (hva.trans hvb.symm)]
        exact hQ
      · ftactic => exact ⟨rfl, fun ⟨_, hb0⟩ =>
          (by assumption : BitVec.ofNat 64 b.len ≠ 0#64) (by rw [hb0])⟩
      · ftactic => exact ⟨rfl, fun ⟨ha0, _⟩ =>
          (by assumption : BitVec.ofNat 64 a.len ≠ 0#64) (by rw [ha0])⟩

#assert_std3 brep_pbt_bi_cmp_wp

/-! ## 4. `brep_pbt_mag_add_wp` (`3a`), `mag_sub_wp` (`3b`), & `bi_add_sub_wp` (`3`) -/

private theorem pbt_arena_ro2_open {arenaPtr limbsPtr tmpPtr aPtr bPtr outPtr : BitVec 64}
    {st : PbtArenaState} {a b : PbtNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm0 : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumSlot outPtr ⋆ R) m)
    (hRoR : ∀ mR, R mR → PbtNumRoAt aPtr a mR ∧ PbtNumRoAt bPtr b mR) :
    ∃ mR : Mem 64, R mR ∧ PbtNumRoAt aPtr a mR ∧ PbtNumRoAt bPtr b mR ∧
      PbtNumRoAt aPtr a m ∧ PbtNumRoAt bPtr b m ∧ st.Wf ∧
      (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ (PbtNumSlot outPtr ⋆ Eq mR)) m ∧
      (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
       PbtU64ArrayAt limbsPtr st.limbs ⋆ (PbtNumSlot outPtr ⋆ Eq mR)) m := by
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumSlot outPtr) ⋆ R) m)
  have hmEq0 : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ (PbtNumSlot outPtr ⋆ Eq mR)) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hARoR, hBRoR⟩ := hRoR mR hRm
  obtain ⟨hWf, hmAr0⟩ := pbtArenaLimbsAt_open hmEq0
  exact ⟨mR, hRm, hARoR, hBRoR, pbtNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hARoR,
    pbtNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hBRoR, hWf, hmEq0, hmAr0⟩

private theorem pbt_store_zero_wp {Γ : Env} {Q : Cont [i64]}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr limbsPtr tmpPtr outPtr : BitVec 64} {st : PbtArenaState} {target : Int}
    {R : Mem 64 → Prop} {mR m : Mem 64} (hWf : st.Wf) (hRm : R mR) (hT0 : target = 0)
    (hmEq : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ (PbtNumSlot outPtr ⋆ Eq mR)) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ res, PbtNumInArena st' res ∧ pbtNumVal st'.limbs res = target ∧
        (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumAt outPtr res ⋆ R) m') →
      (rc = 5#64 → (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot outPtr ⋆ R) m') →
      Q (rc, ()) m') :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 st.len)) (Arg.var outPtr)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 8#64, ()) } fun p1 =>
         Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p1.1)
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 16#64, ()) } fun p2 =>
            Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p2.1)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var outPtr, Arg.imm 24#64, ()) } fun p3 =>
               Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p3.1)
                 (Expr.ret (Arg.imm 1#64, ())))))) m := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hLLen :=
    hWf.2.2.1; have hM : pbtMaxCount = 0x0FFFFFFF := rfl
  let rz : PbtNumModel := ⟨st.len, 0, 0, 0⟩
  obtain ⟨ok0, ok1, ok2, ok3, hmOut⟩ := pbtNumSlot_store rz (by dsimp [rz]; omega)
    (by dsimp [rz]; omega) (by dsimp [rz]; omega) (by dsimp [rz]; omega)
    (fperm% hmEq : (PbtNumSlot outPtr ⋆ _) m)
  apply wp_store64_pbt ok0; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_imm_pbt ok1; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_imm_pbt ok2; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_imm_pbt ok3; sym => fsteps_nogrp; ftactic =>
  apply hQ 1#64 st _ (Or.inl rfl) hWf (pbtArenaExtends_refl st)
  · intro _; refine ⟨rz, ⟨by dsimp [rz]; omega, ⟨by dsimp [rz]; omega, by dsimp [rz]; omega,
      by dsimp [rz]; omega, fun _ => rfl, fun _ hk => by dsimp [rz] at hk; omega,
      fun hk => by dsimp [rz] at hk; omega⟩⟩,
      by rw [hT0]; unfold pbtNumVal pbtNumSlice; simp [rz, pbtLimbsVal],
      fperm% (sep_eq_to_pred_pbt hRm (fperm% hmOut : (_ ⋆ Eq mR) _))⟩
  · intro h; exact absurd h (by decide)

private theorem pbt_limb_load_at {limbsPtr : BitVec 64} {curL : List Nat} {off : Nat} {k :
  BitVec 64}
    {R : Mem 64 → Prop} {ml : Mem 64} (hoff64 : (BitVec.ofNat 64 off).toNat = off)
    (hIdx : off + k.toNat < curL.length) (hLt64 : off + k.toNat < 2 ^ 64)
    (hm : (PbtU64ArrayAt limbsPtr curL ⋆ R) ml) :
    loadVal ml i64 (limbsPtr + (BitVec.ofNat 64 off + k) * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (curL[off + k.toNat]'hIdx)) := by
  have hAdd : (BitVec.ofNat 64 off + k).toNat = off + k.toNat := by
    rw [BitVec.toNat_add, hoff64, Nat.mod_eq_of_lt hLt64]
  rw [bv64_mul8_pbt, hAdd]; exact pbtU64ArrayAt_load hIdx hm

private theorem pbt_limb_store_at {limbsPtr : BitVec 64} {curL : List Nat} {base : Nat} (v :
  Nat) {k : BitVec 64}
    {R : Mem 64 → Prop} {ml : Mem 64} (hBase64 : (BitVec.ofNat 64 base).toNat = base)
    (hv : v < 2 ^ 64) (hIdx : base + k.toNat < curL.length) (hLt64 : base + k.toNat < 2 ^ 64)
    (hm : (PbtU64ArrayAt limbsPtr curL ⋆ R) ml) :
    storeOk ml i64 (limbsPtr + (BitVec.ofNat 64 base + k) * (8 : BitVec 64)) ∧
    (PbtU64ArrayAt limbsPtr (curL.set (base + k.toNat) v) ⋆ R)
      (storeMem ml i64 (limbsPtr + (BitVec.ofNat 64 base + k) * (8 :
        BitVec 64)) (BitVec.ofNat 64 v)) := by
  have hAdd : (BitVec.ofNat 64 base + k).toNat = base + k.toNat := by
    rw [BitVec.toNat_add, hBase64, Nat.mod_eq_of_lt hLt64]
  obtain ⟨ok, hm'⟩ := pbtU64ArrayAt_store v hv hIdx hm
  have hA : limbsPtr + BitVec.ofNat 64 (8 * (base + k.toNat)) =
      limbsPtr + (BitVec.ofNat 64 base + k) * (8 : BitVec 64) := by rw [bv64_mul8_pbt, hAdd]
  rw [← hA]; exact ⟨ok, hm'⟩

private theorem pbt_arena_commit_wp {Γ : Env} {Q : Cont [i64]}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr limbsPtr tmpPtr outPtr rnegBv olBv : BitVec 64}
    {st : PbtArenaState} {finL : List Nat} {mag : Nat} {R : Mem 64 → Prop} {mR mlF : Mem 64}
    (hWf : st.Wf) (hRm : R mR) (hRn01 : rnegBv.toNat ≤ 1)
    (hOlPos : 0 < olBv.toNat) (hOlFit : olBv.toNat ≤ st.cap - st.len)
    (hFLen : finL.length = st.cap) (hFPref : ∀ i, i < st.len → finL.getD i 0 = st.limbs.getD i 0)
    (hFBd : ∀ j, j < olBv.toNat → finL.getD (st.len + j) 0 < pbtLimbBase)
    (hFTop : 0 < finL.getD (st.len + olBv.toNat - 1) 0)
    (hFVal : pbtLimbsVal ((finL.drop st.len).take olBv.toNat) = mag)
    (hFM : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
            PbtU64ArrayAt limbsPtr finL ⋆ PbtNumSlot outPtr ⋆ Eq mR) mlF)
    (hQ : ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ res, PbtNumInArena st' res ∧
        pbtNumVal st'.limbs res = (if rnegBv.toNat = 1 then -(mag : Int) else (mag : Int)) ∧
        (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumAt outPtr res ⋆ R) m') →
      (rc = 5#64 → (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot outPtr ⋆ R) m') →
      Q (rc, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (BitVec.ofNat 64 st.len), Arg.var olBv, ()) } fun nl =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var arenaPtr, Arg.imm 8#64, ()) } fun al =>
       Expr.store (t := i64) (Arg.var nl.1) (Arg.var al.1)
         (Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 st.len)) (Arg.var outPtr)
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 8#64, ()) } fun olp =>
            Expr.store (t := i64) (Arg.var olBv) (Arg.var olp.1)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var outPtr, Arg.imm 16#64, ()) } fun rnp =>
               Expr.store (t := i64) (Arg.var rnegBv) (Arg.var rnp.1)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var outPtr, Arg.imm 24#64, ()) } fun opp =>
                  Expr.store (t := i64) (Arg.imm 0#64) (Arg.var opp.1)
                    (Expr.ret (Arg.imm 1#64, ()))))))) mlF := by
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1; have hLimbsBd := hWf.2.2.2
  have hM : pbtMaxCount = 0x0FFFFFFF := rfl
  have hStLen64 := bv64_ofNat_toNat_pbt (n := st.len) (by omega)
  have hNewLenBv : BitVec.ofNat 64 st.len + olBv = BitVec.ofNat 64 (st.len + olBv.toNat) :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, hStLen64, Nat.mod_eq_of_lt (by omega),
      bv64_ofNat_toNat_pbt (by omega)])
  let st' : PbtArenaState := ⟨finL, st.len + olBv.toNat, st.cap⟩
  have hWf' : st'.Wf := by
    refine ⟨by dsimp [st']; omega, hCapLeMax, hFLen, fun idx hidx => ?_⟩
    dsimp only [st'] at hidx; by_cases hlt : idx < st.len
    · rw [hFPref idx hlt]; exact hLimbsBd idx hlt
    · have := hFBd (idx - st.len) (by omega); rwa [show st.len + (idx - st.len) =
        idx by omega] at this
  let resN : PbtNumModel := ⟨st.len, olBv.toNat, rnegBv.toNat, 0⟩
  have hRnBvEq : rnegBv = BitVec.ofNat 64 rnegBv.toNat :=
    BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat_pbt (by omega)])
  have hOlBvEq : olBv = BitVec.ofNat 64 olBv.toNat :=
    BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat_pbt (by omega)])
  obtain ⟨okLen, hmLen⟩ := pbtArenaLimbsAt_store_len (st :=
    ⟨finL, st.len, st.cap⟩) (st.len + olBv.toNat) hWf' (by fperm hFM)
  obtain ⟨ok0, ok1, ok2, ok3, hmOut⟩ := pbtNumSlot_store resN (by dsimp [resN]; omega)
    (by dsimp [resN]; omega) (by dsimp [resN]; omega) (by dsimp [resN]; omega)
    (fperm% hmLen : (PbtNumSlot outPtr ⋆ _) _)
  clear hFM
  sym => fsteps_nogrp; ftactic =>
  rw [hNewLenBv]; apply wp_store64_pbt okLen; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_pbt ok0; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_pbt ok1; conv => arg 5; arg 4; rw [hOlBvEq]
  sym => fsteps_nogrp; ftactic =>
  rw [hRnBvEq]; apply wp_store64_pbt ok2; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_imm_pbt ok3; sym => fsteps_nogrp; ftactic =>
  apply hQ 1#64 st' _ (Or.inl rfl) hWf' ⟨rfl, by dsimp [st']; omega, hFPref⟩
  · intro _
    refine ⟨resN, ⟨by dsimp [resN, st']; omega,
      ⟨by dsimp [resN, st']; omega, by dsimp [resN, st']; omega,
      hRn01, fun h0 => by dsimp [resN] at h0; omega,
      fun j hj => hFBd j (by dsimp [resN] at hj; omega), fun _ => hFTop⟩⟩,
      by unfold pbtNumVal; dsimp only [resN, st']
         rw [show pbtNumSlice finL ⟨st.len, olBv.toNat, rnegBv.toNat, 0⟩ =
           (finL.drop st.len).take olBv.toNat from rfl, hFVal],
      fperm% (sep_eq_to_pred_pbt hRm (fperm% hmOut : (_ ⋆ Eq mR) _))⟩
  · intro h; exact absurd h (by decide)

public theorem brep_pbt_mag_add_wp (Γ : Env) :
    ∀ xs m Q X, brepPbtMagAddSpec xs m Q X →
      Func.wp Γ brep_pbt_mag_add.body xs m Q X := by
  dsimp [brep_pbt_mag_add]
  rintro ⟨arenaPtr, hiPtr, loPtr, rnegBv, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, hi, lo, R, hInHi, hInLo, hHiPos, hLoLeHi, hRn01, hm0, hRoR, hQ⟩
  obtain ⟨mR, hRm, _, _, hHiRo, hLoRo, hWf, _, hmAr0⟩ :=
    pbt_arena_ro2_open hm0 hRoR
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1
  have hLimbsLen := hWf.2.2.1; have hLimbsBd := hWf.2.2.2
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl
  have hMaxBv : (0x0FFFFFFF : BitVec 64).toNat = pbtMaxCount := rfl
  have hBaseV : pbtLimbBase = 0x100000000 := rfl
  have hStLen64 := bv64_ofNat_toNat_pbt (n := st.len) (by omega)
  have hStCap64 := bv64_ofNat_toNat_pbt (n := st.cap) (by omega)
  have hHiO64 := bv64_ofNat_toNat_pbt hHiRo.1; have hHiL64 := bv64_ofNat_toNat_pbt hHiRo.2.1
  have hLoO64 := bv64_ofNat_toNat_pbt hLoRo.1; have hLoL64 := bv64_ofNat_toNat_pbt hLoRo.2.1
  have hCapSub : (BitVec.ofNat 64 st.cap - BitVec.ofNat 64 st.len).toNat = st.cap - st.len := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hStLen64, hStCap64]; exact hLenLeCap),
      hStCap64, hStLen64]
  unfold Func.wp brep_pbt_mag_add_body
  apply wp_load64_pbt hHiRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hHiRo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hLoRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hLoRo.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic => apply hQ 5#64 st m (Or.inr rfl) hWf (pbtArenaExtends_refl st) (fun h =>
        absurd h (by decide)) (fun _ => hm0)
    · ftactic => apply hQ 5#64 st m (Or.inr rfl) hWf (pbtArenaExtends_refl st) (fun h =>
        absurd h (by decide)) (fun _ => hm0)
    ftactic =>
    have hHiLeSt := hInHi.1
    have hHiLtMax : hi.len < pbtMaxCount := by omega
    have hHi1Nat : (BitVec.ofNat 64 hi.len + 1).toNat = hi.len + 1 := by
      change (BitVec.ofNat 64 hi.len + 1#64).toNat = hi.len + 1
      rw [BitVec.toNat_add, hHiL64, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hHiFit : hi.len + 1 ≤ st.cap - st.len := by
      have h1Bv : (1 : BitVec 64).toNat = 1 := rfl
      omega
    floop_inv
      (inv := fun (carry, k, ()) ml =>
        k.toNat ≤ hi.len ∧ carry.toNat ≤ 1 ∧
        ∃ curLimbs : List Nat,
          curLimbs.length = st.cap ∧
          (∀ i, i < st.len → curLimbs.getD i 0 = st.limbs.getD i 0) ∧
          (∀ j, j < k.toNat → curLimbs.getD (st.len + j) 0 < pbtLimbBase) ∧
          pbtLimbsVal ((curLimbs.drop st.len).take k.toNat) + pbtLimbBase ^ k.toNat * carry.toNat =
            pbtLimbsVal ((pbtNumSlice st.limbs hi).take k.toNat) +
            pbtLimbsVal ((pbtNumSlice st.limbs lo).take k.toNat) ∧
          (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
           PbtU64ArrayAt limbsPtr curLimbs ⋆ PbtNumSlot outPtr ⋆ Eq mR) ml)
      (μ := fun (_, k, ()) => hi.len - k.toNat)
    · fjump
      exact ⟨Nat.zero_le _, by decide, st.limbs, hLimbsLen, fun _ _ => rfl,
        fun _ hj => by simp at hj, by simp [pbtLimbsVal], by fperm hmAr0⟩
    · rename_i ml ih hkLe hCr01 curLimbs hCurLen hPrefEq hOutBd hSumInv hCurM
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hkLt : k.toNat < hi.len := by omega
          have hk1Nat := bv64_add1_toNat_pbt (x := k) (by omega)
          have hHiIdx : hi.off + k.toNat < curLimbs.length := by have := hInHi.1; omega
          have hLdHi := pbt_limb_load_at hHiO64 hHiIdx (by omega)
            (fperm% hCurM : (PbtU64ArrayAt limbsPtr curLimbs ⋆ _) ml)
          have hHiGet : curLimbs[hi.off + k.toNat]'hHiIdx = st.limbs.getD (hi.off + k.toNat) 0 := by
            have h1 := hPrefEq (hi.off + k.toNat) (by have := hInHi.1; omega)
            rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hHiIdx,
              Option.getD_some] at h1
          have hHiLtB : curLimbs[hi.off + k.toNat]'hHiIdx < pbtLimbBase := by
            rw [hHiGet]; exact hInHi.2.2.2.2.2.1 k.toNat hkLt
          apply wp_load64_pbt hLdHi; sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64])
            (P := fun (lbBv, ()) ml' =>
              ml' = ml ∧ lbBv = BitVec.ofNat 64
                (if k.toNat < lo.len then st.limbs.getD (lo.off + k.toNat) 0 else 0))
          · rintro _Jlb ⟨lbBv, ⟨⟩⟩ ml' ⟨hEqMl, rfl⟩
            subst hEqMl
            let laN := curLimbs[hi.off + k.toNat]'hHiIdx
            let lbN := if k.toNat < lo.len then st.limbs.getD (lo.off + k.toNat) 0 else 0
            have hLbLtB : lbN < pbtLimbBase := by
              dsimp [lbN]; split
              · rename_i h; exact hInLo.2.2.2.2.2.1 k.toNat h
              · unfold pbtLimbBase; omega
            have hSumBv : (BitVec.ofNat 64 laN + BitVec.ofNat 64 lbN + carry).toNat =
                laN + lbN + carry.toNat := by
              have h1 : (BitVec.ofNat 64 laN + BitVec.ofNat 64 lbN).toNat = laN + lbN := by
                rw [BitVec.toNat_add, bv64_ofNat_toNat_pbt (by omega),
                  bv64_ofNat_toNat_pbt (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
            let sumN := laN + lbN + carry.toNat
            let loW := sumN % pbtLimbBase; let crN := sumN / pbtLimbBase
            have hLoLtB : loW < pbtLimbBase := Nat.mod_lt _ (by omega)
            have hLoBv : ((BitVec.ofNat 64 laN + BitVec.ofNat 64 lbN + carry) &&& 0xFFFFFFFF#64) =
                BitVec.ofNat 64 loW := by
              apply BitVec.eq_of_toNat_eq
              rw [bv64_mask32_toNat, hSumBv, bv64_ofNat_toNat_pbt (by omega)]
            have hCrBv : ((BitVec.ofNat 64 laN + BitVec.ofNat 64 lbN + carry) >>> 32#64).toNat =
              crN := by
              rw [bv64_shr32_toNat, hSumBv]
            have hDstIdx : st.len + k.toNat < curLimbs.length := by omega
            obtain ⟨okSt, hmSt⟩ := pbt_limb_store_at loW hStLen64 (by omega) hDstIdx (by omega)
              (fperm% hCurM : (PbtU64ArrayAt limbsPtr curLimbs ⋆ _) ml')
            have hHiStep := pbt_slice_take_step (k := k.toNat) hInHi.2
            have hLoStep := pbt_slice_take_step (k := k.toNat) hInLo.2
            simp only [hkLt, ↓reduceIte, ← hHiGet] at hHiStep
            sym => fsteps_nogrp; ftactic =>
            change wp _ _ _ (Expr.store (t := i64)
              (Arg.var ((BitVec.ofNat 64 laN + BitVec.ofNat 64 lbN +
                carry) &&& 0xFFFFFFFF#64)) _ _) ml'
            rw [hLoBv]; apply wp_store64_pbt okSt; sym =>
              fsteps_nogrp
              · ftactic => have hk1' : (k + 1).toNat = k.toNat + 1 := hk1Nat; omega
              · ftactic =>
                have hk1' : (k + 1).toNat = k.toNat + 1 := hk1Nat
                rw [hk1']
                have hCrBv' : ((BitVec.ofNat 64 curLimbs[hi.off + k.toNat] +
                    BitVec.ofNat 64 (if k.toNat < lo.len then st.limbs.getD (lo.off +
                      k.toNat) 0 else 0) +
                    carry) >>> 32).toNat = crN := hCrBv
                rw [hCrBv']
                refine ⟨by omega, by dsimp [crN, sumN, pbtLimbBase]; omega,
                  curLimbs.set (st.len + k.toNat) loW,
                  by simp [hCurLen],
                  pbt_set_pref_preserve (by omega) (by omega) hDstIdx hPrefEq,
                  pbt_set_out_bd hDstIdx hLoLtB hOutBd, ?_, by fperm hmSt⟩
                rw [pbtLimbsVal_drop_take_set_hi hDstIdx, hHiStep, hLoStep]
                have hdm : loW + pbtLimbBase * crN = sumN := by
                  dsimp [loW, crN]; rw [Nat.add_comm]; exact Nat.div_add_mod sumN pbtLimbBase
                have hmul : pbtLimbBase ^ k.toNat * loW + pbtLimbBase ^ (k.toNat + 1) * crN =
                    pbtLimbBase ^ k.toNat * sumN := by
                  rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_add, hdm]
                have hsumEq : pbtLimbBase ^ k.toNat * sumN =
                    pbtLimbBase ^ k.toNat * curLimbs[hi.off + k.toNat] +
                    pbtLimbBase ^ k.toNat *
                      (if k.toNat < lo.len then st.limbs.getD (lo.off + k.toNat) 0 else 0) +
                    pbtLimbBase ^ k.toNat * carry.toNat := by
                  dsimp [sumN, laN, lbN]; rw [Nat.mul_add, Nat.mul_add]
                omega
          · intro Jlb hJlb; sym =>
              fsteps_nogrp
              · ftactic =>
                have hkl : k.toNat < lo.len := by omega
                have hLoIdx : lo.off + k.toNat < curLimbs.length := by have := hInLo.1; omega
                have hLdLo := pbt_limb_load_at hLoO64 hLoIdx (by omega)
                  (fperm% hCurM : (PbtU64ArrayAt limbsPtr curLimbs ⋆ _) ml)
                have hLoGet : curLimbs[lo.off + k.toNat]'hLoIdx = st.limbs.getD (lo.off +
                  k.toNat) 0 := by
                  have h1 := hPrefEq (lo.off + k.toNat) (by have := hInLo.1; omega)
                  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLoIdx,
                    Option.getD_some] at h1
                apply wp_load64_pbt hLdLo; sym => fsteps_nogrp; ftactic =>
                  exact ⟨rfl, by simp [hkl, hLoGet]⟩
              · ftactic =>
                have hkl : ¬ k.toNat < lo.len := by omega
                exact ⟨rfl, by simp [hkl]⟩
        · ftactic =>
          have hkEq : k.toNat = hi.len := by omega
          rw [hkEq] at hSumInv hOutBd
          rw [pbtLimbsVal_take_ge (xs := pbtNumSlice st.limbs hi)
                (by rw [pbtNumSlice_length hInHi.2.1 hInHi.2.2.1]; exact Nat.le_refl _),
              pbtLimbsVal_take_ge (xs := pbtNumSlice st.limbs lo)
                (by rw [pbtNumSlice_length hInLo.2.1 hInLo.2.2.1]; exact hLoLeHi)] at hSumInv
          apply wp_join_group (ts := [i64])
            (P := fun (olBv, ()) mlF =>
              ∃ (finL : List Nat) (outLen : Nat),
                olBv = BitVec.ofNat 64 outLen ∧ 0 < outLen ∧ outLen ≤ hi.len + 1 ∧
                finL.length = st.cap ∧
                (∀ i, i < st.len → finL.getD i 0 = st.limbs.getD i 0) ∧
                (∀ j, j < outLen → finL.getD (st.len + j) 0 < pbtLimbBase) ∧
                0 < finL.getD (st.len + outLen - 1) 0 ∧
                pbtLimbsVal ((finL.drop st.len).take outLen) =
                  pbtLimbsVal (pbtNumSlice st.limbs hi) + pbtLimbsVal (pbtNumSlice st.limbs lo) ∧
                (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap,
                  tmpPtr] ⋆
                 PbtU64ArrayAt limbsPtr finL ⋆ PbtNumSlot outPtr ⋆ Eq mR) mlF)
          · rintro _Jcr ⟨olBv, ⟨⟩⟩ mlF ⟨finL, outLen, rfl, hOlPos, hOlLe,
              hFLen, hFPref, hFBd, hFTop, hFVal, hFM⟩
            have hOl64 := bv64_ofNat_toNat_pbt (n := outLen) (by omega)
            exact pbt_arena_commit_wp hWf hRm hRn01 (by rw [hOl64]; exact hOlPos)
              (by rw [hOl64]; omega) hFLen hFPref (by rw [hOl64]; exact hFBd)
              (by rw [hOl64]; exact hFTop) (by rw [hOl64]; exact hFVal) hFM hQ
          · intro Jcr hJcr; sym =>
              fsteps_nogrp
              · ftactic =>
                have hCr1 : carry.toNat = 1 := Classical.byContradiction fun h =>
                  (by assumption : carry ≠ 0#64)
                    (BitVec.eq_of_toNat_eq (by change carry.toNat = 0; omega))
                have hCrEq : carry = BitVec.ofNat 64 1 := BitVec.eq_of_toNat_eq (by rw [hCr1]; rfl)
                have hTopIdx : st.len + hi.len < curLimbs.length := by omega
                have hTopAdd : (BitVec.ofNat 64 st.len + BitVec.ofNat 64 hi.len).toNat = st.len +
                  hi.len := by
                  rw [BitVec.toNat_add, hStLen64, hHiL64, Nat.mod_eq_of_lt (by omega)]
                obtain ⟨okSt, hmSt⟩ := pbtU64ArrayAt_store 1 (by decide) hTopIdx
                  (fperm% hCurM : (PbtU64ArrayAt limbsPtr curLimbs ⋆ _) ml)
                have hAddrTop : limbsPtr + BitVec.ofNat 64 (8 * (st.len + hi.len)) =
                    limbsPtr + (BitVec.ofNat 64 st.len + BitVec.ofNat 64 hi.len) * (8 :
                      BitVec 64) := by
                  rw [bv64_mul8_pbt, hTopAdd]
                rw [hAddrTop] at okSt hmSt
                change wp _ _ _ (Expr.store (t := i64) (Arg.var carry) _ _) ml
                rw [hCrEq]; apply wp_store64_pbt okSt; sym => fsteps_nogrp; ftactic =>
                refine ⟨curLimbs.set (st.len + hi.len) 1, hi.len + 1,
                  BitVec.eq_of_toNat_eq (by rw [hHi1Nat, bv64_ofNat_toNat_pbt (by omega)]),
                  by omega, by omega, by simp [hCurLen],
                  pbt_set_pref_preserve (by omega) (by omega) hTopIdx hPrefEq,
                  pbt_set_out_bd hTopIdx (by unfold pbtLimbBase; omega) hOutBd, ?_, ?_,
                    by fperm hmSt⟩
                · rw [show st.len + (hi.len + 1) - 1 = st.len + hi.len by omega,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hCurLen]; omega),
                    Option.getD_some, List.getElem_set_self]; omega
                · rw [pbtLimbsVal_drop_take_set_hi hTopIdx, ← hSumInv, hCr1, Nat.mul_one]
              · ftactic =>
                have hCr0 : carry.toNat = 0 := congrArg BitVec.toNat (by assumption : carry = 0#64)
                rw [hCr0, Nat.mul_zero, Nat.add_zero] at hSumInv
                have hGePow : pbtLimbBase ^ (hi.len - 1) ≤
                  pbtLimbsVal ((curLimbs.drop st.len).take hi.len) := by
                  rw [hSumInv]; have := pbtLimbsVal_ge_pow_of_wf hInHi.2 hHiPos; omega
                have hSlLen : ((curLimbs.drop st.len).take hi.len).length = hi.len := by
                  simp [hCurLen]; omega
                have hTopPos : 0 < curLimbs.getD (st.len + hi.len - 1) 0 := by
                  have hp := pbtLimbsVal_top_pos_of_ge_pow (xs :=
                    (curLimbs.drop st.len).take hi.len)
                    (by rw [hSlLen]; exact hHiPos)
                    (fun w hw => by
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
                      have := hOutBd j (by rw [hSlLen] at hj; exact hj)
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                        Option.getD_some] at this
                      simpa [List.getElem_take, List.getElem_drop] using this)
                    (by rw [hSlLen]; exact hGePow)
                  simp only [hSlLen, List.getElem_take, List.getElem_drop] at hp
                  rw [show st.len + hi.len - 1 = st.len + (hi.len - 1) by omega,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hp
                exact ⟨curLimbs, hi.len, rfl, hHiPos, by omega, hCurLen, hPrefEq, hOutBd, hTopPos,
                  hSumInv, hCurM⟩

#assert_std3 brep_pbt_mag_add_wp

public theorem brep_pbt_mag_sub_wp (Γ : Env) :
    ∀ xs m Q X, brepPbtMagSubSpec xs m Q X →
      Func.wp Γ brep_pbt_mag_sub.body xs m Q X := by
  dsimp [brep_pbt_mag_sub]
  rintro ⟨arenaPtr, hiPtr, loPtr, rnegBv, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, hi, lo, R, hInHi, hInLo, hHiPos, hLoLeHi, hRn01, hLoLtHi, hm0, hRoR, hQ⟩
  obtain ⟨mR, hRm, _, _, hHiRo, hLoRo, hWf, _, hmAr0⟩ :=
    pbt_arena_ro2_open hm0 hRoR
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1
  have hLimbsLen := hWf.2.2.1; have hLimbsBd := hWf.2.2.2
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl
  have hMaxBv : (0x0FFFFFFF : BitVec 64).toNat = pbtMaxCount := rfl
  have hBaseV : pbtLimbBase = 0x100000000 := rfl
  have hStLen64 := bv64_ofNat_toNat_pbt (n := st.len) (by omega)
  have hStCap64 := bv64_ofNat_toNat_pbt (n := st.cap) (by omega)
  have hHiO64 := bv64_ofNat_toNat_pbt hHiRo.1; have hHiL64 := bv64_ofNat_toNat_pbt hHiRo.2.1
  have hLoO64 := bv64_ofNat_toNat_pbt hLoRo.1; have hLoL64 := bv64_ofNat_toNat_pbt hLoRo.2.1
  have hCapSub : (BitVec.ofNat 64 st.cap - BitVec.ofNat 64 st.len).toNat = st.cap - st.len := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hStLen64, hStCap64]; exact hLenLeCap),
      hStCap64, hStLen64]
  unfold Func.wp brep_pbt_mag_sub_body
  apply wp_load64_pbt hHiRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hHiRo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hLoRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hLoRo.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic => apply hQ 5#64 st m (Or.inr rfl) hWf (pbtArenaExtends_refl st) (fun h =>
        absurd h (by decide)) (fun _ => hm0)
    ftactic =>
    have hHiFit : hi.len ≤ st.cap - st.len := by omega
    floop_inv
      (inv := fun (borrow, k, ()) ml =>
        k.toNat ≤ hi.len ∧ borrow.toNat ≤ 1 ∧
        ∃ curLimbs : List Nat,
          curLimbs.length = st.cap ∧
          (∀ i, i < st.len → curLimbs.getD i 0 = st.limbs.getD i 0) ∧
          (∀ j, j < k.toNat → curLimbs.getD (st.len + j) 0 < pbtLimbBase) ∧
          pbtLimbsVal ((curLimbs.drop st.len).take k.toNat) +
            pbtLimbsVal ((pbtNumSlice st.limbs lo).take k.toNat) =
            pbtLimbsVal ((pbtNumSlice st.limbs hi).take k.toNat) +
            pbtLimbBase ^ k.toNat * borrow.toNat ∧
          (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
           PbtU64ArrayAt limbsPtr curLimbs ⋆ PbtNumSlot outPtr ⋆ Eq mR) ml)
      (μ := fun (_, k, ()) => hi.len - k.toNat)
    · fjump
      exact ⟨Nat.zero_le _, by decide, st.limbs, hLimbsLen, fun _ _ => rfl,
        fun _ hj => by simp at hj, by simp [pbtLimbsVal], by fperm hmAr0⟩
    · rename_i ml ih hkLe hBr01 curLimbs hCurLen hPrefEq hOutBd hSumInv hCurM
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hkLt : k.toNat < hi.len := by omega
          have hk1Nat := bv64_add1_toNat_pbt (x := k) (by have := hInHi.1; omega)
          have hHiIdx : hi.off + k.toNat < curLimbs.length := by have := hInHi.1; omega
          have hLdHi := pbt_limb_load_at hHiO64 hHiIdx (by omega)
            (fperm% hCurM : (PbtU64ArrayAt limbsPtr curLimbs ⋆ _) ml)
          have hHiGet : curLimbs[hi.off + k.toNat]'hHiIdx = st.limbs.getD (hi.off + k.toNat) 0 := by
            have h1 := hPrefEq (hi.off + k.toNat) (by have := hInHi.1; omega)
            rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hHiIdx,
              Option.getD_some] at h1
          have hHiLtB : curLimbs[hi.off + k.toNat]'hHiIdx < pbtLimbBase := by
            rw [hHiGet]; exact hInHi.2.2.2.2.2.1 k.toNat hkLt
          apply wp_load64_pbt hLdHi; sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64])
            (P := fun (lbBv, ()) ml' =>
              ml' = ml ∧ lbBv = BitVec.ofNat 64
                (if k.toNat < lo.len then st.limbs.getD (lo.off + k.toNat) 0 else 0))
          · rintro _Jlb ⟨lbBv, ⟨⟩⟩ ml' ⟨hEqMl, rfl⟩
            subst hEqMl
            let laN := curLimbs[hi.off + k.toNat]'hHiIdx
            let lbN := if k.toNat < lo.len then st.limbs.getD (lo.off + k.toNat) 0 else 0
            have hLbLtB : lbN < pbtLimbBase := by
              dsimp [lbN]; split
              · rename_i h; exact hInLo.2.2.2.2.2.1 k.toNat h
              · unfold pbtLimbBase; omega
            have hNeedAdd : (BitVec.ofNat 64 lbN + borrow).toNat = lbN + borrow.toNat := by
              rw [BitVec.toNat_add, bv64_ofNat_toNat_pbt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hDstIdx : st.len + k.toNat < curLimbs.length := by omega
            have hLa64 := bv64_ofNat_toNat_pbt (n := laN) (by omega)
            have hHiStep := pbt_slice_take_step (k := k.toNat) hInHi.2
            have hLoStep := pbt_slice_take_step (k := k.toNat) hInLo.2
            simp only [hkLt, ↓reduceIte, ← hHiGet] at hHiStep
            sym => fsteps_nogrp; ftactic =>
            apply wp_join_group (ts := [i64])
              (P := fun (br', ()) ml2 =>
                br'.toNat ≤ 1 ∧ ∃ curL' : List Nat,
                  curL'.length = st.cap ∧
                  (∀ i, i < st.len → curL'.getD i 0 = st.limbs.getD i 0) ∧
                  (∀ j, j < k.toNat + 1 → curL'.getD (st.len + j) 0 < pbtLimbBase) ∧
                  pbtLimbsVal ((curL'.drop st.len).take (k.toNat + 1)) +
                    pbtLimbsVal ((pbtNumSlice st.limbs lo).take (k.toNat + 1)) =
                    pbtLimbsVal ((pbtNumSlice st.limbs hi).take (k.toNat + 1)) +
                    pbtLimbBase ^ (k.toNat + 1) * br'.toNat ∧
                  (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len,
                    BitVec.ofNat 64 st.cap, tmpPtr] ⋆
                   PbtU64ArrayAt limbsPtr curL' ⋆ PbtNumSlot outPtr ⋆ Eq mR) ml2)
            · rintro _Jbr ⟨br', ⟨⟩⟩ ml2 ⟨hBr01', curL', hCL', hPr', hBd', hSum', hM'⟩
              sym =>
                fsteps_nogrp
                · ftactic => have hk1' : (k + 1).toNat = k.toNat + 1 := hk1Nat; omega
                · ftactic =>
                  have hk1' : (k + 1).toNat = k.toNat + 1 := hk1Nat
                  rw [hk1']; exact ⟨by omega, hBr01', curL', hCL', hPr', hBd', hSum', hM'⟩
            · intro Jbr hJbr; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hGe : lbN + borrow.toNat ≤ laN := by omega
                  let dVal := laN - (lbN + borrow.toNat)
                  have hDBv : BitVec.ofNat 64 laN - (BitVec.ofNat 64 lbN + borrow) =
                    BitVec.ofNat 64 dVal := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hLa64, hNeedAdd]; exact hGe),
                      hLa64, hNeedAdd, bv64_ofNat_toNat_pbt (by dsimp [dVal]; omega)]
                  obtain ⟨okSt, hmSt⟩ :=
                    pbt_limb_store_at dVal hStLen64 (by dsimp [dVal]; omega) hDstIdx (by omega)
                    (fperm% hCurM : (PbtU64ArrayAt limbsPtr curLimbs ⋆ _) ml')
                  rw [hDBv]; apply wp_store64_pbt okSt; sym => fsteps_nogrp; ftactic =>
                  refine ⟨curLimbs.set (st.len + k.toNat) dVal, by simp [hCurLen],
                    pbt_set_pref_preserve (by omega) (by omega) hDstIdx hPrefEq,
                    pbt_set_out_bd hDstIdx (by dsimp [dVal]; omega) hOutBd, ?_, by fperm hmSt⟩
                  rw [pbtLimbsVal_drop_take_set_hi hDstIdx, hHiStep, hLoStep]
                  have h1 : pbtLimbBase ^ k.toNat * dVal +
                      pbtLimbBase ^ k.toNat *
                        (if k.toNat < lo.len then st.limbs.getD (lo.off + k.toNat) 0 else 0) +
                      pbtLimbBase ^ k.toNat * borrow.toNat =
                      pbtLimbBase ^ k.toNat * curLimbs[hi.off + k.toNat] := by
                    rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; dsimp [dVal, laN, lbN]; omega
                  have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
                  rw [h0Bv, Nat.mul_zero, Nat.add_zero]; omega
                · ftactic =>
                  have hLtN : laN < lbN + borrow.toNat := by omega
                  let dVal := laN + pbtLimbBase - (lbN + borrow.toNat)
                  have hDBv : BitVec.ofNat 64 laN + 0x100000000#64 -
                      (BitVec.ofNat 64 lbN + borrow) = BitVec.ofNat 64 dVal := by
                    apply BitVec.eq_of_toNat_eq
                    have hA1 : (BitVec.ofNat 64 laN + 0x100000000#64).toNat = laN + pbtLimbBase :=
                      by
                      rw [BitVec.toNat_add, hLa64,
                        show (0x100000000#64 : BitVec 64).toNat = pbtLimbBase from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hA1, hNeedAdd]; omega),
                      hA1, hNeedAdd, bv64_ofNat_toNat_pbt (by dsimp [dVal]; omega)]
                  obtain ⟨okSt, hmSt⟩ :=
                    pbt_limb_store_at dVal hStLen64 (by dsimp [dVal]; omega) hDstIdx (by omega)
                    (fperm% hCurM : (PbtU64ArrayAt limbsPtr curLimbs ⋆ _) ml')
                  change wp _ _ _ (Expr.store (t := i64)
                    (Arg.var (BitVec.ofNat 64 laN + 0x100000000#64 - (BitVec.ofNat 64 lbN +
                      borrow))) _ _) ml'
                  rw [hDBv]; apply wp_store64_pbt okSt; sym => fsteps_nogrp; ftactic =>
                  refine ⟨curLimbs.set (st.len + k.toNat) dVal, by simp [hCurLen],
                    pbt_set_pref_preserve (by omega) (by omega) hDstIdx hPrefEq,
                    pbt_set_out_bd hDstIdx (by dsimp [dVal]; omega) hOutBd, ?_, by fperm hmSt⟩
                  rw [pbtLimbsVal_drop_take_set_hi hDstIdx, hHiStep, hLoStep]
                  have h1 : pbtLimbBase ^ k.toNat * dVal +
                      pbtLimbBase ^ k.toNat *
                        (if k.toNat < lo.len then st.limbs.getD (lo.off + k.toNat) 0 else 0) +
                      pbtLimbBase ^ k.toNat * borrow.toNat =
                      pbtLimbBase ^ k.toNat * curLimbs[hi.off + k.toNat] +
                      pbtLimbBase ^ (k.toNat + 1) := by
                    rw [Nat.pow_succ, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
                    congr 1; dsimp [dVal, laN, lbN]; omega
                  have h1Bv : (1 : BitVec 64).toNat = 1 := rfl
                  rw [h1Bv, Nat.mul_one]; omega
          · intro Jlb hJlb; sym =>
              fsteps_nogrp
              · ftactic =>
                have hkl : k.toNat < lo.len := by omega
                have hLoIdx : lo.off + k.toNat < curLimbs.length := by have := hInLo.1; omega
                have hLdLo := pbt_limb_load_at hLoO64 hLoIdx (by omega)
                  (fperm% hCurM : (PbtU64ArrayAt limbsPtr curLimbs ⋆ _) ml)
                have hLoGet : curLimbs[lo.off + k.toNat]'hLoIdx = st.limbs.getD (lo.off +
                  k.toNat) 0 := by
                  have h1 := hPrefEq (lo.off + k.toNat) (by have := hInLo.1; omega)
                  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLoIdx,
                    Option.getD_some] at h1
                apply wp_load64_pbt hLdLo; sym => fsteps_nogrp; ftactic =>
                  exact ⟨rfl, by simp [hkl, hLoGet]⟩
              · ftactic =>
                have hkl : ¬ k.toNat < lo.len := by omega
                exact ⟨rfl, by simp [hkl]⟩
        · ftactic =>
          have hkEq : k.toNat = hi.len := by omega
          rw [hkEq] at hSumInv hOutBd
          rw [pbtLimbsVal_take_ge (xs := pbtNumSlice st.limbs lo)
                (by rw [pbtNumSlice_length hInLo.2.1 hInLo.2.2.1]; exact hLoLeHi),
              pbtLimbsVal_take_ge (xs := pbtNumSlice st.limbs hi)
                (by rw [pbtNumSlice_length hInHi.2.1 hInHi.2.2.1]; exact Nat.le_refl _)] at hSumInv
          have hOutLtPow : pbtLimbsVal ((curLimbs.drop st.len).take hi.len) <
            pbtLimbBase ^ hi.len := by
            have h := pbtLimbsVal_lt_pow ((curLimbs.drop st.len).take hi.len) fun w hw => by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
              have hj' : j < hi.len := by simp [hCurLen] at hj; omega
              have := hOutBd j hj'
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                Option.getD_some] at this
              simpa [List.getElem_take, List.getElem_drop] using this
            have hl : ((curLimbs.drop st.len).take hi.len).length = hi.len := by
              simp [hCurLen]; omega
            rwa [hl] at h
          have hBr0 : borrow.toNat = 0 := by
            by_cases hb1 : borrow.toNat = 1
            · rw [hb1, Nat.mul_one] at hSumInv; omega
            · omega
          rw [hBr0, Nat.mul_zero, Nat.add_zero] at hSumInv
          have hDiffVal : pbtLimbsVal ((curLimbs.drop st.len).take hi.len) =
              pbtLimbsVal (pbtNumSlice st.limbs hi) - pbtLimbsVal (pbtNumSlice st.limbs lo) := by
                omega
          floop_inv
            (inv := fun (olBv, ()) mlT =>
              mlT = ml ∧ olBv.toNat ≤ hi.len ∧
              pbtLimbsVal ((curLimbs.drop st.len).take olBv.toNat) =
                pbtLimbsVal (pbtNumSlice st.limbs hi) - pbtLimbsVal (pbtNumSlice st.limbs lo))
            (μ := fun (olBv, ()) => olBv.toNat)
          · fjump; exact ⟨rfl, by rw [hHiL64]; exact Nat.le_refl _, by rw [hHiL64]; exact hDiffVal⟩
          · rename_i ihT hOlLe hOlVal
            apply wp_join_group (ts := [])
              (P := fun () mlE => mlE = ml ∧ 0 < olBv.toNat ∧
                0 < curLimbs.getD (st.len + olBv.toNat - 1) 0)
            · rintro _Je ⟨⟩ mlE ⟨rfl, hOlPos, hTopNz⟩
              exact pbt_arena_commit_wp (olBv := olBv) hWf hRm hRn01 hOlPos (by omega) hCurLen
                hPrefEq (fun j hj => hOutBd j (by omega)) hTopNz hOlVal hCurM hQ
            · intro Je hJe
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hOlPos : 0 < olBv.toNat := by omega
                  have hTopIdx : st.len + (olBv.toNat - 1) < curLimbs.length := by omega
                  have hAddr : (BitVec.ofNat 64 st.len + olBv - 1#64).toNat = st.len + (olBv.toNat -
                    1) := by
                    have h1 : (BitVec.ofNat 64 st.len + olBv).toNat = st.len + olBv.toNat := by
                      rw [BitVec.toNat_add, hStLen64, Nat.mod_eq_of_lt (by omega)]
                    have h1Bv : (1#64 : BitVec 64).toNat = 1 := rfl
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1, h1Bv]; omega), h1, h1Bv]
                    omega
                  have hLdTop : loadVal ml i64
                      (limbsPtr + (BitVec.ofNat 64 st.len + olBv - 1#64) * (8 : BitVec 64)) =
                      some (BitVec.ofNat 64 (curLimbs[st.len + (olBv.toNat - 1)]'hTopIdx)) := by
                    rw [bv64_mul8_pbt, hAddr]
                    exact pbtU64ArrayAt_load hTopIdx (fperm% hCurM :
                      (PbtU64ArrayAt limbsPtr curLimbs ⋆ _) ml)
                  have hTopLt64 : curLimbs[st.len + (olBv.toNat - 1)]'hTopIdx < 2 ^ 64 := by
                    have := hOutBd (olBv.toNat - 1) (by omega)
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopIdx,
                      Option.getD_some] at this; omega
                  apply wp_load64_pbt hLdTop; sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hSub : (olBv - 1).toNat = olBv.toNat - 1 := bv64_sub1_toNat_pbt hOlPos
                      omega
                    · ftactic =>
                      have hSub : (olBv - 1).toNat = olBv.toNat - 1 := bv64_sub1_toNat_pbt hOlPos
                      have hTop0 := bv64_eq0_nat hTopLt64 (by assumption)
                      refine ⟨rfl, by omega, ?_⟩
                      rw [hSub]
                      have hkD : olBv.toNat - 1 < (curLimbs.drop st.len).length := by
                        simp [hCurLen]; omega
                      have htr := pbtLimbsVal_trim_zero hkD (by simp [List.getElem_drop, hTop0])
                      rw [show olBv.toNat - 1 + 1 = olBv.toNat by omega] at htr; rwa [← htr]
                    · ftactic =>
                      have hTopNz := bv64_ne0_pos (by assumption : BitVec.ofNat 64 _ ≠ 0#64)
                      refine ⟨rfl, hOlPos, ?_⟩
                      rw [show st.len + olBv.toNat - 1 = st.len + (olBv.toNat - 1) by omega,
                        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopIdx]; exact hTopNz
                · ftactic =>
                  have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
                  have hOl0 : olBv.toNat = 0 := by omega
                  rw [hOl0] at hOlVal; simp [pbtLimbsVal] at hOlVal; omega

#assert_std3 brep_pbt_mag_sub_wp

public theorem brep_pbt_bi_add_sub_wp (Γ : Env)
    (hMag : Γ.Has "brep_pbt_bi_cmp_mag" brepPbtBiCmpMagSpec)
    (hAdd : Γ.Has "brep_pbt_mag_add" brepPbtMagAddSpec)
    (hSub : Γ.Has "brep_pbt_mag_sub" brepPbtMagSubSpec) :
    ∀ xs m Q X, brepPbtBiAddSubSpec xs m Q X →
      Func.wp Γ brep_pbt_bi_add_sub.body xs m Q X := by
  dsimp [brep_pbt_bi_add_sub]
  rintro ⟨arenaPtr, aPtr, bPtr, flipBv, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm0, hRoR, hQ⟩
  obtain ⟨mR, hRm, _, _, hARo, hBRo, hWf, hmEq0, hmAr0⟩ :=
    pbt_arena_ro2_open hm0 hRoR
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1; have hLimbsLen := hWf.2.2.1
  have hALeSt := hInA.1; have hBLeSt := hInB.1
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl
  have hAOff64 := bv64_ofNat_toNat_pbt hARo.1; have hALen64 := bv64_ofNat_toNat_pbt hARo.2.1
  have hANeg64 := bv64_ofNat_toNat_pbt hARo.2.2.1
  have hBOff64 := bv64_ofNat_toNat_pbt hBRo.1; have hBLen64 := bv64_ofNat_toNat_pbt hBRo.2.1
  have hFlip01 : flipBv.toNat % 2 ≤ 1 := by omega
  have hFlipBv : (flipBv &&& 1#64) = BitVec.ofNat 64 (flipBv.toNat % 2) := by
    apply BitVec.eq_of_toNat_eq; rw [bv64_and1_toNat, bv64_ofNat_toNat_pbt (by omega)]
  let bEffNeg : Nat := if b.len = 0 then 0 else if b.neg = flipBv.toNat % 2 then 0 else 1
  have hBEff01 : bEffNeg ≤ 1 := by dsimp [bEffNeg]; split <;> (try split) <;> omega
  let target : Int :=
    if flipBv.toNat % 2 = 0 then pbtNumVal st.limbs a + pbtNumVal st.limbs b
    else pbtNumVal st.limbs a - pbtNumVal st.limbs b
  have hTargetVal : target =
      (if a.neg = 1 then -(pbtLimbsVal (pbtNumSlice st.limbs a) : Int)
       else (pbtLimbsVal (pbtNumSlice st.limbs a) : Int)) +
      (if bEffNeg = 1 then -(pbtLimbsVal (pbtNumSlice st.limbs b) : Int)
       else (pbtLimbsVal (pbtNumSlice st.limbs b) : Int)) := by
    dsimp only [target, bEffNeg]; unfold pbtNumVal
    by_cases hbl : b.len = 0
    · have hb0 := hInB.2.2.2.2.1 hbl
      have hvb : pbtLimbsVal (pbtNumSlice st.limbs b) = 0 := by simp [pbtNumSlice, hbl, pbtLimbsVal]
      simp only [hbl, hb0, hvb, ↓reduceIte, show (0 = 1) = False by decide]; split <;> omega
    · have hbN := hInB.2.2.2.1
      by_cases hfl : flipBv.toNat % 2 = 0
      · simp only [hbl, hfl, ↓reduceIte]
        by_cases hbn : b.neg = 1
        · simp [hbn]
        · have hb0 : b.neg = 0 := by omega
          simp [hb0]
      · have hfl1 : flipBv.toNat % 2 = 1 := by omega
        simp only [hbl, hfl1, ↓reduceIte]
        by_cases hbn : b.neg = 1
        · simp [hbn]
        · have hb0 : b.neg = 0 := by omega
          simp [hb0]; try omega
  unfold Func.wp brep_pbt_bi_add_sub_body
  apply wp_load64_pbt hARo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hBRo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := [i64]) (P :=
    fun (anegBv, ()) ml => ml = m ∧ anegBv = BitVec.ofNat 64 a.neg)
  · rintro _Ja ⟨anegBv, ⟨⟩⟩ ml ⟨rfl, rfl⟩
    sym => fsteps_nogrp; ftactic =>
    apply wp_join_group (ts := [i64]) (P :=
      fun (bnegBv, ()) ml1 => ml1 = ml ∧ bnegBv = BitVec.ofNat 64 bEffNeg)
    · rintro _Jb ⟨bnegBv, ⟨⟩⟩ ml1 ⟨rfl, rfl⟩
      sym => fsteps_nogrp; ftactic =>
      apply wp_join_group (ts := []) (P := fun () ml2 => ml2 = ml1 ∧ ¬ (a.len = 0 ∧ b.len = 0))
      · rintro _Jz ⟨⟩ ml2 ⟨rfl, hNotBoth0⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
            have ha0 := bv64_eq0_nat hARo.2.1 (by assumption)
            have hbPos : 0 < b.len := Nat.pos_of_ne_zero fun h => hNotBoth0 ⟨ha0, h⟩
            apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepPbtMagAddSpec]
            refine ⟨limbsPtr, tmpPtr, st, b, a, R, hInB, hInA, hbPos, by omega,
              by rw [bv64_ofNat_toNat_pbt (by omega)]; exact hBEff01, hm0,
              fun m' hm' => ⟨(hRoR m' hm').2, (hRoR m' hm').1⟩, ?_⟩
            have hTeq : (if (BitVec.ofNat 64 bEffNeg).toNat = 1 then
                -((pbtLimbsVal (pbtNumSlice st.limbs b) + pbtLimbsVal (pbtNumSlice st.limbs a) :
                  Nat) : Int)
              else ((pbtLimbsVal (pbtNumSlice st.limbs b) + pbtLimbsVal (pbtNumSlice st.limbs a) :
                Nat) : Int)) = target := by
              rw [bv64_ofNat_toNat_pbt (by omega), hTargetVal]
              have hva : pbtLimbsVal (pbtNumSlice st.limbs a) = 0 := by
                simp [pbtNumSlice, ha0, pbtLimbsVal]
              rw [hInA.2.2.2.2.1 ha0, hva]; by_cases h1 : bEffNeg = 1 <;> simp [h1]
            rw [hTeq]; exact hQ
          · ftactic =>
            have hb0 := bv64_eq0_nat hBRo.2.1 (by assumption)
            have haPos : 0 < a.len := Nat.pos_of_ne_zero fun h => hNotBoth0 ⟨h, hb0⟩
            apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepPbtMagAddSpec]
            refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, haPos, by omega,
              by rw [hANeg64]; exact hInA.2.2.2.1, hm0, hRoR, ?_⟩
            have hTeq : (if (BitVec.ofNat 64 a.neg).toNat = 1 then
                -((pbtLimbsVal (pbtNumSlice st.limbs a) + pbtLimbsVal (pbtNumSlice st.limbs b) :
                  Nat) : Int)
              else ((pbtLimbsVal (pbtNumSlice st.limbs a) + pbtLimbsVal (pbtNumSlice st.limbs b) :
                Nat) : Int)) = target := by
              rw [hANeg64, hTargetVal]
              have hvb : pbtLimbsVal (pbtNumSlice st.limbs b) = 0 := by
                simp [pbtNumSlice, hb0, pbtLimbsVal]
              have hbn0 : bEffNeg = 0 := by dsimp [bEffNeg]; simp [hb0]
              rw [hbn0, hvb]; by_cases h1 : a.neg = 1 <;> simp [h1]
            rw [hTeq]; exact hQ
          · ftactic =>
            have haPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 a.len ≠ 0#64)
            have hNegEq : a.neg = bEffNeg := by
              have := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 a.neg =
                BitVec.ofNat 64 bEffNeg)
              rwa [hANeg64, bv64_ofNat_toNat_pbt (by omega)] at this
            have hGe : b.len ≤ a.len := by omega
            apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepPbtMagAddSpec]
            refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, haPos, hGe,
              by rw [hANeg64]; exact hInA.2.2.2.1, hm0, hRoR, ?_⟩
            have hTeq : (if (BitVec.ofNat 64 a.neg).toNat = 1 then
                -((pbtLimbsVal (pbtNumSlice st.limbs a) + pbtLimbsVal (pbtNumSlice st.limbs b) :
                  Nat) : Int)
              else ((pbtLimbsVal (pbtNumSlice st.limbs a) + pbtLimbsVal (pbtNumSlice st.limbs b) :
                Nat) : Int)) = target := by
              rw [hANeg64, hTargetVal, ← hNegEq]
              by_cases h1 : a.neg = 1
              · simp only [h1, ↓reduceIte, Int.natCast_add]; rw [Int.neg_add]
              · simp only [h1, ↓reduceIte, Int.natCast_add]
            rw [hTeq]; exact hQ
          · ftactic =>
            have hbPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.len ≠ 0#64)
            have hNegEq : a.neg = bEffNeg := by
              have := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 a.neg =
                BitVec.ofNat 64 bEffNeg)
              rwa [hANeg64, bv64_ofNat_toNat_pbt (by omega)] at this
            have hLe : a.len ≤ b.len := by omega
            apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepPbtMagAddSpec]
            refine ⟨limbsPtr, tmpPtr, st, b, a, R, hInB, hInA, hbPos, hLe,
              by rw [hANeg64]; exact hInA.2.2.2.1, hm0,
              fun m' hm' => ⟨(hRoR m' hm').2, (hRoR m' hm').1⟩, ?_⟩
            have hTeq : (if (BitVec.ofNat 64 a.neg).toNat = 1 then
                -((pbtLimbsVal (pbtNumSlice st.limbs b) + pbtLimbsVal (pbtNumSlice st.limbs a) :
                  Nat) : Int)
              else ((pbtLimbsVal (pbtNumSlice st.limbs b) + pbtLimbsVal (pbtNumSlice st.limbs a) :
                Nat) : Int)) = target := by
              rw [hANeg64, hTargetVal, ← hNegEq]
              by_cases h1 : a.neg = 1
              · simp only [h1, ↓reduceIte, Int.natCast_add]; rw [Int.neg_add, Int.add_comm]
              · simp only [h1, ↓reduceIte, Int.natCast_add]; rw [Int.add_comm]
            rw [hTeq]; exact hQ
          ftactic =>
          have haPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 a.len ≠ 0#64)
          have hbPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.len ≠ 0#64)
          have hOppNeg : a.neg ≠ bEffNeg := fun h =>
            (by assumption : BitVec.ofNat 64 a.neg ≠ BitVec.ofNat 64 bEffNeg) (by rw [h])
          have hArrRo : PbtU64RoArrayAt limbsPtr st.limbs ml2 :=
            pbtU64ArrayAt_to_ro (by omega) (fperm% hmAr0 : (PbtU64ArrayAt limbsPtr st.limbs ⋆
              _) ml2)
          apply wp_load64_pbt hARo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
          apply wp_load64_pbt hBRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMag; dsimp only [vals, Arg.val, brepPbtBiCmpMagSpec]
          refine ⟨st.limbs, hArrRo, ?_, ?_, ?_⟩
          · rw [hAOff64, hALen64]; exact ⟨hInA.2.1, hInA.2.2.1, Nat.zero_le _, fun _ =>
              rfl, hInA.2.2.2.2.2.1, hInA.2.2.2.2.2.2⟩
          · rw [hBOff64, hBLen64]; exact ⟨hInB.2.1, hInB.2.2.1, Nat.zero_le _, fun _ =>
              rfl, hInB.2.2.2.2.2.1, hInB.2.2.2.2.2.2⟩
          · simp only [hAOff64, hALen64, hBOff64, hBLen64]
            let magA := pbtLimbsVal (pbtNumSlice st.limbs a)
            let magB := pbtLimbsVal (pbtNumSlice st.limbs b)
            change wp _ _ _ _ _
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hMagEq : magA = magB := by
                  have hz := pbt_intSign_bv_eq0 (by assumption :
                    BitVec.ofInt 64 (pbtIntSign ((magA : Int) - (magB : Int))) = 0#64)
                  omega
                have hT0 : target = 0 := by
                  rw [hTargetVal]; have := hInA.2.2.2.1
                  by_cases ha1 : a.neg = 1 <;> by_cases hb1 : bEffNeg = 1 <;>
                    simp [ha1, hb1, show pbtLimbsVal (pbtNumSlice st.limbs a) =
                      pbtLimbsVal (pbtNumSlice st.limbs b) from hMagEq] at hOppNeg ⊢ <;> omega
                exact pbt_store_zero_wp hWf hRm hT0 hmEq0 hQ
              · ftactic =>
                have hLt : magB < magA := by
                  have hp := pbt_intSign_bv_sgt0 (by assumption : (0#64 :
                    BitVec 64).slt (BitVec.ofInt 64 (pbtIntSign ((magA : Int) - (magB : Int)))) =
                      true)
                  omega
                have hLeLen : b.len ≤ a.len := Classical.byContradiction fun hgt => by
                  have hTopB : 0 < (pbtNumSlice st.limbs b).getD ((pbtNumSlice st.limbs b).length -
                    1) 0 := by
                    rw [pbtNumSlice_length hInB.2.1 hInB.2.2.1,
                      pbtNumSlice_getD hInB.2.1 hInB.2.2.1 (by omega)]
                    have ht := hInB.2.2.2.2.2.2 hbPos
                    rwa [show b.off + (b.len - 1) = b.off + b.len - 1 by omega]
                  have := pbtLimbsVal_lt_of_len_lt (pbt_slice_all_lt_base hInA.2) hTopB
                    (by rw [pbtNumSlice_length hInA.2.1 hInA.2.2.1,
                      pbtNumSlice_length hInB.2.1 hInB.2.2.1]; omega)
                  dsimp [magA, magB] at hLt; omega
                apply wp_call_of_spec; apply hSub; dsimp only [vals, Arg.val, brepPbtMagSubSpec]
                refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, haPos, hLeLen,
                  by rw [hANeg64]; exact hInA.2.2.2.1, hLt, hm0, hRoR, ?_⟩
                have hTeq : (if (BitVec.ofNat 64 a.neg).toNat = 1 then
                    -((pbtLimbsVal (pbtNumSlice st.limbs a) - pbtLimbsVal (pbtNumSlice st.limbs b) :
                      Nat) : Int)
                  else ((pbtLimbsVal (pbtNumSlice st.limbs a) -
                    pbtLimbsVal (pbtNumSlice st.limbs b) : Nat) : Int)) = target := by
                  have hLeBA : pbtLimbsVal (pbtNumSlice st.limbs b) ≤
                    pbtLimbsVal (pbtNumSlice st.limbs a) :=
                    Nat.le_of_lt hLt
                  rw [hANeg64, hTargetVal, Int.ofNat_sub hLeBA]; have := hInA.2.2.2.1
                  by_cases ha1 : a.neg = 1 <;> by_cases hb1 : bEffNeg = 1
                  · exact absurd (ha1.trans hb1.symm) hOppNeg
                  · simp only [ha1, hb1, ↓reduceIte]
                    rw [Int.neg_sub, Int.sub_eq_add_neg, Int.add_comm]
                  · simp only [ha1, hb1, ↓reduceIte]; exact Int.sub_eq_add_neg
                  · exact absurd (by omega : a.neg = bEffNeg) hOppNeg
                rw [hTeq]; exact hQ
              · ftactic =>
                have hLt : magA < magB := by
                  have hn := pbt_intSign_bv_slt0
                    (by assumption : BitVec.ofInt 64 (pbtIntSign ((magA : Int) - (magB : Int))) ≠
                      0#64)
                    (by assumption : (0#64 : BitVec 64).slt (BitVec.ofInt 64 (pbtIntSign ((magA :
                      Int) - (magB : Int)))) = false)
                  omega
                have hLeLen : a.len ≤ b.len := Classical.byContradiction fun hgt => by
                  have hTopA : 0 < (pbtNumSlice st.limbs a).getD ((pbtNumSlice st.limbs a).length -
                    1) 0 := by
                    rw [pbtNumSlice_length hInA.2.1 hInA.2.2.1,
                      pbtNumSlice_getD hInA.2.1 hInA.2.2.1 (by omega)]
                    have ht := hInA.2.2.2.2.2.2 haPos
                    rwa [show a.off + (a.len - 1) = a.off + a.len - 1 by omega]
                  have := pbtLimbsVal_lt_of_len_lt (pbt_slice_all_lt_base hInB.2) hTopA
                    (by rw [pbtNumSlice_length hInA.2.1 hInA.2.2.1,
                      pbtNumSlice_length hInB.2.1 hInB.2.2.1]; omega)
                  dsimp [magA, magB] at hLt; omega
                apply wp_call_of_spec; apply hSub; dsimp only [vals, Arg.val, brepPbtMagSubSpec]
                refine ⟨limbsPtr, tmpPtr, st, b, a, R, hInB, hInA, hbPos, hLeLen,
                  by rw [bv64_ofNat_toNat_pbt (by omega)]; exact hBEff01, hLt, hm0,
                  fun m' hm' => ⟨(hRoR m' hm').2, (hRoR m' hm').1⟩, ?_⟩
                have hTeq : (if (BitVec.ofNat 64 bEffNeg).toNat = 1 then
                    -((pbtLimbsVal (pbtNumSlice st.limbs b) - pbtLimbsVal (pbtNumSlice st.limbs a) :
                      Nat) : Int)
                  else ((pbtLimbsVal (pbtNumSlice st.limbs b) -
                    pbtLimbsVal (pbtNumSlice st.limbs a) : Nat) : Int)) = target := by
                  have hLeAB : pbtLimbsVal (pbtNumSlice st.limbs a) ≤
                    pbtLimbsVal (pbtNumSlice st.limbs b) :=
                    Nat.le_of_lt hLt
                  rw [bv64_ofNat_toNat_pbt (by omega), hTargetVal, Int.ofNat_sub hLeAB]
                  have := hInA.2.2.2.1
                  by_cases ha1 : a.neg = 1 <;> by_cases hb1 : bEffNeg = 1
                  · exact absurd (ha1.trans hb1.symm) hOppNeg
                  · simp only [ha1, hb1, ↓reduceIte]
                    rw [Int.sub_eq_add_neg, Int.add_comm]
                  · simp only [ha1, hb1, ↓reduceIte]
                    rw [Int.neg_sub, Int.sub_eq_add_neg]
                  · exact absurd (by omega : a.neg = bEffNeg) hOppNeg
                rw [hTeq]; exact hQ
      · intro Jz hJz; sym =>
          fsteps_nogrp
          · ftactic =>
            have ha0 := bv64_eq0_nat hARo.2.1 (by assumption)
            have hb0 := bv64_eq0_nat hBRo.2.1 (by assumption)
            have hT0 : target = 0 := by
              dsimp [target]; rw [(pbtNumVal_eq_zero_iff hInA.2).mpr ha0,
                (pbtNumVal_eq_zero_iff hInB.2).mpr hb0]; split <;> rfl
            exact pbt_store_zero_wp hWf hRm hT0 hmEq0 hQ
          · ftactic => exact ⟨rfl, fun ⟨_, hb0⟩ =>
              (by assumption : BitVec.ofNat 64 b.len ≠ 0#64) (by rw [hb0])⟩
          · ftactic => exact ⟨rfl, fun ⟨ha0, _⟩ =>
              (by assumption : BitVec.ofNat 64 a.len ≠ 0#64) (by rw [ha0])⟩
    · intro Jb hJb; sym =>
        fsteps_nogrp
        · ftactic =>
          apply wp_load64_pbt hBRo.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
          have hbNe0 : b.len ≠ 0 := Nat.ne_of_gt (bv64_ne0_pos (by assumption))
          refine ⟨rfl, BitVec.eq_of_toNat_eq ?_⟩
          change (BitVec.ofNat 64 b.neg ^^^ (flipBv &&& 1#64)).toNat =
            (BitVec.ofNat 64 bEffNeg).toNat
          rw [hFlipBv, bv64_xor01_toNat hInB.2.2.2.1 hFlip01, bv64_ofNat_toNat_pbt (by omega)]
          dsimp [bEffNeg]; simp [hbNe0]
        · ftactic => have hb0 :=
            bv64_eq0_nat hBRo.2.1 (by assumption); exact ⟨rfl, by dsimp [bEffNeg]; simp [hb0]⟩
  · intro Ja hJa; sym =>
      fsteps_nogrp
      · ftactic => apply wp_load64_pbt hARo.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
          exact ⟨rfl, rfl⟩
      · ftactic => have ha0 :=
          bv64_eq0_nat hARo.2.1 (by assumption); exact ⟨rfl, by rw [hInA.2.2.2.2.1 ha0]; rfl⟩

#assert_std3 brep_pbt_bi_add_sub_wp

/-! ## 5. `brep_pbt_bi_mul_wp` (`4`) -/

private theorem pbt_mul_finish_wp {Γ : Env} {Q : Cont [i64]}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : PbtArenaState} {a b : PbtNumModel} {R : Mem 64 → Prop} {mR mlI : Mem 64}
    {outL : List Nat} (hRm : R mR)
    (hARoR : PbtNumRoAt aPtr a mR) (hBRoR : PbtNumRoAt bPtr b mR)
    (hWf : st.Wf) (hInA : PbtNumInArena st a) (hInB : PbtNumInArena st b)
    (hFit : a.len + b.len ≤ st.cap - st.len)
    (hOLen : outL.length = st.cap)
    (hPrefI : ∀ p, p < st.len → outL.getD p 0 = st.limbs.getD p 0)
    (hBdI : ∀ t, t < a.len + b.len → outL.getD (st.len + t) 0 < pbtLimbBase)
    (hOutM : (array64 arenaPtr
        [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
       PbtU64ArrayAt limbsPtr outL ⋆ PbtNumSlot outPtr ⋆ Eq mR) mlI)
    (hQ : ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ res, PbtNumInArena st' res ∧
        pbtNumVal st'.limbs res = pbtNumVal st.limbs a * pbtNumVal st.limbs b ∧
        (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumAt outPtr res ⋆ R) m') →
      (rc = 5#64 → (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot outPtr ⋆ R) m') →
      Q (rc, ()) m')
    {outLen : Nat} (hOlPos : 0 < outLen) (hOlLe : outLen ≤ a.len + b.len)
    (hTopNz : 0 < outL.getD (st.len + outLen - 1) 0)
    (hValF : pbtLimbsVal ((outL.drop st.len).take outLen) =
      pbtLimbsVal (pbtNumSlice st.limbs a) * pbtLimbsVal (pbtNumSlice st.limbs b)) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (BitVec.ofNat 64 st.len), Arg.var (BitVec.ofNat 64 outLen),
                     ()) } fun nl =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var arenaPtr, Arg.imm 8#64, ()) } fun al =>
       Expr.store (t := i64) (Arg.var nl.1) (Arg.var al.1)
         (Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 st.len)) (Arg.var outPtr)
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 8#64, ()) } fun olp =>
            Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 outLen)) (Arg.var olp.1)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var aPtr, Arg.imm 16#64, ()) } fun anp =>
               Expr.load i64 (Arg.var anp.1) fun an =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var bPtr, Arg.imm 16#64, ()) } fun bnp =>
               Expr.load i64 (Arg.var bnp.1) fun bn =>
               Expr.let_ { sig := [i64, i64], code := OpCode.xor i64,
                           args := (Arg.var an, Arg.var bn, ()) } fun xn =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var outPtr, Arg.imm 16#64, ()) } fun onp =>
               Expr.store (t := i64) (Arg.var xn.1) (Arg.var onp.1)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var outPtr, Arg.imm 24#64, ()) } fun opp =>
                  Expr.store (t := i64) (Arg.imm 0#64) (Arg.var opp.1)
                    (Expr.ret (Arg.imm 1#64, ()))))))) mlI := by
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1; have hLimbsBd := hWf.2.2.2
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl
  have hStLen64 := bv64_ofNat_toNat_pbt (n := st.len) (by omega)
  let rneg : Nat := if a.neg = b.neg then 0 else 1
  have hNewLenBv : BitVec.ofNat 64 st.len + BitVec.ofNat 64 outLen =
      BitVec.ofNat 64 (st.len + outLen) := BitVec.eq_of_toNat_eq
    (by rw [BitVec.toNat_add, hStLen64, bv64_ofNat_toNat_pbt (by omega),
          Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat_pbt (by omega)])
  let st' : PbtArenaState := ⟨outL, st.len + outLen, st.cap⟩
  have hWf' : st'.Wf := by
    refine ⟨by dsimp [st']; omega, hCapLeMax, hOLen, fun idx hidx => ?_⟩
    dsimp only [st'] at hidx
    by_cases hlt : idx < st.len
    · rw [hPrefI idx hlt]; exact hLimbsBd idx hlt
    · have := hBdI (idx - st.len) (by omega)
      rwa [show st.len + (idx - st.len) = idx by omega] at this
  let resN : PbtNumModel := ⟨st.len, outLen, rneg, 0⟩
  have hXorEq : (BitVec.ofNat 64 a.neg ^^^ BitVec.ofNat 64 b.neg) = BitVec.ofNat 64 rneg :=
    BitVec.eq_of_toNat_eq (by
      rw [bv64_xor01_toNat hInA.2.2.2.1 hInB.2.2.2.1,
        bv64_ofNat_toNat_pbt (by dsimp [rneg]; split <;> omega)])
  obtain ⟨okLen, hmLen⟩ := pbtArenaLimbsAt_store_len
    (st := ⟨outL, st.len, st.cap⟩) (st.len + outLen) hWf' (by fperm hOutM)
  obtain ⟨ok0, ok1, ok2, ok3, hmOut⟩ := pbtNumSlot_store resN
    (by dsimp [resN]; omega) (by dsimp [resN]; omega)
    (by dsimp [resN, rneg]; split <;> omega) (by dsimp [resN]; omega)
    (fperm% hmLen : (PbtNumSlot outPtr ⋆ _) _)
  obtain ⟨_, hm2⟩ := pbt_numSlot_after_2stores
    (v0 := BitVec.ofNat 64 st.len) (v1 := BitVec.ofNat 64 outLen)
    (fperm% hmLen : (PbtNumSlot outPtr ⋆ _ ⋆ Eq mR) _)
  clear hOutM
  sym => fsteps_nogrp; ftactic =>
  rw [hNewLenBv]; apply wp_store64_pbt okLen; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_pbt ok0; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_pbt ok1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt (pbtNumRoAt_lift hm2 hARoR).2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt (pbtNumRoAt_lift hm2 hBRoR).2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  rw [hXorEq]; apply wp_store64_pbt ok2; sym => fsteps_nogrp; ftactic =>
  apply wp_store64_imm_pbt ok3; sym => fsteps_nogrp; ftactic =>
  apply hQ 1#64 st' _ (Or.inl rfl) hWf' ⟨rfl, by dsimp [st']; omega, hPrefI⟩
  · intro _
    refine ⟨resN, ⟨by dsimp [resN, st']; omega,
      ⟨by dsimp [resN, st']; omega, by dsimp [resN, st']; omega,
       by dsimp [resN, rneg]; split <;> omega, fun h0 => by dsimp [resN] at h0; omega,
       fun j hj => hBdI j (by dsimp [resN] at hj; omega), fun _ => hTopNz⟩⟩,
      ?_, fperm% (sep_eq_to_pred_pbt hRm (fperm% hmOut : (_ ⋆ Eq mR) _))⟩
    unfold pbtNumVal; dsimp only [resN, st']
    rw [show pbtNumSlice outL ⟨st.len, outLen, rneg, 0⟩ = (outL.drop st.len).take outLen from rfl,
      hValF]
    exact pbtNumVal_mul_sign hInA.2.2.2.1 hInB.2.2.2.1
  · intro h; exact absurd h (by decide)

public theorem brep_pbt_bi_mul_wp (Γ : Env) :
    ∀ xs m Q X, brepPbtBiMulSpec xs m Q X →
      Func.wp Γ brep_pbt_bi_mul.body xs m Q X := by
  dsimp [brep_pbt_bi_mul]
  rintro ⟨arenaPtr, aPtr, bPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm0, hRoR, hQ⟩
  obtain ⟨mR, hRm, hARoR, hBRoR, hARo, hBRo, hWf, hmEq0, hmAr0⟩ :=
    pbt_arena_ro2_open hm0 hRoR
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1
  have hLimbsLen := hWf.2.2.1; have hLimbsBd := hWf.2.2.2
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl; have hBaseV : pbtLimbBase = 0x100000000 := rfl
  have hStLen64 := bv64_ofNat_toNat_pbt (n := st.len) (by omega)
  have hStCap64 := bv64_ofNat_toNat_pbt (n := st.cap) (by omega)
  have hAO64 := bv64_ofNat_toNat_pbt hARo.1; have hAL64 := bv64_ofNat_toNat_pbt hARo.2.1
  have hBO64 := bv64_ofNat_toNat_pbt hBRo.1; have hBL64 := bv64_ofNat_toNat_pbt hBRo.2.1
  have hRet5 : Q (5#64, ()) m := hQ 5#64 st m (Or.inr rfl) hWf (pbtArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  unfold Func.wp brep_pbt_bi_mul_body
  apply wp_load64_pbt hARo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hARo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hBRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hBRo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := []) (P := fun () ml => ml = m ∧ (a.len = 0 ∨ b.len = 0))
  · rintro _Jz ⟨⟩ ml ⟨hEqM, hZero⟩; subst ml
    have hP0 : pbtNumVal st.limbs a * pbtNumVal st.limbs b = 0 := by
      rcases hZero with ha0 | hb0
      · rw [(pbtNumVal_eq_zero_iff hInA.2).mpr ha0, Int.zero_mul]
      · rw [(pbtNumVal_eq_zero_iff hInB.2).mpr hb0, Int.mul_zero]
    sym => fsteps_nogrp; ftactic => exact pbt_store_zero_wp hWf hRm hP0 hmEq0 hQ
  · intro Jz hJz; sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, Or.inl (bv64_eq0_nat hARo.2.1 (by assumption))⟩
      · ftactic => exact ⟨rfl, Or.inr (bv64_eq0_nat hBRo.2.1 (by assumption))⟩
      · ftactic => exact hRet5
      · ftactic => exact hRet5
      · ftactic => exact hRet5
      ftactic =>
      have haPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 a.len ≠ 0#64)
      have hbPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.len ≠ 0#64)
      have hALeSt := hInA.1; have hBLeSt := hInB.1
      have hPLNat : (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len).toNat = a.len + b.len := by
        rw [BitVec.toNat_add, hAL64, hBL64, Nat.mod_eq_of_lt (by omega)]
      have hFit : a.len + b.len ≤ st.cap - st.len := by omega
      clear hRet5 hARo hBRo
      floop_inv
        (inv := fun (z, ()) mlZ =>
          z.toNat ≤ a.len + b.len ∧
          ∃ curL : List Nat, curL.length = st.cap ∧
            (∀ p, p < st.len → curL.getD p 0 = st.limbs.getD p 0) ∧
            (∀ t, t < z.toNat → curL.getD (st.len + t) 0 = 0) ∧
            (array64 arenaPtr
              [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
             PbtU64ArrayAt limbsPtr curL ⋆ PbtNumSlot outPtr ⋆ Eq mR) mlZ)
        (μ := fun (z, ()) => a.len + b.len - z.toNat)
      · fjump
        exact ⟨Nat.zero_le _, st.limbs, hLimbsLen, fun _ _ => rfl,
          fun _ ht => by simp at ht, by fperm hmAr0⟩
      · rename_i mlZ ihZ hzLe curL hCLen hPrefZ hZeroZ hCurZM
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hzLt : z.toNat < a.len + b.len := by omega
            have hz1Nat := bv64_add1_toNat_pbt (x := z) (by omega)
            have hDstIdx : st.len + z.toNat < curL.length := by omega
            obtain ⟨okSt, hmSt⟩ := pbt_limb_store_at 0 hStLen64 (by decide) hDstIdx (by omega)
              (fperm% hCurZM : (PbtU64ArrayAt limbsPtr curL ⋆ _) mlZ)
            apply wp_store64_imm_pbt okSt; sym =>
              fsteps_nogrp
              · ftactic => have : (z + 1).toNat = z.toNat + 1 := hz1Nat; omega
              · ftactic =>
                have hz1' : (z + 1).toNat = z.toNat + 1 := hz1Nat; rw [hz1']
                refine ⟨by omega, curL.set (st.len + z.toNat) 0, by simp [hCLen],
                  pbt_set_pref_preserve (by omega) (by omega) hDstIdx hPrefZ, ?_, by fperm hmSt⟩
                intro t ht; by_cases htz : t = z.toNat
                · subst htz; rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by simp [hCLen]; omega),
                    Option.getD_some, List.getElem_set_self]
                · rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by simp [hCLen]; omega),
                    Option.getD_some, List.getElem_set_ne (by omega)]
                  have := hZeroZ t (by omega)
                  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some] at this
          · ftactic =>
            have hzEq : z.toNat = a.len + b.len := by omega
            rw [hzEq] at hZeroZ
            floop_inv
              (inv := fun (i, ()) mlI =>
                i.toNat ≤ a.len ∧
                ∃ outL : List Nat, outL.length = st.cap ∧
                  (∀ p, p < st.len → outL.getD p 0 = st.limbs.getD p 0) ∧
                  (∀ t, t < i.toNat + b.len → outL.getD (st.len + t) 0 < pbtLimbBase) ∧
                  (∀ t, i.toNat + b.len ≤ t → t < a.len + b.len →
                    outL.getD (st.len + t) 0 = 0) ∧
                  pbtLimbsVal ((outL.drop st.len).take (i.toNat + b.len)) =
                    pbtLimbsVal ((pbtNumSlice st.limbs a).take i.toNat) *
                    pbtLimbsVal (pbtNumSlice st.limbs b) ∧
                  (array64 arenaPtr
                    [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
                   PbtU64ArrayAt limbsPtr outL ⋆ PbtNumSlot outPtr ⋆ Eq mR) mlI)
              (μ := fun (i, ()) => a.len - i.toNat)
            · fjump
              have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
              refine ⟨Nat.zero_le _, curL, hCLen, hPrefZ,
                fun t ht => by rw [hZeroZ t (by omega)]; unfold pbtLimbBase; omega,
                fun t _ ht => hZeroZ t ht, ?_, hCurZM⟩
              change pbtLimbsVal ((curL.drop st.len).take (0 + b.len)) = _
              rw [Nat.zero_add, pbtLimbsVal_zeros (by omega) (fun t ht => hZeroZ t (by omega))]
              simp [pbtLimbsVal]
            · rename_i mlI ihI hiLe outL hOLen hPrefI hBdI hZeroI hValI hOutM
              clear hCurZM ihZ hzLe hzEq hZeroZ hPrefZ hCLen hmAr0 hmEq0 hm0
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hiLt : i.toNat < a.len := by omega
                  have hi1Nat := bv64_add1_toNat_pbt (x := i) (by omega)
                  have hAIdx : a.off + i.toNat < outL.length := by omega
                  have hLdA := pbt_limb_load_at hAO64 hAIdx (by omega)
                    (fperm% hOutM : (PbtU64ArrayAt limbsPtr outL ⋆ _) mlI)
                  have hAGet : outL[a.off + i.toNat]'hAIdx = st.limbs.getD (a.off + i.toNat) 0 := by
                    have h1 := hPrefI (a.off + i.toNat) (by omega)
                    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hAIdx,
                      Option.getD_some] at h1
                  let aiN := outL[a.off + i.toNat]'hAIdx
                  have hAiLtB : aiN < pbtLimbBase := by
                    dsimp [aiN]; rw [hAGet]; exact hInA.2.2.2.2.2.1 i.toNat hiLt
                  apply wp_load64_pbt hLdA; sym => fsteps_nogrp; ftactic =>
                  floop_inv
                    (inv := fun (carry, j, ()) mlJ =>
                      j.toNat ≤ b.len ∧ carry.toNat < pbtLimbBase ∧
                      ∃ innL : List Nat, innL.length = st.cap ∧
                        (∀ p, p < st.len → innL.getD p 0 = st.limbs.getD p 0) ∧
                        (∀ t, t < i.toNat + b.len → innL.getD (st.len + t) 0 < pbtLimbBase) ∧
                        (∀ t, i.toNat + b.len ≤ t → t < a.len + b.len →
                          innL.getD (st.len + t) 0 = 0) ∧
                        pbtLimbsVal ((innL.drop st.len).take (i.toNat + b.len)) +
                          pbtLimbBase ^ (i.toNat + j.toNat) * carry.toNat =
                          pbtLimbsVal ((outL.drop st.len).take (i.toNat + b.len)) +
                          pbtLimbBase ^ i.toNat *
                            (aiN * pbtLimbsVal ((pbtNumSlice st.limbs b).take j.toNat)) ∧
                        (array64 arenaPtr
                          [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
                         PbtU64ArrayAt limbsPtr innL ⋆ PbtNumSlot outPtr ⋆ Eq mR) mlJ)
                    (μ := fun (_, j, ()) => b.len - j.toNat)
                  · fjump
                    exact ⟨Nat.zero_le _, by unfold pbtLimbBase; decide, outL, hOLen, hPrefI,
                      hBdI, hZeroI, by simp [pbtLimbsVal], hOutM⟩
                  · rename_i mlJ ihJ hjLe hCrLtB innL hILen hPrefJ hBdJ hZeroJ hValJ hInnM
                    clear hOutM hLdA
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hjLt : j.toNat < b.len := by omega
                        have hj1Nat := bv64_add1_toNat_pbt (x := j) (by omega)
                        have hBIdx : b.off + j.toNat < innL.length := by omega
                        have hLdB := pbt_limb_load_at hBO64 hBIdx (by omega)
                          (fperm% hInnM : (PbtU64ArrayAt limbsPtr innL ⋆ _) mlJ)
                        have hBGet : innL[b.off + j.toNat]'hBIdx =
                            st.limbs.getD (b.off + j.toNat) 0 := by
                          have h1 := hPrefJ (b.off + j.toNat) (by omega)
                          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hBIdx,
                            Option.getD_some] at h1
                        let bjN := innL[b.off + j.toNat]'hBIdx
                        have hBjLtB : bjN < pbtLimbBase := by
                          dsimp [bjN]; rw [hBGet]; exact hInB.2.2.2.2.2.1 j.toNat hjLt
                        have hDIdx : st.len + (i.toNat + j.toNat) < innL.length := by omega
                        have hDAdd : (BitVec.ofNat 64 st.len + i + j).toNat =
                            st.len + (i.toNat + j.toNat) := by
                          have h1 : (BitVec.ofNat 64 st.len + i).toNat = st.len + i.toNat := by
                            rw [BitVec.toNat_add, hStLen64, Nat.mod_eq_of_lt (by omega)]
                          rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]; omega
                        have hLdD : loadVal mlJ i64
                            (limbsPtr + (BitVec.ofNat 64 st.len + i + j) * (8 : BitVec 64)) =
                            some (BitVec.ofNat 64 (innL[st.len + (i.toNat + j.toNat)]'hDIdx)) := by
                          rw [bv64_mul8_pbt, hDAdd]
                          exact pbtU64ArrayAt_load hDIdx
                            (fperm% hInnM : (PbtU64ArrayAt limbsPtr innL ⋆ _) mlJ)
                        let oldW := innL[st.len + (i.toNat + j.toNat)]'hDIdx
                        have hOldLtB : oldW < pbtLimbBase := by
                          have h1 := hBdJ (i.toNat + j.toNat) (by omega)
                          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hDIdx,
                            Option.getD_some] at h1
                        let prodN := aiN * bjN + oldW + carry.toNat
                        let loW := prodN % pbtLimbBase; let crN := prodN / pbtLimbBase
                        have hLoLtB : loW < pbtLimbBase := Nat.mod_lt _ (by omega)
                        obtain ⟨hCrLtB', hLoBv, hCrBv⟩ :=
                          pbt_mul_prod_bv hAiLtB hBjLtB hOldLtB hCrLtB
                        obtain ⟨okSt, hmSt⟩ := pbtU64ArrayAt_store loW (by omega) hDIdx
                          (fperm% hInnM : (PbtU64ArrayAt limbsPtr innL ⋆ _) mlJ)
                        have hAddrSt : limbsPtr +
                            BitVec.ofNat 64 (8 * (st.len + (i.toNat + j.toNat))) =
                            limbsPtr + (BitVec.ofNat 64 st.len + i + j) * (8 : BitVec 64) := by
                          rw [bv64_mul8_pbt, hDAdd]
                        rw [hAddrSt] at okSt hmSt
                        clear hInnM
                        apply wp_load64_pbt hLdB; sym => fsteps_nogrp; ftactic =>
                        apply wp_load64_pbt hLdD; sym => fsteps_nogrp; ftactic =>
                        change wp _ _ _ (Expr.store (t := i64)
                          (Arg.var ((BitVec.ofNat 64 aiN * BitVec.ofNat 64 bjN +
                            BitVec.ofNat 64 oldW + carry) &&& 0xFFFFFFFF#64)) _ _) mlJ
                        rw [hLoBv]; apply wp_store64_pbt okSt; sym =>
                          fsteps_nogrp
                          · ftactic => have : (j + 1).toNat = j.toNat + 1 := hj1Nat; omega
                          · ftactic =>
                            have hj1' : (j + 1).toNat = j.toNat + 1 := hj1Nat; rw [hj1']
                            have hCrBv' : ((BitVec.ofNat 64 aiN * BitVec.ofNat 64 bjN +
                                BitVec.ofNat 64 oldW + carry) >>> 32).toNat = crN := hCrBv
                            rw [hCrBv']
                            refine ⟨by omega, hCrLtB',
                              innL.set (st.len + (i.toNat + j.toNat)) loW, by simp [hILen],
                              pbt_set_pref_preserve (by omega) (by omega) hDIdx hPrefJ,
                              ?_, ?_, pbt_mul_inner_alg hILen (by omega) hjLt hInB.2 hBGet rfl rfl
                                rfl rfl hValJ, by fperm hmSt⟩
                            · intro t ht; by_cases hteq : t = i.toNat + j.toNat
                              · subst hteq; rw [List.getD_eq_getElem?_getD,
                                  List.getElem?_eq_getElem (by simp [hILen]; omega),
                                  Option.getD_some, List.getElem_set_self]; exact hLoLtB
                              · rw [List.getD_eq_getElem?_getD,
                                  List.getElem?_eq_getElem (by simp [hILen]; omega),
                                  Option.getD_some, List.getElem_set_ne (by omega)]
                                have := hBdJ t ht
                                rwa [List.getD_eq_getElem?_getD,
                                  List.getElem?_eq_getElem (by omega), Option.getD_some] at this
                            · intro t ht1 ht2
                              rw [List.getD_eq_getElem?_getD,
                                List.getElem?_eq_getElem (by simp [hILen]; omega),
                                Option.getD_some, List.getElem_set_ne (by omega)]
                              have := hZeroJ t ht1 ht2
                              rwa [List.getD_eq_getElem?_getD,
                                List.getElem?_eq_getElem (by omega), Option.getD_some] at this
                      · ftactic =>
                        have hjEq : j.toNat = b.len := by omega
                        rw [hjEq, pbtLimbsVal_take_ge (xs := pbtNumSlice st.limbs b)
                          (by rw [pbtNumSlice_length hInB.2.1 hInB.2.2.1]; exact Nat.le_refl _)]
                          at hValJ
                        have hCIdx : st.len + (i.toNat + b.len) < innL.length := by omega
                        have hCAdd : (BitVec.ofNat 64 st.len + i +
                            BitVec.ofNat 64 b.len).toNat = st.len + (i.toNat + b.len) := by
                          have h1 : (BitVec.ofNat 64 st.len + i).toNat = st.len + i.toNat := by
                            rw [BitVec.toNat_add, hStLen64, Nat.mod_eq_of_lt (by omega)]
                          rw [BitVec.toNat_add, h1, hBL64, Nat.mod_eq_of_lt (by omega)]; omega
                        have hCrEq : carry = BitVec.ofNat 64 carry.toNat :=
                          BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat_pbt (by omega)])
                        obtain ⟨okSt, hmSt⟩ := pbtU64ArrayAt_store carry.toNat (by omega) hCIdx
                          (fperm% hInnM : (PbtU64ArrayAt limbsPtr innL ⋆ _) mlJ)
                        have hAddrSt : limbsPtr +
                            BitVec.ofNat 64 (8 * (st.len + (i.toNat + b.len))) =
                            limbsPtr + (BitVec.ofNat 64 st.len + i +
                              BitVec.ofNat 64 b.len) * (8 : BitVec 64) := by
                          rw [bv64_mul8_pbt, hCAdd]
                        rw [hAddrSt] at okSt hmSt
                        clear hInnM
                        change wp _ _ _ (Expr.store (t := i64) (Arg.var carry) _ _) mlJ
                        rw [hCrEq]; apply wp_store64_pbt okSt; sym =>
                          fsteps_nogrp
                          · ftactic => have : (i + 1).toNat = i.toNat + 1 := hi1Nat; omega
                          · ftactic =>
                            have hi1' : (i + 1).toNat = i.toNat + 1 := hi1Nat; rw [hi1']
                            refine ⟨by omega, innL.set (st.len + (i.toNat + b.len)) carry.toNat,
                              by simp [hILen],
                              pbt_set_pref_preserve (by omega) (by omega) hCIdx hPrefJ,
                              fun t ht => pbt_set_out_bd (k := i.toNat + b.len) hCIdx hCrLtB hBdJ t
                                (by omega),
                              ?_, ?_, by fperm hmSt⟩
                            · intro t ht1 ht2
                              rw [List.getD_eq_getElem?_getD,
                                List.getElem?_eq_getElem (by simp [hILen]; omega),
                                Option.getD_some, List.getElem_set_ne (by omega)]
                              have := hZeroJ t (by omega) ht2
                              rwa [List.getD_eq_getElem?_getD,
                                List.getElem?_eq_getElem (by omega), Option.getD_some] at this
                            · rw [show i.toNat + 1 + b.len = i.toNat + b.len + 1 by omega,
                                pbtLimbsVal_drop_take_set_hi (k := i.toNat + b.len) hCIdx,
                                hValJ, hValI]
                              have hAStep := pbt_slice_take_step (k := i.toNat) hInA.2
                              simp only [hiLt, ↓reduceIte, ← hAGet] at hAStep
                              rw [hAStep, Nat.add_mul, Nat.mul_assoc]
                · ftactic =>
                  have hiEq : i.toNat = a.len := by omega
                  rw [hiEq] at hBdI hValI
                  rw [pbtLimbsVal_take_ge (xs := pbtNumSlice st.limbs a)
                    (by rw [pbtNumSlice_length hInA.2.1 hInA.2.2.1]; exact Nat.le_refl _)] at hValI
                  have hTopIdx : st.len + (a.len + b.len - 1) < outL.length := by omega
                  have hTopAdd : (BitVec.ofNat 64 st.len +
                      (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len) - 1#64).toNat =
                      st.len + (a.len + b.len - 1) := by
                    have h1 : (BitVec.ofNat 64 st.len +
                        (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len)).toNat =
                        st.len + (a.len + b.len) := by
                      rw [BitVec.toNat_add, hStLen64, hPLNat, Nat.mod_eq_of_lt (by omega)]
                    have h1Bv : (1#64 : BitVec 64).toNat = 1 := rfl
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1, h1Bv]; omega),
                      h1, h1Bv]; omega
                  have hLdTop : loadVal mlI i64 (limbsPtr + (BitVec.ofNat 64 st.len +
                      (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len) - 1#64) * (8 : BitVec 64)) =
                      some (BitVec.ofNat 64 (outL[st.len + (a.len + b.len - 1)]'hTopIdx)) := by
                    rw [bv64_mul8_pbt, hTopAdd]
                    exact pbtU64ArrayAt_load hTopIdx
                      (fperm% hOutM : (PbtU64ArrayAt limbsPtr outL ⋆ _) mlI)
                  have hTopLt64 : outL[st.len + (a.len + b.len - 1)]'hTopIdx < 2 ^ 64 := by
                    have := hBdI (a.len + b.len - 1) (by omega)
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopIdx,
                      Option.getD_some] at this; omega
                  apply wp_join_group (ts := [i64])
                    (P := fun (olBv, ()) mlF =>
                      ∃ outLen : Nat, olBv = BitVec.ofNat 64 outLen ∧
                        0 < outLen ∧ outLen ≤ a.len + b.len ∧
                        0 < outL.getD (st.len + outLen - 1) 0 ∧
                        pbtLimbsVal ((outL.drop st.len).take outLen) =
                          pbtLimbsVal (pbtNumSlice st.limbs a) *
                          pbtLimbsVal (pbtNumSlice st.limbs b) ∧ mlF = mlI)
                  · rintro _Jtr ⟨olBv, ⟨⟩⟩ mlF ⟨outLen, rfl, hOlPos, hOlLe, hTopNz, hValF, rfl⟩
                    exact pbt_mul_finish_wp hRm hARoR hBRoR hWf hInA hInB hFit hOLen
                      hPrefI hBdI hOutM hQ hOlPos hOlLe hTopNz hValF
                  · intro Jtr hJtr
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_pbt hLdTop; sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hTop0 := bv64_eq0_nat hTopLt64 (by assumption)
                        obtain ⟨hTopNz, hTrVal⟩ :=
                          pbt_mul_trim_top hOLen hFit hInA.2 hInB.2 haPos hbPos hBdI hValI hTop0
                        refine ⟨a.len + b.len - 1, ?_, by omega, by omega, hTopNz, hTrVal, rfl⟩
                        apply BitVec.eq_of_toNat_eq
                        have h1Bv : (1 : BitVec 64).toNat = 1 := rfl
                        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPLNat, h1Bv]; omega),
                          hPLNat, h1Bv, bv64_ofNat_toNat_pbt (by omega)]
                      · ftactic =>
                        have hTopNz := bv64_ne0_pos (by assumption : BitVec.ofNat 64 _ ≠ 0#64)
                        refine ⟨a.len + b.len, BitVec.eq_of_toNat_eq
                          (by rw [hPLNat, bv64_ofNat_toNat_pbt (by omega)]),
                          by omega, Nat.le_refl _, ?_, hValI, rfl⟩
                        rw [show st.len + (a.len + b.len) - 1 = st.len + (a.len + b.len - 1)
                          by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopIdx]
                        exact hTopNz

#assert_std3 brep_pbt_bi_mul_wp

/-! ## 6. Shared Arena-8 & CPS Call Helpers (Reused by `PolyBoolTotalWp`) -/

private theorem pbtNumSlots8_eq (tmpPtr : BitVec 64) :
    PbtNumSlots tmpPtr 8 =
      (PbtNumSlot tmpPtr ⋆ PbtNumSlot (tmpPtr + 32#64) ⋆
       PbtNumSlot (tmpPtr + 64#64) ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆
       PbtNumSlot (tmpPtr + 128#64) ⋆ PbtNumSlot (tmpPtr + 160#64) ⋆
       PbtNumSlot (tmpPtr + 192#64) ⋆ PbtNumSlot (tmpPtr + 224#64)) := by
  simp only [PbtNumSlots, sep_emp, BitVec.add_assoc]
  have h64 : (32#64 : BitVec 64) + 32#64 = 64#64 := by decide
  have h96 : (32#64 : BitVec 64) + 64#64 = 96#64 := by decide
  have h128 : (32#64 : BitVec 64) + 96#64 = 128#64 := by decide
  have h160 : (32#64 : BitVec 64) + 128#64 = 160#64 := by decide
  have h192 : (32#64 : BitVec 64) + 160#64 = 192#64 := by decide
  have h224 : (32#64 : BitVec 64) + 192#64 = 224#64 := by decide
  rw [h64, h96, h128, h160, h192, h224]; sep_perm!

public theorem pbtArenaAt_open8 {arenaPtr : BitVec 64} {st : PbtArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtArenaAt arenaPtr st ⋆ R) m) :
    ∃ limbsPtr tmpPtr : BitVec 64,
      st.Wf ∧ loadVal m i64 arenaPtr = some limbsPtr ∧
      loadVal m i64 (arenaPtr + 24#64) = some tmpPtr ∧
      (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
       PbtNumSlot tmpPtr ⋆ PbtNumSlot (tmpPtr + 32#64) ⋆
       PbtNumSlot (tmpPtr + 64#64) ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆
       PbtNumSlot (tmpPtr + 128#64) ⋆ PbtNumSlot (tmpPtr + 160#64) ⋆
       PbtNumSlot (tmpPtr + 192#64) ⋆ PbtNumSlot (tmpPtr + 224#64) ⋆ R) m := by
  obtain ⟨ma, mb, hu, hdj, ⟨limbsPtr, tmpPtr, hInner⟩, hmb⟩ := sep_iff.mp hm
  have hm1 : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ (PbtNumSlots tmpPtr 8 ⋆ R)) m :=
    fperm% (sep_iff.mpr ⟨ma, mb, hu, hdj, hInner, hmb⟩)
  obtain ⟨hwf, hmOpen⟩ := pbtArenaLimbsAt_open hm1
  have lL : loadVal m i64 arenaPtr = some limbsPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmOpen : (array64 arenaPtr _ ⋆ _) m)
  have lT : loadVal m i64 (arenaPtr + 24#64) = some tmpPtr := by
    simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmOpen : (array64 arenaPtr _ ⋆ _) m)
  rw [pbtNumSlots8_eq] at hm1; exact ⟨limbsPtr, tmpPtr, hwf, lL, lT, by fperm hm1⟩

public theorem pbtArenaAt_close8 {arenaPtr limbsPtr tmpPtr : BitVec 64} {st : PbtArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
           PbtNumSlot tmpPtr ⋆ PbtNumSlot (tmpPtr + 32#64) ⋆
           PbtNumSlot (tmpPtr + 64#64) ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆
           PbtNumSlot (tmpPtr + 128#64) ⋆ PbtNumSlot (tmpPtr + 160#64) ⋆
           PbtNumSlot (tmpPtr + 192#64) ⋆ PbtNumSlot (tmpPtr + 224#64) ⋆ R) m) :
    (PbtArenaAt arenaPtr st ⋆ R) m := by
  have hS : ((PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumSlots tmpPtr 8) ⋆ R) m := by
    rw [pbtNumSlots8_eq]; fperm hm
  obtain ⟨ma, mb, hu, hdj, hA, hB⟩ := sep_iff.mp hS
  exact sep_iff.mpr ⟨ma, mb, hu, hdj, ⟨limbsPtr, tmpPtr, hA⟩, hB⟩

public theorem pbt_drop2 {p0 p1 : BitVec 64} {n0 n1 : PbtNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtNumAt p0 n0 ⋆ PbtNumAt p1 n1 ⋆ R) m) : (PbtNumSlot p0 ⋆ PbtNumSlot p1 ⋆ R) m :=
  fperm% (pbtNumAt_to_slot_sep (fperm% (pbtNumAt_to_slot_sep (fperm% hm : (PbtNumAt p0 n0 ⋆ _) m)) :
    (PbtNumAt p1 n1 ⋆ _) m))

public theorem pbt_drop3 {p0 p1 p2 : BitVec 64} {n0 n1 n2 : PbtNumModel} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (PbtNumAt p0 n0 ⋆ PbtNumAt p1 n1 ⋆ PbtNumAt p2 n2 ⋆ R) m) :
    (PbtNumSlot p0 ⋆ PbtNumSlot p1 ⋆ PbtNumSlot p2 ⋆ R) m :=
  fperm% (pbtNumAt_to_slot_sep (fperm% (pbt_drop2 (fperm% hm :
    (PbtNumAt p0 n0 ⋆ PbtNumAt p1 n1 ⋆ _) m)) : (PbtNumAt p2 n2 ⋆ _) m))

public theorem pbt_drop4 {p0 p1 p2 p3 : BitVec 64} {n0 n1 n2 n3 : PbtNumModel} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (PbtNumAt p0 n0 ⋆ PbtNumAt p1 n1 ⋆ PbtNumAt p2 n2 ⋆ PbtNumAt p3 n3 ⋆ R) m) :
    (PbtNumSlot p0 ⋆ PbtNumSlot p1 ⋆ PbtNumSlot p2 ⋆ PbtNumSlot p3 ⋆ R) m :=
  fperm% (pbt_drop2 (fperm% (pbt_drop2 (fperm% hm : (PbtNumAt p0 n0 ⋆ PbtNumAt p1 n1 ⋆ _) m)) :
    (PbtNumAt p2 n2 ⋆ PbtNumAt p3 n3 ⋆ _) m))

public theorem pbtArenaLimbsAt_load_limbs {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : PbtArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ R) m) :
    loadVal m i64 arenaPtr = some limbsPtr ∧ PbtU64RoArrayAt limbsPtr st.limbs m := by
  obtain ⟨hwf, hmOpen⟩ := pbtArenaLimbsAt_open hm
  have lL : loadVal m i64 arenaPtr = some limbsPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmOpen : (array64 arenaPtr _ ⋆ _) m)
  have hCap := hwf.2.1; have hLen := hwf.2.2.1; have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl
  exact ⟨lL, pbtU64ArrayAt_to_ro (by omega)
    (fperm% hmOpen : (PbtU64ArrayAt limbsPtr st.limbs ⋆ _) m)⟩

private theorem pbt_call_bi_mul {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr limbsPtr tmpPtr aPtr bPtr outPtr : BitVec 64}
    {st : PbtArenaState} {a b : PbtNumModel} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (hMul : Γ.Has "brep_pbt_bi_mul" brepPbtBiMulSpec)
    (hInA : PbtNumInArena st a) (hInB : PbtNumInArena st b)
    (hm : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → PbtNumRoAt aPtr a mR ∧ PbtNumRoAt bPtr b mR)
    (hCont : ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ res, PbtNumInArena st' res ∧
        pbtNumVal st'.limbs res = pbtNumVal st.limbs a * pbtNumVal st.limbs b ∧
        (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumAt outPtr res ⋆ R) m') →
      (rc = 5#64 → (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot outPtr ⋆ R) m') →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_pbt_bi_mul"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) k) m := by
  apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepPbtBiMulSpec]
  exact ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, hCont⟩

private theorem pbt_call_bi_add {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr limbsPtr tmpPtr aPtr bPtr outPtr : BitVec 64}
    {st : PbtArenaState} {a b : PbtNumModel} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (hAdd : Γ.Has "brep_pbt_bi_add_sub" brepPbtBiAddSubSpec)
    (hInA : PbtNumInArena st a) (hInB : PbtNumInArena st b)
    (hm : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → PbtNumRoAt aPtr a mR ∧ PbtNumRoAt bPtr b mR)
    (hCont : ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ res, PbtNumInArena st' res ∧
        pbtNumVal st'.limbs res = pbtNumVal st.limbs a + pbtNumVal st.limbs b ∧
        (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumAt outPtr res ⋆ R) m') →
      (rc = 5#64 → (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot outPtr ⋆ R) m') →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_pbt_bi_add_sub"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.imm 0#64, Arg.var outPtr, ()) k) m := by
  apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepPbtBiAddSubSpec]
  exact ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, by simpa using hCont⟩

public theorem pbt_call_bi_cmp {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {limbsPtr aPtr bPtr : BitVec 64} {limbs : List Nat} {a b : PbtNumModel}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (hCmp : Γ.Has "brep_pbt_bi_cmp" brepPbtBiCmpSpec)
    (hArr : PbtU64RoArrayAt limbsPtr limbs m)
    (hARo : PbtNumRoAt aPtr a m) (hBRo : PbtNumRoAt bPtr b m)
    (hWfA : PbtNumWf limbs a) (hWfB : PbtNumWf limbs b)
    (hCont : wp Γ Q X
      (k (BitVec.ofInt 64 (pbtIntSign (pbtNumVal limbs a - pbtNumVal limbs b)), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_pbt_bi_cmp"
      (Arg.var limbsPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val, brepPbtBiCmpSpec]
  exact ⟨limbs, a, b, hArr, hARo, hBRo, hWfA, hWfB, hCont⟩

public theorem wp_pbt_mul_ret {Γ : Env} {Q : Cont [i64]}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr limbsPtr tmpPtr aPtr bPtr outPtr failRc : BitVec 64}
    {st0 st : PbtArenaState} {a b : PbtNumModel} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]} {m : Mem 64}
    (hMul : Γ.Has "brep_pbt_bi_mul" brepPbtBiMulSpec)
    (hExt0 : st0.Extends st) (hInA : PbtNumInArena st a) (hInB : PbtNumInArena st b)
    (hm : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → PbtNumRoAt aPtr a mR ∧ PbtNumRoAt bPtr b mR)
    (hCap : ∀ st' m', st'.Wf → st0.Extends st' →
      (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot outPtr ⋆ R) m' →
      Q (failRc, ()) m')
    (hOk : ∀ st' res m', st'.Wf → st0.Extends st' → st.Extends st' →
      PbtNumInArena st' res →
      pbtNumVal st'.limbs res = pbtNumVal st.limbs a * pbtNumVal st.limbs b →
      (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumAt outPtr res ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_pbt_bi_mul"
        (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) fun r =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                   args := (Arg.var r.1, Arg.imm 1#64, ()) } fun c =>
       Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm failRc, ())) k) m := by
  refine pbt_call_bi_mul hMul hInA hInB hm hRo fun rc st' m' hrc hWf' hExt' h1 h5 => ?_
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hrc5 : rc = 5#64 := by
        rcases hrc with rfl | rfl
        · exact absurd rfl (by assumption)
        · rfl
      exact hCap st' m' hWf' (pbtArenaExtends_trans hExt0 hExt') (h5 hrc5)
    · ftactic =>
      have hrc1 : rc = 1#64 := by assumption
      obtain ⟨res, hResIn, hResV, hm'⟩ := h1 hrc1
      exact hOk st' res m' hWf' (pbtArenaExtends_trans hExt0 hExt') hExt' hResIn hResV hm'

public theorem wp_pbt_add_ret {Γ : Env} {Q : Cont [i64]}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr limbsPtr tmpPtr aPtr bPtr outPtr failRc : BitVec 64}
    {st0 st : PbtArenaState} {a b : PbtNumModel} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]} {m : Mem 64}
    (hAdd : Γ.Has "brep_pbt_bi_add_sub" brepPbtBiAddSubSpec)
    (hExt0 : st0.Extends st) (hInA : PbtNumInArena st a) (hInB : PbtNumInArena st b)
    (hm : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → PbtNumRoAt aPtr a mR ∧ PbtNumRoAt bPtr b mR)
    (hCap : ∀ st' m', st'.Wf → st0.Extends st' →
      (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot outPtr ⋆ R) m' →
      Q (failRc, ()) m')
    (hOk : ∀ st' res m', st'.Wf → st0.Extends st' → st.Extends st' →
      PbtNumInArena st' res →
      pbtNumVal st'.limbs res = pbtNumVal st.limbs a + pbtNumVal st.limbs b →
      (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumAt outPtr res ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_pbt_bi_add_sub"
        (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.imm 0#64, Arg.var outPtr, ()) fun r =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                   args := (Arg.var r.1, Arg.imm 1#64, ()) } fun c =>
       Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm failRc, ())) k) m := by
  refine pbt_call_bi_add hAdd hInA hInB hm hRo fun rc st' m' hrc hWf' hExt' h1 h5 => ?_
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hrc5 : rc = 5#64 := by
        rcases hrc with rfl | rfl
        · exact absurd rfl (by assumption)
        · rfl
      exact hCap st' m' hWf' (pbtArenaExtends_trans hExt0 hExt') (h5 hrc5)
    · ftactic =>
      have hrc1 : rc = 1#64 := by assumption
      obtain ⟨res, hResIn, hResV, hm'⟩ := h1 hrc1
      exact hOk st' res m' hWf' (pbtArenaExtends_trans hExt0 hExt') hExt' hResIn hResV hm'

public theorem pbt_wp_sign_after_load {Γ : Env} {Q : Cont [i64]}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {p : BitVec 64} {limbs : List Nat} {n : PbtNumModel} {m : Mem 64}
    (hRo : PbtNumRoAt p n m) (hWf : PbtNumWf limbs n)
    (hQ : Q (BitVec.ofInt 64 (pbtIntSign (pbtNumVal limbs n)), ()) m)
    {kNeg : Expr Val Cont [i64]}
    (hkNeg : 0 < n.len → wp Γ Q X kNeg m) :
    wp Γ Q X
      (Expr.load i64 (Arg.var (p + 8#64)) fun lenV =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var lenV, Arg.imm 0#64, ()) } fun c0 =>
       Expr.jnz (Arg.var c0.1) (Expr.ret (Arg.imm 0#64, ())) kNeg) m := by
  apply wp_load64_pbt hRo.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic =>
      have hz := (pbtNumVal_eq_zero_iff hWf).mpr (bv64_eq0_nat hRo.2.1 (by assumption))
      rw [hz, show pbtIntSign 0 = 0 by decide] at hQ; exact hQ
    ftactic => exact hkNeg (bv64_ne0_pos (by assumption : BitVec.ofNat 64 n.len ≠ 0#64))

public theorem pbt_wp_sign_neg_load {Γ : Env} {Q : Cont [i64]}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {p : BitVec 64} {limbs : List Nat} {n : PbtNumModel} {m : Mem 64}
    (hRo : PbtNumRoAt p n m) (hWf : PbtNumWf limbs n) (hpos : 0 < n.len)
    (hQ : Q (BitVec.ofInt 64 (pbtIntSign (pbtNumVal limbs n)), ()) m) :
    wp Γ Q X
      (Expr.load i64 (Arg.var (p + 16#64)) fun negV =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var negV, Arg.imm 1#64, ()) } fun c1 =>
       Expr.jnz (Arg.var c1.1)
         (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                      args := (Arg.imm 0#64, Arg.imm 1#64, ()) } fun neg1 =>
          Expr.ret (Arg.var neg1.1, ()))
         (Expr.ret (Arg.imm 1#64, ()))) m := by
  apply wp_load64_pbt hRo.2.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic =>
      have hlt := (pbtNumVal_lt_zero_iff hWf).mpr ⟨hpos, bv64_eq1_nat hRo.2.2.1 (by assumption)⟩
      have hs : pbtIntSign (pbtNumVal limbs n) = -1 := by unfold pbtIntSign; simp [hlt]
      rw [hs] at hQ; change Q ((0 : BitVec 64) - (1 : BitVec 64), ()) m
      rw [bv64_neg1_eq]; exact hQ
    · ftactic =>
      have hgt := (pbtNumVal_gt_zero_iff hWf).mpr
        ⟨hpos, bv64_ne1_zero_of_le1 hWf.2.2.1 (by assumption)⟩
      have hs : pbtIntSign (pbtNumVal limbs n) = 1 := by
        unfold pbtIntSign; simp [show ¬ pbtNumVal limbs n < 0 by omega, hgt]
      rw [hs] at hQ; exact hQ

/-! ## 7. `brep_pbt_eval_plane_hom_wp` (`5`) & `brep_pbt_plane_dot_sgn_wp` (`6`) -/

public theorem brep_pbt_eval_plane_hom_wp (Γ : Env)
    (hAdd : Γ.Has "brep_pbt_bi_add_sub" brepPbtBiAddSubSpec)
    (hMul : Γ.Has "brep_pbt_bi_mul" brepPbtBiMulSpec) :
    ∀ xs m Q X, brepPbtEvalPlaneHomSpec xs m Q X →
      Func.wp Γ brep_pbt_eval_plane_hom.body xs m Q X := by
  dsimp [brep_pbt_eval_plane_hom]
  rintro ⟨arenaPtr, ptPtr, plPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨st, pt, pl, R, hInPt, hInPl, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtArenaAt arenaPtr st ⋆ PbtNumSlot outPtr) ⋆ R) m)
  have hmEq0 : (PbtArenaAt arenaPtr st ⋆ (PbtNumSlot outPtr ⋆ Eq mR)) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hPtRoR, hPlRoR⟩ := hRoR mR hRm
  have hPtRo := pbtHomPtRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hPtRoR
  have hPlRo := pbtHomPlaneRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hPlRoR
  obtain ⟨limbsPtr, tmpPtr, hWf0, _, lTmp, hm8⟩ := pbtArenaAt_open8 hmEq0
  have hRetInv : ∀ hInv : ¬ ((0 < pt.w.len ∧ pt.w.neg = 0) ∧
      (0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len)), Q (2#64, ()) m := fun hInv =>
    hQ 2#64 st m hWf0 (pbtArenaExtends_refl st) ⟨fun _ => hInv, fun _ => rfl⟩
      (fun _ => ⟨rfl, rfl, rfl⟩) (fun hv => absurd hv hInv) (fun h => absurd h (by decide))
  unfold Func.wp brep_pbt_eval_plane_hom_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_add_pbt hPtRo.2.2.2.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic =>
        exact hRetInv (fun h => by
          have := bv64_eq0_nat hPtRo.2.2.2.2.1 (by assumption); omega)
    ftactic =>
    have hwPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 pt.w.len ≠ 0#64)
    apply wp_load64_add_pbt hPtRo.2.2.2.2.2.2.2.2.2.1; sym =>
      fsteps_nogrp
      · ftactic =>
          exact hRetInv (fun h => by
            have := bv64_ne0_pos (by assumption : BitVec.ofNat 64 pt.w.neg ≠ 0#64); omega)
      ftactic =>
      have hwNeg0 := bv64_eq0_nat hPtRo.2.2.2.2.2.1 (by assumption)
      apply wp_load64_pbt hPlRo.1.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
      apply wp_load64_add_pbt hPlRo.2.1.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
      apply wp_load64_add_pbt hPlRo.2.2.1.2.2.2.2.2.1; sym =>
        fsteps_nogrp
        · ftactic =>
          have ⟨h1, h2, h3⟩ :=
            (bv64_or3_eq0_iff hPlRo.1.2.1 hPlRo.2.1.2.1 hPlRo.2.2.1.2.1).mp (by assumption)
          exact hRetInv (fun h => by omega)
        ftactic =>
        have hPlNz : 0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len :=
          Classical.byContradiction fun hn => (by assumption : _ ≠ 0#64)
            ((bv64_or3_eq0_iff hPlRo.1.2.1 hPlRo.2.1.2.1 hPlRo.2.2.1.2.1).mpr (by omega))
        have hVal := And.intro (And.intro hwPos hwNeg0) hPlNz
        have hCap0 : ∀ st' m', st'.Wf → st.Extends st' →
            (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot tmpPtr ⋆
             PbtNumSlot (tmpPtr + 32#64) ⋆ PbtNumSlot (tmpPtr + 64#64) ⋆
             PbtNumSlot (tmpPtr + 96#64) ⋆ PbtNumSlot (tmpPtr + 128#64) ⋆
             PbtNumSlot (tmpPtr + 160#64) ⋆ PbtNumSlot (tmpPtr + 192#64) ⋆
             PbtNumSlot (tmpPtr + 224#64) ⋆ PbtNumSlot outPtr ⋆ Eq mR) m' → Q (3#64, ()) m' :=
          fun st' m' hWf' hE' hm' => hQ 3#64 st' m' hWf' hE'
            ⟨fun h => absurd h (by decide), fun hn => absurd hVal hn⟩
            (fun hn => absurd hVal hn) (fun _ => Or.inl rfl)
            (fun _ => fperm% (sep_eq_to_pred_pbt hRm
              (fperm% (pbtArenaAt_close8 (fperm% hm')) : (_ ⋆ Eq mR) m')))
        apply wp_load64_pbt lTmp; sym => fsteps_nogrp; ftactic =>
        dsimp only; rw [bv64_idx32_0]
        refine wp_pbt_mul_ret hMul (pbtArenaExtends_refl st) hInPl.1 hInPt.1 (fperm% hm8)
          (fun m' hm' =>
            ⟨pbtNumRoAt_lift (fperm% hm') hPlRoR.1, pbtNumRoAt_lift (fperm% hm') hPtRoR.1⟩)
          (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE' (fperm% hm'))
          fun st1 t0 m1 hWf1 hE01 _ ht0In ht0V hm1 => ?_
        have ⟨hPl1, _⟩ := pbtHomPlaneInArena_extends hWf0 hWf1 hE01 hInPl
        have ⟨hPt1, _⟩ := pbtHomPtInArena_extends hWf0 hWf1 hE01 hInPt
        sym => fsteps_nogrp; ftactic =>
        dsimp only; rw [bv64_idx32_k _ 1#64 32#64]
        refine wp_pbt_mul_ret hMul hE01 hPl1.2.1 hPt1.2.1 (fperm% hm1)
          (fun m' hm' =>
            ⟨pbtNumRoAt_lift (fperm% hm') hPlRoR.2.1, pbtNumRoAt_lift (fperm% hm') hPtRoR.2.1⟩)
          (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE'
            (fperm% (pbtNumAt_to_slot_sep (fperm% hm' : (PbtNumAt tmpPtr t0 ⋆ _) m'))))
          fun st2 t1 m2 hWf2 hE02 hE12 ht1In ht1V hm2 => ?_
        have ⟨hPl2, _⟩ := pbtHomPlaneInArena_extends hWf0 hWf2 hE02 hInPl
        have ⟨hPt2, _⟩ := pbtHomPtInArena_extends hWf0 hWf2 hE02 hInPt
        sym => fsteps_nogrp; ftactic =>
        dsimp only; rw [bv64_idx32_k _ 2#64 64#64]
        refine wp_pbt_mul_ret hMul hE02 hPl2.2.2.1 hPt2.2.2.1 (fperm% hm2)
          (fun m' hm' =>
            ⟨pbtNumRoAt_lift (fperm% hm') hPlRoR.2.2.1, pbtNumRoAt_lift (fperm% hm') hPtRoR.2.2.1⟩)
          (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE'
            (fperm% (pbt_drop2 (fperm% hm' : (PbtNumAt tmpPtr t0 ⋆ PbtNumAt (tmpPtr + 32#64) t1 ⋆
              _) m'))))
          fun st3 t2 m3 hWf3 hE03 hE23 ht2In ht2V hm3 => ?_
        have ⟨hPl3, _⟩ := pbtHomPlaneInArena_extends hWf0 hWf3 hE03 hInPl
        have ⟨hPt3, _⟩ := pbtHomPtInArena_extends hWf0 hWf3 hE03 hInPt
        sym => fsteps_nogrp; ftactic =>
        dsimp only; rw [bv64_idx32_k _ 3#64 96#64]
        refine wp_pbt_mul_ret hMul hE03 hPl3.2.2.2 hPt3.2.2.2 (fperm% hm3)
          (fun m' hm' =>
            ⟨pbtNumRoAt_lift (fperm% hm') hPlRoR.2.2.2, pbtNumRoAt_lift (fperm% hm') hPtRoR.2.2.2⟩)
          (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE'
            (fperm% (pbt_drop3 (fperm% hm' : (PbtNumAt tmpPtr t0 ⋆ PbtNumAt (tmpPtr + 32#64) t1 ⋆
              PbtNumAt (tmpPtr + 64#64) t2 ⋆ _) m'))))
          fun st4 t3 m4 hWf4 hE04 hE34 ht3In ht3V hm4 => ?_
        have ⟨ht0_4, ht0_4V⟩ := pbtNumInArena_extends hWf1 hWf4
          (pbtArenaExtends_trans hE12 (pbtArenaExtends_trans hE23 hE34)) ht0In
        have ⟨ht1_4, ht1_4V⟩ :=
          pbtNumInArena_extends hWf2 hWf4 (pbtArenaExtends_trans hE23 hE34) ht1In
        sym => fsteps_nogrp; ftactic =>
        dsimp only; rw [bv64_idx32_0, bv64_idx32_k _ 1#64 32#64, bv64_idx32_k _ 4#64 128#64]
        refine wp_pbt_add_ret hAdd hE04 ht0_4 ht1_4 (fperm% hm4)
          (fun m' hm' => ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumAt_to_ro (fperm% hm')⟩)
          (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE'
            (fperm% (pbt_drop4 (fperm% hm' : (PbtNumAt tmpPtr t0 ⋆ PbtNumAt (tmpPtr + 32#64) t1 ⋆
              PbtNumAt (tmpPtr + 64#64) t2 ⋆ PbtNumAt (tmpPtr + 96#64) t3 ⋆ _) m'))))
          fun st5 t4 m5 hWf5 hE05 hE45 ht4In ht4V hm5 => ?_
        have ⟨ht2_5, ht2_5V⟩ :=
          pbtNumInArena_extends hWf3 hWf5 (pbtArenaExtends_trans hE34 hE45) ht2In
        have ⟨ht3_5, ht3_5V⟩ := pbtNumInArena_extends hWf4 hWf5 hE45 ht3In
        sym => fsteps_nogrp; ftactic =>
        dsimp only; rw [bv64_idx32_k _ 2#64 64#64, bv64_idx32_k _ 3#64 96#64,
          bv64_idx32_k _ 5#64 160#64]
        refine wp_pbt_add_ret hAdd hE05 ht2_5 ht3_5 (fperm% hm5)
          (fun m' hm' => ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumAt_to_ro (fperm% hm')⟩)
          (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE'
            (fperm% (pbtNumAt_to_slot_sep (fperm% (pbt_drop4 (fperm% hm' : (PbtNumAt tmpPtr t0 ⋆
              PbtNumAt (tmpPtr + 32#64) t1 ⋆ PbtNumAt (tmpPtr + 64#64) t2 ⋆
              PbtNumAt (tmpPtr + 96#64) t3 ⋆ _) m')) : (PbtNumAt (tmpPtr + 128#64) t4 ⋆ _) m'))))
          fun st6 t5 m6 hWf6 hE06 hE56 ht5In ht5V hm6 => ?_
        have ⟨ht4_6, ht4_6V⟩ := pbtNumInArena_extends hWf5 hWf6 hE56 ht4In
        sym => fsteps_nogrp; ftactic =>
        dsimp only; rw [bv64_idx32_k _ 4#64 128#64, bv64_idx32_k _ 5#64 160#64]
        refine wp_pbt_add_ret hAdd hE06 ht4_6 ht5In (fperm% hm6)
          (fun m' hm' => ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumAt_to_ro (fperm% hm')⟩)
          (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE'
            (fperm% (pbt_drop2 (fperm% (pbt_drop4 (fperm% hm' : (PbtNumAt tmpPtr t0 ⋆
              PbtNumAt (tmpPtr + 32#64) t1 ⋆ PbtNumAt (tmpPtr + 64#64) t2 ⋆
              PbtNumAt (tmpPtr + 96#64) t3 ⋆ _) m')) : (PbtNumAt (tmpPtr + 128#64) t4 ⋆
              PbtNumAt (tmpPtr + 160#64) t5 ⋆ _) m'))))
          fun st7 res m7 hWf7 hE07 _ hResIn hResV hm7 => ?_
        have hResRo := pbtNumAt_to_ro (fperm% hm7 : (PbtNumAt outPtr res ⋆ _) m7)
        have hM := pbt_drop2 (fperm% (pbt_drop4 (fperm% hm7 : (PbtNumAt tmpPtr t0 ⋆
          PbtNumAt (tmpPtr + 32#64) t1 ⋆ PbtNumAt (tmpPtr + 64#64) t2 ⋆
          PbtNumAt (tmpPtr + 96#64) t3 ⋆ _) m7)) : (PbtNumAt (tmpPtr + 128#64) t4 ⋆
          PbtNumAt (tmpPtr + 160#64) t5 ⋆ _) m7)
        have hmFin : (PbtArenaAt arenaPtr st7 ⋆ PbtNumAt outPtr res ⋆ R) m7 :=
          fperm% (sep_eq_to_pred_pbt hRm (fperm% (pbtArenaAt_close8 (fperm% hM)) : (_ ⋆ Eq mR) m7))
        have hEvEq : pbtNumVal st7.limbs res =
            evalHomPlaneInt (pt.toHomPt3 st.limbs) (pl.toHomPlane3 st.limbs) := by
          have ⟨_, ha1⟩ := pbtNumInArena_extends hWf0 hWf1 hE01 hInPl.2.1
          have ⟨_, hx1⟩ := pbtNumInArena_extends hWf0 hWf1 hE01 hInPt.2.1
          have ⟨_, hb2⟩ := pbtNumInArena_extends hWf0 hWf2 hE02 hInPl.2.2.1
          have ⟨_, hy2⟩ := pbtNumInArena_extends hWf0 hWf2 hE02 hInPt.2.2.1
          have ⟨_, hc3⟩ := pbtNumInArena_extends hWf0 hWf3 hE03 hInPl.2.2.2
          have ⟨_, hz3⟩ := pbtNumInArena_extends hWf0 hWf3 hE03 hInPt.2.2.2
          rw [hResV, ht4_6V, ht4V, ht0_4V, ht1_4V, ht0V, ht1V, ht5V, ht2_5V, ht3_5V, ht2V, ht3V,
            ha1, hx1, hb2, hy2, hc3, hz3]
          unfold evalHomPlaneInt PbtHomPtModel.toHomPt3 PbtHomPlaneModel.toHomPlane3
          dsimp only; omega
        have hQFin : Q (BitVec.ofInt 64 (pbtIntSign (pbtNumVal st7.limbs res)), ()) m7 := by
          rw [hEvEq]
          refine hQ _ st7 m7 hWf7 hE07 ⟨fun h2 => ?_, fun hn => absurd hVal hn⟩
            (fun hn => absurd hVal hn) (fun _ => Or.inr ⟨rfl, res, hResIn, hEvEq, hmFin⟩)
            (fun h3 => ?_)
          · exfalso; unfold pbtIntSign at h2; split at h2 <;> (try split at h2) <;> exact absurd h2
              (by decide)
          · exfalso; unfold pbtIntSign at h3; split at h3 <;> (try split at h3) <;> exact absurd h3
              (by decide)
        sym => fsteps_nogrp; ftactic =>
        refine pbt_wp_sign_after_load hResRo hResIn.2 hQFin fun hpos => ?_
        sym => fsteps_nogrp; ftactic => exact pbt_wp_sign_neg_load hResRo hResIn.2 hpos hQFin

#assert_std3 brep_pbt_eval_plane_hom_wp

#assert_std3 pbt_drop2
#assert_std3 pbt_drop3
#assert_std3 pbt_drop4
#assert_std3 pbt_wp_sign_after_load
#assert_std3 pbt_wp_sign_neg_load
#assert_std3 bv64_idx32_0
#assert_std3 bv64_idx32_k
#assert_std3 wp_load64_pbt
#assert_std3 wp_store64_pbt
#assert_std3 wp_store64_imm_pbt
#assert_std3 wp_load64_add_pbt
#assert_std3 wp_store64_add_pbt
#assert_std3 sep_eq_to_pred_pbt
#assert_std3 bv64_mul8_pbt
#assert_std3 bv64_mul32_pbt
#assert_std3 bv64_mul64_pbt
#assert_std3 bv64_mul80_pbt
#assert_std3 bv64_mul128_pbt
#assert_std3 array64_four_eq_pbt
#assert_std3 array64_eight_eq_pbt
#assert_std3 pbtU64ArrayAt_load
#assert_std3 pbtU64ArrayAt_store
#assert_std3 pbtNumSlot_store
#assert_std3 pbtNumAt_to_slot
#assert_std3 pbtNumAt_to_slot_sep
#assert_std3 pbtNumAt_to_ro
#assert_std3 pbtNumRoAt_lift
#assert_std3 pbtHomPtRoAt_lift
#assert_std3 pbtHomPlaneRoAt_lift
#assert_std3 pbtArenaLimbsAt_open
#assert_std3 pbtNumInArena_extends
#assert_std3 pbtHomPtInArena_extends
#assert_std3 pbtHomPlaneInArena_extends
#assert_std3 pbtArenaAt_open8
#assert_std3 pbtArenaAt_close8
#assert_std3 pbtArenaLimbsAt_load_limbs
#assert_std3 pbt_call_bi_cmp
#assert_std3 wp_pbt_mul_ret
#assert_std3 wp_pbt_add_ret

end LeanQbe.T.Examples.BRep.Proofs
