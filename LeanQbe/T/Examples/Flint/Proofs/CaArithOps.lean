/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
public import LeanQbe.T.Examples.Flint.Proofs.CaCore
public import LeanQbe.T.Examples.Flint.Proofs.CaArith
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import Init.Grind.Ordered.Rat

/-!
# FrameCalc WP Proofs for Calcium `ca_addsub` (`15`) & Shared BinOp Combinators

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_addsub` (Fn 15) and shared binary-operation aliasing/arena/field combinators reused by
`CaArithInv` (`ca_mul`, `ca_inv_quad_monomial_fast`, `ca_inv`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## Shared `CaBinPre` / `CaUnaryPre` Read, Aliasing, & Fast-Path Combinators -/

theorem caBinPre_swap {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {res x y : BitVec 64} {xv yv : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CaBinPre L st cs res x y xv yv R m) :
    CaBinPre L st cs res y x yv xv R m := by
  unfold CaBinPre at hm ⊢
  obtain ⟨mRes, mR, rfl, hd, hRes, hRx, hRy, hR⟩ := sep_iff.mp hm
  refine sep_iff.mpr ⟨mRes, mR, rfl, hd, ?_, hRy, hRx, hR⟩
  by_cases hy : res = y
  · subst hy; simp only [↓reduceIte] at hRes ⊢
    by_cases hx : res = x
    · subst hx; simp only [↓reduceIte] at hRes ⊢; exact ⟨hRes.1.symm, hRes.1 ▸ hRes.2⟩
    · simp only [hx, ↓reduceIte] at hRes ⊢; exact hRes
  · simp only [hy, ↓reduceIte] at hRes ⊢
    by_cases hx : res = x
    · subst hx; simp only [↓reduceIte] at hRes ⊢; exact hRes
    · simp only [hx, ↓reduceIte] at hRes ⊢; exact hRes

theorem caBinPre_drop_x_to_unary_y {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {res x y : BitVec 64} {xv yv : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CaBinPre L st cs res x y xv yv R m) : CaUnaryPre L st cs res y yv R m :=
  caBinPre_drop_y_to_unary_x (caBinPre_swap hm)

theorem caBinPre_with_slot_to_unary_x {L : CaCtxLayout} {ctx tmp res x y : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xv yv : CaElemRef} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot tmp ⋆ CaBinPre L st cs res x y xv yv R) m) :
    (CaCtxFullAt L ctx st ar cs ⋆
      CaUnaryPre L st cs tmp x xv (CaBinPre L st cs res x y xv yv R)) m := by
  have h1 := caBinPre_with_slot_to_unary_y (m := m)
    (sep_mono (P' := CaBinPre L st cs res y x yv xv R) (fun _ h => caBinPre_swap h)
      (by framecalc using hm : (CaBinPre L st cs res x y xv yv R ⋆ _) m) |> fun h => by
        framecalc using h)
  obtain ⟨mC, mU, rfl, hd, hC, hU⟩ := sep_iff.mp h1
  unfold CaUnaryPre at hU ⊢
  obtain ⟨mT, mB, rfl, hd2, hT, hRx, hB⟩ := sep_iff.mp hU
  exact sep_iff.mpr ⟨mC, mT.union mB, rfl, hd, hC,
    sep_iff.mpr ⟨mT, mB, rfl, hd2, hT, hRx, caBinPre_swap hB⟩⟩

def caElemSpecBv (x : CaElemRef) : BitVec 64 :=
  match x with | .special tag => BitVec.ofNat 64 tag | _ => 0#64

theorem caReads_load_special {st : PoolState} {m : Mem 64} {p : BitVec 64} {x : CaElemRef}
    (hr : CaReads st m p x) : loadVal m i64 (p + 8#64) = some (caElemSpecBv x) := by
  cases x <;> exact hr.2.1

theorem caReads_load_field {st : PoolState} {m : Mem 64} {p : BitVec 64} {x : CaElemRef}
    (hns : ∀ tag, x ≠ .special tag) (hr : CaReads st m p x) :
    loadVal m i64 p = some (BitVec.ofNat 64 (caElemFieldIdx x)) := by
  cases x with
  | rat _ => exact hr.1
  | nf _ _ => exact hr.1
  | mpolyQ _ _ _ => exact hr.1
  | special tag => exact absurd rfl (hns tag)

theorem caReadable_to_reads_ctx {L : CaCtxLayout} {ctx p : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ (fun mR => CaReadable L st cs mR p x ∧ R mR)) m) :
    CaReads st m p x :=
  caReadable_to_caReads_full hm

theorem caUnaryPre_reads_x {L : CaCtxLayout} {ctx res x : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {xv : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs res x xv R) m) :
    CaReads st m x xv := by
  obtain ⟨mC, mU, rfl, hdCU, hC, hU⟩ := sep_iff.mp hm
  unfold CaUnaryPre at hU
  obtain ⟨mRes, mR, rfl, hdRR, hRes, hRx, hR⟩ := sep_iff.mp hU
  by_cases hx : res = x
  · subst hx; simp only [↓reduceIte] at hRes
    have hr := caFullAt_to_caReads (by framecalc using hRes : (CaFullAt st res xv ⋆ emp) mRes)
    exact CaReads.mono_mem (memSub_trans (memSub_union_left hdRR) memSub_union_right) hr
  · have hCR : (CaCtxFullAt L ctx st ar cs ⋆ (fun m0 => CaReadable L st cs m0 x xv ∧ R m0))
        (mC.union mR) := by
      refine sep_iff.mpr ⟨mC, mR, rfl, ?_, hC, hRx hx, hR⟩
      rw [inter_eq]; ext k; simp only [getElem?_inter]
      by_cases h1 : k ∈ mC
      · have h2 : k ∉ mR := fun hr => (eq_empty_iff_forall_not_mem.mp hdCU k)
          (by rw [inter_eq, mem_inter_iff]
              exact ⟨h1, by rw [union_eq, mem_union_iff]; exact Or.inr hr⟩)
        simp [h2]
      · simp [Std.ExtHashMap.getElem?_eq_none h1]
    have hr := caReadable_to_reads_ctx hCR
    have hsub : memSub (mC.union mR) (mC.union (mRes.union mR)) := by
      intro k v hk
      simp only [union_eq, getElem?_union] at hk ⊢
      cases hrk : mR[k]? with
      | some w => rw [hrk] at hk; exact hk
      | none =>
        rw [hrk] at hk; dsimp only [Option.or] at hk ⊢
        have hnres : mRes[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmem =>
          (eq_empty_iff_forall_not_mem.mp hdCU k)
            (by rw [inter_eq, mem_inter_iff]
                exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl),
                  by rw [union_eq, mem_union_iff]; exact Or.inl hmem⟩)
        rw [hnres]; exact hk
    exact CaReads.mono_mem hsub hr

theorem caBinPre_reads_x {L : CaCtxLayout} {ctx res x y : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {xv yv : CaElemRef} {R F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((CaCtxFullAt L ctx st ar cs ⋆ CaBinPre L st cs res x y xv yv R) ⋆ F) m) :
    CaReads st m x xv := by
  obtain ⟨m1, m2, rfl, hd, h1, _⟩ := sep_iff.mp hm
  have h2 := sep_mono (P' := CaUnaryPre L st cs res x xv R)
    (fun _ h => caBinPre_drop_y_to_unary_x h)
    (by framecalc using h1 : (CaBinPre L st cs res x y xv yv R ⋆ _) m1)
  exact CaReads.mono_mem (memSub_union_left hd) (caUnaryPre_reads_x (by framecalc using h2))

theorem caBinPre_reads_y {L : CaCtxLayout} {ctx res x y : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {xv yv : CaElemRef} {R F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((CaCtxFullAt L ctx st ar cs ⋆ CaBinPre L st cs res x y xv yv R) ⋆ F) m) :
    CaReads st m y yv := by
  obtain ⟨m1, m2, rfl, hd, h1, _⟩ := sep_iff.mp hm
  have h2 := sep_mono (P' := CaUnaryPre L st cs res y yv R)
    (fun _ h => caBinPre_drop_x_to_unary_y h)
    (by framecalc using h1 : (CaBinPre L st cs res x y xv yv R ⋆ _) m1)
  exact CaReads.mono_mem (memSub_union_left hd) (caUnaryPre_reads_x (by framecalc using h2))

theorem caReads_rat_unpack {st : PoolState} {m : Mem 64} {p : BitVec 64} {q : Rat}
    (hr : CaReads st m p (.rat q)) :
    ∃ qn qd : BitVec 64,
      loadVal m i64 (p + 16#64) = some qn ∧ loadVal m i64 (p + 24#64) = some qd ∧
      BigInt.Denotes st qn (BigRat.ofRat q).num ∧ BigInt.Denotes st qd (BigRat.ofRat q).den := by
  obtain ⟨mSub, hsub, qn, qd, hcells, hqn, hqd⟩ := hr.2.2
  have hldN : loadVal mSub i64 (p + 16#64) = some qn :=
    loadVal_cell64 (by framecalc using hcells : (cell64 (p + 16#64) qn ⋆ _) mSub)
  have hldD : loadVal mSub i64 (p + 24#64) = some qd := by
    rw [show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hcells
    exact loadVal_cell64 (by framecalc using hcells : (cell64 (p + 24#64) qd ⋆ _) mSub)
  exact ⟨qn, qd, loadVal_of_memSub hsub hldN, loadVal_of_memSub hsub hldD, hqn, hqd⟩

theorem ca_elem_field_zero_iff_rat {L : CaCtxLayout} {cs : CaCtxState} {x : CaElemRef}
    (hwf : cs.Wf L) (hxwf : CaElemWf cs x) (hns : ∀ tag, x ≠ .special tag) :
    BitVec.ofNat 64 (caElemFieldIdx x) = 0#64 ↔ ∃ q : Rat, x = .rat q := by
  constructor
  · intro h0
    have hlt := (caElemWf_field_lt hwf hxwf).2
    have hnat : caElemFieldIdx x = 0 := by
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : caElemFieldIdx x < 2 ^ 64)] at this
      simpa using this
    cases x with
    | rat q => exact ⟨q, rfl⟩
    | nf fi P =>
      simp only [caElemFieldIdx] at hnat; subst hnat
      obtain ⟨_, ⟨e, m, hget⟩, _⟩ := hxwf
      rw [hwf.2.2.2.2.1] at hget; cases hget
    | mpolyQ fi num den =>
      simp only [caElemFieldIdx] at hnat; subst hnat
      obtain ⟨_, _, _, _, _, hget, _⟩ := hxwf
      rw [hwf.2.2.2.2.1] at hget; cases hget
    | special tag => exact absurd rfl (hns tag)
  · rintro ⟨q, rfl⟩; rfl

theorem bi_zero_iff_rat_zero {st : PoolState} {qn : BitVec 64} {q : Rat}
    (hqn : BigInt.Denotes st qn (BigRat.ofRat q).num) :
    qn = 1#64 ↔ q = 0 := by
  rw [BigInt.Denotes.eq_one_iff hqn]
  constructor
  · intro h0
    have hqnum : q.num = 0 := h0
    cases q with | mk' num den hdn hcop =>
      simp only at hqnum; subst hqnum
      have hden1 : den = 1 := by simpa [Nat.Coprime] using hcop
      subst hden1; rfl
  · intro h0; subst h0; rfl

theorem bi_one_one_iff_rat_one {st : PoolState} {qn qd : BitVec 64} {q : Rat}
    (hqn : BigInt.Denotes st qn (BigRat.ofRat q).num)
    (hqd : BigInt.Denotes st qd (BigRat.ofRat q).den) :
    (qn = 3#64 ∧ qd = 3#64) ↔ q = 1 := by
  rw [BigInt.Denotes.eq_three_iff hqn, BigInt.Denotes.eq_three_iff hqd]
  constructor
  · rintro ⟨hn, hd⟩
    cases q with | mk' num den hdn hcop =>
      simp only [BigRat.ofRat] at hn hd; subst hn
      have hd1 : den = 1 := by omega
      subst hd1; rfl
  · intro h1; subst h1; exact ⟨rfl, rfl⟩

theorem caHdrSlot_split_rat {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaHdrSlot p ⋆ F) m) :
    ∃ w0 w1 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ BigRat.Slot (p + 16#64) ⋆
        region (p + 32#64) 112 ⋆ F) m := by
  obtain ⟨mH, mF, rfl, hd, hH, hF⟩ := sep_iff.mp hm
  unfold CaHdrSlot at hH
  rw [show (144 : Nat) = 32 + 112 by decide, region_split (by decide)] at hH
  obtain ⟨m1, m2, rfl, hd1, h1, h2⟩ := sep_iff.mp hH
  obtain ⟨ws, hlen, harr⟩ := region_to_array64C 4 p (by decide) h1
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩
  all_goals first | simp at hlen | skip
  simp only [array64] at harr
  have hbr : (BigRat.Slot (p + 16#64) ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1)) m1 := by
    have ha1 : p + 16#64 + 8#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    have h0 : ((cell64 (p + 16#64) w2 ⋆ cell64 (p + 16#64 + 8#64) w3) ⋆
        (cell64 p w0 ⋆ cell64 (p + 8#64) w1)) m1 := by rw [ha1]; framecalc using harr
    exact sep_mono (P' := BigRat.Slot (p + 16#64)) (fun _ h => ⟨w2, w3, h⟩) h0
  have htot := sep_iff.mpr ⟨m1.union m2, mF, rfl, hd, sep_iff.mpr ⟨m1, m2, rfl, hd1, hbr, h2⟩, hF⟩
  exact ⟨w0, w1, by framecalc using htot⟩

@[expose] def caOptReg (p : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  if p = 0#64 then emp else region p n

theorem ca_alloc_to_opt {arPtr p : BitVec 64} {ar : ArenaState} {bytes : BitVec 64}
    {al : Nat} {F : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hal : ((if bytes.toNat = 0 then 8 else bytes.toNat) + 7) / 8 * 8 = al)
    (hA : (p = 0#64 ∧ (FlintArenaAt arPtr ar ⋆ F) m) ∨
      (p = ar.bufPtr + BitVec.ofNat 64 ar.top ∧ p ≠ 0#64 ∧
       ((if bytes.toNat = 0 then 8 else bytes.toNat) + 7) / 8 * 8 ≤ ar.cap - ar.top ∧
       (ar.bump (((if bytes.toNat = 0 then 8 else bytes.toNat) + 7) / 8 * 8)).Wf ∧
       ar.Extends (ar.bump (((if bytes.toNat = 0 then 8 else bytes.toNat) + 7) / 8 * 8)) ∧
       (FlintArenaAt arPtr (ar.bump (((if bytes.toNat = 0 then 8 else bytes.toNat) + 7) / 8 * 8)) ⋆
        region p (((if bytes.toNat = 0 then 8 else bytes.toNat) + 7) / 8 * 8) ⋆ F) m)) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (FlintArenaAt arPtr ar' ⋆ caOptReg p al ⋆ F) m := by
  rcases hA with ⟨rfl, hm⟩ | ⟨_, hne, _, har', hExt, hm⟩
  · refine ⟨ar, har, ArenaState.Extends.refl ar, ?_⟩
    unfold caOptReg; simp only [↓reduceIte]; framecalc using hm
  · rw [hal] at har' hExt hm
    refine ⟨ar.bump al, har', hExt, ?_⟩
    unfold caOptReg; simp only [hne, ↓reduceIte]; framecalc using hm

theorem caCtxFullAt_retire_opt {L : CaCtxLayout} {ctx p : BitVec 64} {n : Nat}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hn : n ≤ 2 ^ 64)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ caOptReg p n ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ R) m := by
  unfold caOptReg at hm
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at hm
    exact ⟨ar, har, ArenaState.Extends.refl ar, by framecalc using hm⟩
  · simp only [hp, ↓reduceIte] at hm
    exact caCtxFullAt_retire_region (m := m) (n := n) har hn hm

theorem caCtxFullAt_retire_opt4 {L : CaCtxLayout} {ctx p1 p2 p3 p4 : BitVec 64}
    {n1 n2 n3 n4 : Nat} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (h1 : n1 ≤ 2 ^ 64) (h2 : n2 ≤ 2 ^ 64) (h3 : n3 ≤ 2 ^ 64) (h4 : n4 ≤ 2 ^ 64)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ caOptReg p1 n1 ⋆ caOptReg p2 n2 ⋆
      caOptReg p3 n3 ⋆ caOptReg p4 n4 ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ R) m := by
  obtain ⟨a1, ha1, e1, m1⟩ := caCtxFullAt_retire_opt har h1
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ caOptReg p1 n1 ⋆
      (caOptReg p2 n2 ⋆ caOptReg p3 n3 ⋆ caOptReg p4 n4 ⋆ R)) m)
  obtain ⟨a2, ha2, e2, m2⟩ := caCtxFullAt_retire_opt ha1 h2
    (by framecalc using m1 : (CaCtxFullAt L ctx st a1 cs ⋆ caOptReg p2 n2 ⋆
      (caOptReg p3 n3 ⋆ caOptReg p4 n4 ⋆ R)) m)
  obtain ⟨a3, ha3, e3, m3⟩ := caCtxFullAt_retire_opt ha2 h3
    (by framecalc using m2 : (CaCtxFullAt L ctx st a2 cs ⋆ caOptReg p3 n3 ⋆
      (caOptReg p4 n4 ⋆ R)) m)
  obtain ⟨a4, ha4, e4, m4⟩ := caCtxFullAt_retire_opt (m := m) ha3 h4 (by framecalc using m3)
  exact ⟨a4, ha4, ArenaState.Extends.trans e1 (ArenaState.Extends.trans e2
    (ArenaState.Extends.trans e3 e4)), m4⟩

theorem caCtxFullAt_retire_cell_3slots {L : CaCtxLayout} {ctx f p1 p2 p3 wf : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ cell64 f wf ⋆ CaFullSlot p1 ⋆ CaFullSlot p2 ⋆
      CaFullSlot p3 ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ R) m := by
  have hr0 := sep_mono (P' := region f 8) (fun _ h => cell64_to_region h)
    (by framecalc using hm : (cell64 f wf ⋆ (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot p1 ⋆
      CaFullSlot p2 ⋆ CaFullSlot p3 ⋆ R)) m)
  obtain ⟨a1, ha1, e1, m1⟩ := caCtxFullAt_retire_region (m := m) (n := 8) har (by decide)
    (by framecalc using hr0)
  obtain ⟨a2, ha2, e2, m2⟩ := caCtxFullAt_retire_fullSlotA ha1
    (by framecalc using m1 : (CaCtxFullAt L ctx st a1 cs ⋆ CaFullSlot p1 ⋆
      (CaFullSlot p2 ⋆ CaFullSlot p3 ⋆ R)) m)
  obtain ⟨a3, ha3, e3, m3⟩ := caCtxFullAt_retire_fullSlotA ha2
    (by framecalc using m2 : (CaCtxFullAt L ctx st a2 cs ⋆ CaFullSlot p2 ⋆
      (CaFullSlot p3 ⋆ R)) m)
  obtain ⟨a4, ha4, e4, m4⟩ := caCtxFullAt_retire_fullSlotA (m := m) ha3 (by framecalc using m3)
  exact ⟨a4, ha4, ArenaState.Extends.trans e1 (ArenaState.Extends.trans e2
    (ArenaState.Extends.trans e3 e4)), m4⟩

theorem caCtxFullAt_split_pool_with_args {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (BiPool.At L.poolPtr st ⋆ F st ⋆ R) m ∧
      (∀ (st1 st2 : PoolState) (m0 : Mem 64), st1.Extends st2 → F st1 m0 → F st2 m0) ∧
      (∀ (mF : Mem 64), F st mF → ∀ (aidx : Nat) (hlt : aidx < cs.args.length),
        CaReads st mF (L.argsPtr + BitVec.ofNat 64 (144 * aidx)) (cs.args[aidx]'hlt)) ∧
      ∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (BiPool.At L.poolPtr st' ⋆ F st' ⋆ R') m' → (CaCtxFullAt L ctxPtr st' ar cs ⋆ R') m' := by
  obtain ⟨hwf, _⟩ := caCtxFullAt_unpack hm
  obtain ⟨mCtx, mR, rfl, hdisjR, ⟨_, hu0⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨mQ, mT, rfl, hdisjQT, ⟨h1, h2, h3, hQm⟩, hT⟩ := sep_iff.mp
    (by framecalc using hu0 :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
        cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
        cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
        cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
        cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
        cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
        cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
        cell64 (ctxPtr + 72#64) L.argsPtr ⋆
        cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
        cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
        cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
        cell64 (ctxPtr + 112#64) cs.trigForm ⋆
        CaExtArrayAt st L.extsPtr cs.exts ⋆
        region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
          (224 * (L.extCap - cs.exts.length)) ⋆
        CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
        region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
          (96 * (L.fieldCap - cs.fields.length)) ⋆
        CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
        region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
          (144 * (L.argCap - cs.args.length)))) mCtx)
  let F : PoolState → Mem 64 → Prop := fun s =>
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
    FlintArenaAt L.arenaPtr ar ⋆ region L.scrPtr L.scrCap ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
    cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
    cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    CaExtArrayAt s L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆
    CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · have h0 := sep_iff.mpr ⟨mQ.union mT, mR, rfl, hdisjR,
      sep_iff.mpr ⟨mQ, mT, rfl, hdisjQT, hQm, hT⟩, hR⟩
    dsimp only [F]; framecalc using h0
  · intro st1 st2 m0 hExt hF
    dsimp only [F] at hF ⊢
    have hE := sep_mono (P' := CaExtArrayAt st2 L.extsPtr cs.exts)
      (fun _ h => CaExtArrayAt.mono hExt h)
      (by framecalc using hF : (CaExtArrayAt st1 L.extsPtr cs.exts ⋆ _) m0)
    have hFi := sep_mono (P' := CaFieldArrayAt st2 L.fieldsPtr cs.fields)
      (fun _ h => CaFieldArrayAt.mono hExt h)
      (by framecalc using hE : (CaFieldArrayAt st1 L.fieldsPtr cs.fields ⋆ _) m0)
    have hAr := sep_mono (P' := CaArgArrayAt st2 L.argsPtr cs.args cs.argSnap)
      (fun _ h => CaArgArrayAt.mono hExt h)
      (by framecalc using hFi : (CaArgArrayAt st1 L.argsPtr cs.args cs.argSnap ⋆ _) m0)
    framecalc using hAr
  · intro mF hF aidx hlt
    dsimp only [F] at hF
    exact caArgArrayAt_getElem_reads (i := aidx) hlt
      (by framecalc using hF : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mF)
  · intro st' R' m' hm'
    dsimp only [F] at hm'
    have hq : (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr
        L.scrCap st' ar ⋆ _) m' :=
      sep_mono (P' := CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr
        L.scrPtr L.scrCap st' ar) (fun _ h => ⟨h1, h2, h3, h⟩)
        (by framecalc using hm' :
          ((cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
            cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
            cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
            cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
            BiPool.At L.poolPtr st' ⋆ FlintArenaAt L.arenaPtr ar ⋆
            region L.scrPtr L.scrCap) ⋆ _) m')
    exact caCtxFullAt_pack hwf (by framecalc using hq)

theorem caBinPre_rat_to_brPre {L : CaCtxLayout} {ctx res x y : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {qx qy : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaBinPre L st cs res x y (.rat qx) (.rat qy) R) m) :
    ∃ (ar1 : ArenaState) (w0 w1 : BitVec 64) (FP : PoolState → Mem 64 → Prop),
      ar1.Wf ∧ ar.Extends ar1 ∧
      (∀ st1 st2 m0, st1.Extends st2 → FP st1 m0 → FP st2 m0) ∧
      ((if res + 16#64 = x + 16#64 then
          if res + 16#64 = y + 16#64 then fun m0 => qx = qy ∧ BigRat.AtRat st (res + 16#64) qx m0
          else BigRat.AtRat st (res + 16#64) qx
        else if res + 16#64 = y + 16#64 then BigRat.AtRat st (res + 16#64) qy
        else BigRat.Slot (res + 16#64)) ⋆
       BiPool.At L.poolPtr st ⋆
       (fun mR =>
         (res + 16#64 ≠ x + 16#64 → BigRatReads st mR (x + 16#64) qx) ∧
         (res + 16#64 ≠ y + 16#64 → BigRatReads st mR (y + 16#64) qy) ∧
         (FP st ⋆ cell64 res w0 ⋆ cell64 (res + 8#64) w1 ⋆ region (res + 32#64) 112 ⋆ R) mR)) m ∧
      (∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (BiPool.At L.poolPtr st' ⋆ FP st' ⋆ R') m' →
        (CaCtxFullAt L ctx st' ar1 cs ⋆ R') m') := by
  have heq16 : ∀ a b : BitVec 64, a + 16#64 = b + 16#64 ↔ a = b := fun a b =>
    ⟨fun h => by have := congrArg (· - 16#64) h; simpa using this, fun h => by rw [h]⟩
  have hPrep : ∃ (ar1 : ArenaState) (w0 w1 : BitVec 64),
      ar1.Wf ∧ ar.Extends ar1 ∧
      (CaCtxFullAt L ctx st ar1 cs ⋆
       (if res = x then
          if res = y then fun m0 => qx = qy ∧ BigRat.AtRat st (res + 16#64) qx m0
          else BigRat.AtRat st (res + 16#64) qx
        else if res = y then BigRat.AtRat st (res + 16#64) qy
        else BigRat.Slot (res + 16#64)) ⋆
       (fun mRest =>
         (res ≠ x → CaReadable L st cs mRest x (.rat qx)) ∧
         (res ≠ y → CaReadable L st cs mRest y (.rat qy)) ∧
         (cell64 res w0 ⋆ cell64 (res + 8#64) w1 ⋆ region (res + 32#64) 112 ⋆ R) mRest)) m := by
    obtain ⟨mC, mB, rfl, hdCB, hC, hB⟩ := sep_iff.mp hm
    unfold CaBinPre at hB
    obtain ⟨mRes, mR, rfl, hdRR, hRes, hRx, hRy, hR⟩ := sep_iff.mp hB
    by_cases hx : res = x
    · subst hx; simp only [↓reduceIte] at hRes ⊢
      by_cases hy : res = y
      · subst hy; simp only [↓reduceIte] at hRes ⊢
        obtain ⟨hqeq, hAt⟩ := hRes
        dsimp only [CaFullAt] at hAt
        have htot : (CaCtxFullAt L ctx st ar cs ⋆ BigRat.AtRat st (res + 16#64) qx ⋆
            (cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ region (res + 32#64) 112 ⋆ R))
            (mC.union (mRes.union mR)) := by
          have h0 := sep_iff.mpr ⟨mC, mRes.union mR, rfl, hdCB, hC,
            sep_iff.mpr ⟨mRes, mR, rfl, hdRR, hAt, hR⟩⟩
          framecalc using h0
        obtain ⟨mCB, mRest, hu, hd, hCB', hRest⟩ := sep_iff.mp htot
        obtain ⟨mC', mBr, rfl, hd2, hC', hBr⟩ := sep_iff.mp hCB'
        exact ⟨ar, 0#64, 0#64, har, ArenaState.Extends.refl ar,
          sep_iff.mpr ⟨mC'.union mBr, mRest, hu, hd,
            sep_iff.mpr ⟨mC', mBr, rfl, hd2, hC', ⟨CaElemRef.rat.inj hqeq, hBr⟩⟩,
            fun h => absurd rfl h, fun h => absurd rfl h, hRest⟩⟩
      · simp only [hy, ↓reduceIte] at hRes ⊢
        dsimp only [CaFullAt] at hRes
        have htot : ((CaCtxFullAt L ctx st ar cs ⋆ BigRat.AtRat st (res + 16#64) qx) ⋆
            ((cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ region (res + 32#64) 112) ⋆ Eq mR))
            (mC.union (mRes.union mR)) := by
          have h0 := sep_iff.mpr ⟨mC, mRes.union mR, rfl, hdCB, hC,
            sep_iff.mpr ⟨mRes, mR, rfl, hdRR, hRes, rfl⟩⟩
          framecalc using h0
        obtain ⟨mCB, mRest, hu, hd, hCB', hRest⟩ := sep_iff.mp htot
        obtain ⟨m3, mR', rfl, hd3, h3, hmr⟩ := sep_iff.mp hRest
        subst hmr
        have h3R := sep_iff.mpr ⟨m3, mR, rfl, hd3, h3, hR⟩
        exact ⟨ar, 0#64, 0#64, har, ArenaState.Extends.refl ar,
          sep_iff.mpr ⟨mCB, m3.union mR, hu, hd, hCB',
            fun h => absurd rfl h, fun _ => CaReadable.mono_mem memSub_union_right (hRy hy),
            by framecalc using h3R⟩⟩
    · simp only [hx, ↓reduceIte] at hRes ⊢
      by_cases hy : res = y
      · subst hy; simp only [↓reduceIte] at hRes ⊢
        dsimp only [CaFullAt] at hRes
        have htot : ((CaCtxFullAt L ctx st ar cs ⋆ BigRat.AtRat st (res + 16#64) qy) ⋆
            ((cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ region (res + 32#64) 112) ⋆ Eq mR))
            (mC.union (mRes.union mR)) := by
          have h0 := sep_iff.mpr ⟨mC, mRes.union mR, rfl, hdCB, hC,
            sep_iff.mpr ⟨mRes, mR, rfl, hdRR, hRes, rfl⟩⟩
          framecalc using h0
        obtain ⟨mCB, mRest, hu, hd, hCB', hRest⟩ := sep_iff.mp htot
        obtain ⟨m3, mR', rfl, hd3, h3, hmr⟩ := sep_iff.mp hRest
        subst hmr
        have h3R := sep_iff.mpr ⟨m3, mR, rfl, hd3, h3, hR⟩
        exact ⟨ar, 0#64, 0#64, har, ArenaState.Extends.refl ar,
          sep_iff.mpr ⟨mCB, m3.union mR, hu, hd, hCB',
            fun _ => CaReadable.mono_mem memSub_union_right (hRx hx), fun h => absurd rfl h,
            by framecalc using h3R⟩⟩
      · simp only [hy, ↓reduceIte] at hRes ⊢
        have htot0 : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot res ⋆ Eq mR)
            (mC.union (mRes.union mR)) := by
          have h0 := sep_iff.mpr ⟨mC, mRes.union mR, rfl, hdCB, hC,
            sep_iff.mpr ⟨mRes, mR, rfl, hdRR, hRes, rfl⟩⟩
          framecalc using h0
        obtain ⟨ar1, har1, hExt1, hHdr⟩ := caCtxFullAt_retire_slot har htot0
        obtain ⟨w0, w1, hSplit⟩ := caHdrSlot_split_rat (m := mC.union (mRes.union mR))
          (by framecalc using hHdr : (CaHdrSlot res ⋆ (CaCtxFullAt L ctx st ar1 cs ⋆ Eq mR)) _)
        have htot : ((CaCtxFullAt L ctx st ar1 cs ⋆ BigRat.Slot (res + 16#64)) ⋆
            ((cell64 res w0 ⋆ cell64 (res + 8#64) w1 ⋆ region (res + 32#64) 112) ⋆ Eq mR))
            (mC.union (mRes.union mR)) := by framecalc using hSplit
        obtain ⟨mCB, mRest, hu, hd, hCB', hRest⟩ := sep_iff.mp htot
        obtain ⟨m3, mR', rfl, hd3, h3, hmr⟩ := sep_iff.mp hRest
        subst hmr
        have h3R := sep_iff.mpr ⟨m3, mR, rfl, hd3, h3, hR⟩
        exact ⟨ar1, w0, w1, har1, hExt1,
          sep_iff.mpr ⟨mCB, m3.union mR, hu, hd, hCB',
            fun _ => CaReadable.mono_mem memSub_union_right (hRx hx),
            fun _ => CaReadable.mono_mem memSub_union_right (hRy hy),
            by framecalc using h3R⟩⟩
  obtain ⟨ar1, w0, w1, har1, hExt1, hP⟩ := hPrep
  let QRes : Mem 64 → Prop :=
    if res = x then
      if res = y then fun m0 => qx = qy ∧ BigRat.AtRat st (res + 16#64) qx m0
      else BigRat.AtRat st (res + 16#64) qx
    else if res = y then BigRat.AtRat st (res + 16#64) qy
    else BigRat.Slot (res + 16#64)
  let QRest : Mem 64 → Prop := fun mRest =>
    (res ≠ x → CaReadable L st cs mRest x (.rat qx)) ∧
    (res ≠ y → CaReadable L st cs mRest y (.rat qy)) ∧
    (cell64 res w0 ⋆ cell64 (res + 8#64) w1 ⋆ region (res + 32#64) 112 ⋆ R) mRest
  have hP' : (CaCtxFullAt L ctx st ar1 cs ⋆ (QRes ⋆ QRest)) m := by
    rw [← sep_assoc]; exact hP
  obtain ⟨FP, hSpP, hMonoP, hArgsP, hReP⟩ := caCtxFullAt_split_pool_with_args (m := m) hP'
  obtain ⟨mPB, mRest0, hu0, hd0, hPB, hRest0⟩ := sep_iff.mp
    (by framecalc using hSpP : ((QRes ⋆ BiPool.At L.poolPtr st) ⋆ (FP st ⋆ QRest)) m)
  obtain ⟨mF, mRest1, rfl, hd1, hF, hRx1, hRy1, hCells1⟩ := sep_iff.mp hRest0
  have hRdToBr : ∀ (p : BitVec 64) (q : Rat),
      CaReadable L st cs mRest1 p (.rat q) → BigRatReads st (mF.union mRest1) (p + 16#64) q := by
    intro p q hRd
    rcases hRd with hr | ⟨aidx, hlt, hp, ha⟩ | ⟨_, _, _, _, _, _, _, _, hx, _⟩
    · obtain ⟨mS, hs, hbr⟩ := hr.2.2
      exact ⟨mS, memSub_trans hs memSub_union_right, hbr⟩
    · have harg := hArgsP mF hF aidx hlt
      have hxeq : cs.args[aidx]'hlt = .rat q :=
        Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans ha)
      rw [← hp, hxeq] at harg
      obtain ⟨mS, hs, hbr⟩ := harg.2.2
      exact ⟨mS, memSub_trans hs (memSub_union_left hd1), hbr⟩
    · cases hx
  refine ⟨ar1, w0, w1, FP, har1, hExt1, hMonoP, ?_, hReP⟩
  simp only [heq16]
  refine sep_iff.mpr ⟨mPB, mF.union mRest1, hu0, hd0, hPB,
    fun hnx => hRdToBr x qx (hRx1 fun h => hnx ((heq16 res x).mpr h)),
    fun hny => hRdToBr y qy (hRy1 fun h => hny ((heq16 res y).mpr h)), ?_⟩
  have h0 := sep_iff.mpr ⟨mF, mRest1, rfl, hd1, hF, hCells1⟩
  framecalc using h0

theorem ca_br_post_pack_rat {L : CaCtxLayout} {ctx res w0 w1 : BitVec 64}
    {st' : PoolState} {ar1 : ArenaState} {cs : CaCtxState} {qr : Rat}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m' : Mem 64}
    (hReP : ∀ (st1 : PoolState) (R' : Mem 64 → Prop) (m1 : Mem 64),
      (BiPool.At L.poolPtr st1 ⋆ FP st1 ⋆ R') m1 → (CaCtxFullAt L ctx st1 ar1 cs ⋆ R') m1)
    (hm' : (BiPool.At L.poolPtr st' ⋆ BigRat.AtRat st' (res + 16#64) qr ⋆
      FP st' ⋆ cell64 res w0 ⋆ cell64 (res + 8#64) w1 ⋆ region (res + 32#64) 112 ⋆ R) m') :
    let m1 := storeMem m' i64 res 0#64
    let m2 := storeMem m1 i64 (res + 8#64) 0#64
    storeOk m' i64 res ∧ storeOk m1 i64 (res + 8#64) ∧
    (CaCtxFullAt L ctx st' ar1 cs ⋆ CaFullAt st' res (.rat qr) ⋆ R) m2 := by
  dsimp only
  obtain ⟨h0, hm0⟩ := store_cell64 0#64 (by framecalc using hm' :
    (cell64 res w0 ⋆ (cell64 (res + 8#64) w1 ⋆ BiPool.At L.poolPtr st' ⋆
      BigRat.AtRat st' (res + 16#64) qr ⋆ FP st' ⋆ region (res + 32#64) 112 ⋆ R)) m')
  obtain ⟨h1, hm1⟩ := store_cell64 0#64 (by framecalc using hm0 :
    (cell64 (res + 8#64) w1 ⋆ (cell64 res 0#64 ⋆ BiPool.At L.poolPtr st' ⋆
      BigRat.AtRat st' (res + 16#64) qr ⋆ FP st' ⋆ region (res + 32#64) 112 ⋆ R))
    (storeMem m' i64 res 0#64))
  have hCtx := hReP st' (CaFullAt st' res (.rat qr) ⋆ R)
    (storeMem (storeMem m' i64 res 0#64) i64 (res + 8#64) 0#64)
    (by dsimp only [CaFullAt]; framecalc using hm1)
  exact ⟨h0, h1, by framecalc using hCtx⟩

theorem ca_br_post_pack_slot {L : CaCtxLayout} {ctx res w0 w1 : BitVec 64}
    {st' : PoolState} {ar1 : ArenaState} {cs : CaCtxState}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m' : Mem 64}
    (hReP : ∀ (st1 : PoolState) (R' : Mem 64 → Prop) (m1 : Mem 64),
      (BiPool.At L.poolPtr st1 ⋆ FP st1 ⋆ R') m1 → (CaCtxFullAt L ctx st1 ar1 cs ⋆ R') m1)
    (hm' : (BiPool.At L.poolPtr st' ⋆ BigRat.Slot (res + 16#64) ⋆
      FP st' ⋆ cell64 res w0 ⋆ cell64 (res + 8#64) w1 ⋆ region (res + 32#64) 112 ⋆ R) m') :
    let m1 := storeMem m' i64 res 0#64
    let m2 := storeMem m1 i64 (res + 8#64) 0#64
    storeOk m' i64 res ∧ storeOk m1 i64 (res + 8#64) ∧
    (CaCtxFullAt L ctx st' ar1 cs ⋆ CaFullSlot res ⋆ R) m2 := by
  dsimp only
  obtain ⟨h0, hm0⟩ := store_cell64 0#64 (by framecalc using hm' :
    (cell64 res w0 ⋆ (cell64 (res + 8#64) w1 ⋆ BiPool.At L.poolPtr st' ⋆
      BigRat.Slot (res + 16#64) ⋆ FP st' ⋆ region (res + 32#64) 112 ⋆ R)) m')
  obtain ⟨h1, hm1⟩ := store_cell64 0#64 (by framecalc using hm0 :
    (cell64 (res + 8#64) w1 ⋆ (cell64 res 0#64 ⋆ BiPool.At L.poolPtr st' ⋆
      BigRat.Slot (res + 16#64) ⋆ FP st' ⋆ region (res + 32#64) 112 ⋆ R))
    (storeMem m' i64 res 0#64))
  have hSl : (CaFullSlot res ⋆ (BiPool.At L.poolPtr st' ⋆ FP st' ⋆ R))
      (storeMem (storeMem m' i64 res 0#64) i64 (res + 8#64) 0#64) := by
    have hraw : ((cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
        region (res + 32#64) 112) ⋆ (BiPool.At L.poolPtr st' ⋆ FP st' ⋆ R))
        (storeMem (storeMem m' i64 res 0#64) i64 (res + 8#64) 0#64) := by framecalc using hm1
    exact sep_mono (P' := CaFullSlot res) (fun m0 h => by
      obtain ⟨mB, mRest, rfl, hd, ⟨q0, q1, hq⟩, hRest⟩ := sep_iff.mp
        (by framecalc using h : (BigRat.Slot (res + 16#64) ⋆
          (cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ region (res + 32#64) 112)) m0)
      rw [show res + 16#64 + 8#64 = res + 24#64 by rw [BitVec.add_assoc]; rfl] at hq
      have h0' := sep_iff.mpr ⟨mB, mRest, rfl, hd, hq, hRest⟩
      have ha : (array64 res [0#64, 0#64, q0, q1] ⋆ region (res + 32#64) 112) (mB.union mRest) := by
        simp only [array64]; framecalc using h0'
      have hr1 := sep_mono (P' := region res 32)
        (fun _ hx => array64_to_region (by simp) hx) ha
      have h144 : CaHdrSlot res (mB.union mRest) := by
        unfold CaHdrSlot
        have hme := region_merge_step (p := res) (a := 32) (b := 112) (R := emp)
          (m := mB.union mRest) (by decide) (by framecalc using hr1)
        framecalc using hme
      exact caHdrSlot_to_caFullSlot h144) hraw
  have hCtx := hReP st' (CaFullSlot res ⋆ R)
    (storeMem (storeMem m' i64 res 0#64) i64 (res + 8#64) 0#64) (by framecalc using hSl)
  exact ⟨h0, h1, by framecalc using hCtx⟩

/-! ## Private `qPoly` Evaluation, Special-Tag, & Joined-Field Helpers -/

theorem qPolyNormalise_idem_ops (p : FmpqPoly) :
    qPolyNormalise (qPolyNormalise p) = qPolyNormalise p := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    simp only [qPolyNormalise]
    cases h : qPolyNormalise rest with
    | nil =>
      by_cases ha : a = 0
      · simp [ha, qPolyNormalise]
      · simp [ha, qPolyNormalise]
    | cons b bs =>
      rw [h] at ih; unfold qPolyNormalise; rw [ih]

theorem evalQPolyC_norm_ops (p : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyNormalise p) z = evalQPolyC p z := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    simp only [qPolyNormalise]
    cases h : qPolyNormalise rest with
    | nil =>
      rw [h] at ih
      by_cases ha : a = 0
      · subst ha; simp only [↓reduceIte, evalQPolyC, CReal.ofRat_zero, ← ih]
        rcases z with ⟨zx, zy⟩; simp only [CComplex.cAdd, CComplex.cMul]; apply Prod.ext <;> grind
      · simp only [ha, ↓reduceIte, evalQPolyC, ← ih]
    | cons b bs =>
      rw [h] at ih; simp only [evalQPolyC, ← ih]

theorem evalQPolyC_addRaw (a b : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyAddRaw a b) z = CComplex.cAdd (evalQPolyC a z) (evalQPolyC b z) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp only [qPolyAddRaw, evalQPolyC, CComplex.cAdd]; apply Prod.ext <;> grind
    | cons y ys =>
      simp only [qPolyAddRaw, evalQPolyC, CComplex.cAdd]
      rcases evalQPolyC (y :: ys) z with ⟨rx, ry⟩; apply Prod.ext <;> grind
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [qPolyAddRaw, evalQPolyC, CComplex.cAdd]
      rcases evalQPolyC xs z with ⟨rx, ry⟩; rcases z with ⟨zx, zy⟩
      simp only [CComplex.cMul]; apply Prod.ext <;> grind
    | cons y ys =>
      simp only [qPolyAddRaw, evalQPolyC, ih ys, CReal.ofRat_add]
      rcases evalQPolyC xs z with ⟨ax, ay⟩; rcases evalQPolyC ys z with ⟨bx, by_⟩
      rcases z with ⟨zx, zy⟩
      simp only [CComplex.cAdd, CComplex.cMul]; apply Prod.ext <;> grind

theorem evalQPolyC_add (a b : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyAdd a b) z = CComplex.cAdd (evalQPolyC a z) (evalQPolyC b z) := by
  unfold qPolyAdd; rw [evalQPolyC_norm_ops, evalQPolyC_addRaw]

theorem evalQPolyC_subC (a b : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolySub a b) z = CComplex.cSub (evalQPolyC a z) (evalQPolyC b z) := by
  unfold qPolySub; rw [evalQPolyC_add]
  have hneg : evalQPolyC (qPolyNeg b) z = caCNeg (evalQPolyC b z) := by
    unfold qPolyNeg; rw [evalQPolyC_norm_ops]
    induction b with
    | nil => simp only [List.map_nil, evalQPolyC, caCNeg]; apply Prod.ext <;> grind
    | cons c cs ih =>
      simp only [List.map_cons, evalQPolyC, ih, caCNeg, CReal.ofRat_neg, CComplex.cAdd,
        CComplex.cMul]
      rcases z with ⟨zx, zy⟩; rcases evalQPolyC cs (zx, zy) with ⟨rx, ry⟩
      apply Prod.ext <;> grind
  rw [hneg]
  rcases evalQPolyC a z with ⟨ax, ay⟩; rcases evalQPolyC b z with ⟨bx, by_⟩
  simp only [caCNeg, CComplex.cAdd, CComplex.cSub]; apply Prod.ext <;> grind

theorem evalQPolyC_mulC (a b : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyMul a b) z = CComplex.cMul (evalQPolyC a z) (evalQPolyC b z) := by
  unfold qPolyMul; rw [evalQPolyC_norm_ops]
  have hscale : ∀ (c : Rat) (p : FmpqPoly),
      evalQPolyC (p.map fun x => c * x) z =
        CComplex.cMul (CReal.ofRat c, 0) (evalQPolyC p z) := by
    intro c p; induction p with
    | nil => simp only [List.map_nil, evalQPolyC, CComplex.cMul]; apply Prod.ext <;> grind
    | cons h t ih =>
      simp only [List.map_cons, evalQPolyC, ih, CReal.ofRat_mul]
      rcases z with ⟨zx, zy⟩; rcases evalQPolyC t (zx, zy) with ⟨rx, ry⟩
      simp only [CComplex.cAdd, CComplex.cMul]; apply Prod.ext <;> grind
  induction a with
  | nil =>
    simp only [qPolyMulRaw, evalQPolyC]
    rcases evalQPolyC b z with ⟨bx, by_⟩; simp only [CComplex.cMul]; apply Prod.ext <;> grind
  | cons x xs ih =>
    simp only [qPolyMulRaw, evalQPolyC_addRaw, hscale, evalQPolyC, CReal.ofRat_zero, ih]
    rcases z with ⟨zx, zy⟩; rcases evalQPolyC xs (zx, zy) with ⟨ax, ay⟩
    rcases evalQPolyC b (zx, zy) with ⟨bx, by_⟩
    simp only [CComplex.cAdd, CComplex.cMul]; apply Prod.ext <;> grind

theorem caInitAt_set_special {st : PoolState} {p : BitVec 64} {tag : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (CaInitAt st p ⋆ F) m) :
    storeOk m i64 (p + 8#64) ∧
    (CaFullAt st p (.special tag) ⋆ F) (storeMem m i64 (p + 8#64) (BitVec.ofNat 64 tag)) := by
  have hr0 := sep_mono (P' := CaFullAt st p (.rat 0)) (fun _ h => caInitAt_to_rat0 h) hm
  dsimp only [CaFullAt] at hr0
  obtain ⟨hok, hst⟩ := store_cell64 (BitVec.ofNat 64 tag) (by framecalc using hr0 :
    (cell64 (p + 8#64) 0#64 ⋆ (cell64 p 0#64 ⋆ BigRat.AtRat st (p + 16#64) 0 ⋆
      region (p + 32#64) 112 ⋆ F)) m)
  refine ⟨hok, ?_⟩
  have h128 : ((cell64 p 0#64 ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 tag) ⋆
      region (p + 16#64) 128) ⋆ F) (storeMem m i64 (p + 8#64) (BitVec.ofNat 64 tag)) := by
    have hbr := sep_mono (P' := region (p + 16#64) 16)
      (fun m0 ⟨w0, w1, hq, _, _⟩ => by
        rw [show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hq
        have ha : array64 (p + 16#64) [w0, w1] m0 := by simp only [array64]; framecalc using hq
        exact array64_to_region (by simp) ha)
      (by framecalc using hst :
        (BigRat.AtRat st (p + 16#64) 0 ⋆ _) (storeMem m i64 (p + 8#64) (BitVec.ofNat 64 tag)))
    have hreg := sep_mono (P' := region (p + 16#64) 128)
      (fun m0 h => by
        have hme := region_merge_step (p := p + 16#64) (a := 16) (b := 112) (R := emp)
          (m := m0) (by decide) (by framecalc using h)
        framecalc using hme)
      (by framecalc using hbr : ((region (p + 16#64) 16 ⋆ region (p + 32#64) 112) ⋆ _)
        (storeMem m i64 (p + 8#64) (BitVec.ofNat 64 tag)))
    framecalc using hreg
  exact sep_mono (P' := CaFullAt st p (.special tag)) (fun _ h => ⟨0#64, h⟩) h128

theorem caInitAt_set_field_nf {st : PoolState} {p : BitVec 64} {fi : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (CaInitAt st p ⋆ F) m) :
    storeOk m i64 p ∧
    (cell64 p (BitVec.ofNat 64 fi) ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.Slot (p + 16#64) ⋆
     FmpqPolySlot (p + 32#64) ⋆ region (p + 64#64) 80 ⋆ F)
      (storeMem m i64 p (BitVec.ofNat 64 fi)) := by
  have h1 := sep_mono (P' := cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.Slot (p + 16#64) ⋆
      FmpqPolySlot (p + 32#64) ⋆ region (p + 64#64) 80)
    (fun _ h => caInitAt_to_nf_parts h) hm
  obtain ⟨hok, hst⟩ := store_cell64 (BitVec.ofNat 64 fi) (by framecalc using h1 :
    (cell64 p 0#64 ⋆ (cell64 (p + 8#64) 0#64 ⋆ BigRat.Slot (p + 16#64) ⋆
      FmpqPolySlot (p + 32#64) ⋆ region (p + 64#64) 80 ⋆ F)) m)
  exact ⟨hok, by framecalc using hst⟩

theorem caInitAt_set_field_mq {st : PoolState} {p : BitVec 64} {fi : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (CaInitAt st p ⋆ F) m) :
    storeOk m i64 p ∧
    (cell64 p (BitVec.ofNat 64 fi) ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.Slot (p + 16#64) ⋆
     region (p + 32#64) 32 ⋆ FmpzMpolyQSlot (p + 64#64) ⋆ F)
      (storeMem m i64 p (BitVec.ofNat 64 fi)) := by
  have h1 := sep_mono (P' := cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.Slot (p + 16#64) ⋆
      region (p + 32#64) 32 ⋆ FmpzMpolyQSlot (p + 64#64))
    (fun _ h => caInitAt_to_mpolyQ_parts h) hm
  obtain ⟨hok, hst⟩ := store_cell64 (BitVec.ofNat 64 fi) (by framecalc using h1 :
    (cell64 p 0#64 ⋆ (cell64 (p + 8#64) 0#64 ⋆ BigRat.Slot (p + 16#64) ⋆
      region (p + 32#64) 32 ⋆ FmpzMpolyQSlot (p + 64#64) ⋆ F)) m)
  exact ⟨hok, by framecalc using hst⟩

theorem caFullAt_nf_reads {st : PoolState} {p : BitVec 64} {fi : Nat} {P : FmpqPoly}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (CaFullAt st p (.nf fi P) ⋆ F) m) :
    FmpqPolyReads st m (p + 32#64) P := by
  dsimp only [CaFullAt] at hm
  obtain ⟨mP, mRest, rfl, hd, hP, _⟩ := sep_iff.mp
    (by framecalc using hm : (FmpqPolyAt st (p + 32#64) P ⋆ _) m)
  exact ⟨mP, memSub_union_left hd, hP⟩

theorem caFullAt_mq_reads {st : PoolState} {p : BitVec 64} {fi : Nat}
    {num den : FmpzMpoly} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullAt st p (.mpolyQ fi num den) ⋆ F) m) :
    FmpzMpolyQReads st m (p + 64#64) ⟨num, den⟩ := by
  dsimp only [CaFullAt] at hm
  obtain ⟨mQ, mRest, rfl, hdQ, ⟨hCan, hPair⟩, _⟩ := sep_iff.mp
    (by framecalc using hm : (FmpzMpolyQAt st (p + 64#64) ⟨num, den⟩ ⋆ _) m)
  obtain ⟨mN, mD, rfl, hdND, hN, hD⟩ := sep_iff.mp hPair
  exact ⟨hCan, ⟨mN, memSub_trans (memSub_union_left hdND) (memSub_union_left hdQ), hN⟩,
    ⟨mD, memSub_trans memSub_union_right (memSub_union_left hdQ), hD⟩⟩

theorem ca_elem_of_nf_field {cs : CaCtxState} {x : CaElemRef} {fi e0 : Nat}
    {nfMod : FmpqPoly} (hxwf : CaElemWf cs x) (hns : ∀ tag, x ≠ .special tag)
    (hfi : caElemFieldIdx x = fi) (hget : cs.fields[fi]? = some (.nf e0 nfMod))
    (h0 : cs.fields[0]? = some .qq) :
    ∃ P : FmpqPoly, x = .nf fi P := by
  cases x with
  | rat _ => simp only [caElemFieldIdx] at hfi; subst hfi; rw [h0] at hget; cases hget
  | nf f P => simp only [caElemFieldIdx] at hfi; subst hfi; exact ⟨P, rfl⟩
  | mpolyQ f _ _ =>
    simp only [caElemFieldIdx] at hfi; subst hfi
    obtain ⟨_, _, _, _, _, hmp, _⟩ := hxwf; rw [hget] at hmp; cases hmp
  | special tag => exact absurd rfl (hns tag)

theorem ca_elem_of_mpoly_field {cs : CaCtxState} {x : CaElemRef} {fi : Nat}
    {es : List Nat} {ideal : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly}
    (hxwf : CaElemWf cs x) (hns : ∀ tag, x ≠ .special tag)
    (hfi : caElemFieldIdx x = fi) (hget : cs.fields[fi]? = some (.mpoly es ideal iv sc vp))
    (h0 : cs.fields[0]? = some .qq) :
    ∃ num den : FmpzMpoly, x = .mpolyQ fi num den := by
  cases x with
  | rat _ => simp only [caElemFieldIdx] at hfi; subst hfi; rw [h0] at hget; cases hget
  | nf f _ =>
    simp only [caElemFieldIdx] at hfi; subst hfi
    obtain ⟨_, ⟨_, _, hnf⟩, _⟩ := hxwf; rw [hget] at hnf; cases hnf
  | mpolyQ f num den => simp only [caElemFieldIdx] at hfi; subst hfi; exact ⟨num, den, rfl⟩
  | special tag => exact absurd rfl (hns tag)

private def caAddsubJoinedInv (L : CaCtxLayout) (ctx res fslot lx ly out : BitVec 64)
    (st : PoolState) (ar : ArenaState) (cs cs1 : CaCtxState)
    (xv yv : CaElemRef) (fi : Nat) (isSub : BitVec 64) (R : Mem 64 → Prop)
    (ok : Val i64) (ml : Mem 64) : Prop :=
  (ok = 0#64 ∨ ok = 1#64) ∧
  ∃ (st' : PoolState) (ar' : ArenaState) (outE : CaElemRef),
    CaStep st st' ar ar' cs cs1 ∧
    (ok = 1#64 →
      CaElemWf cs1 outE ∧
      (caFieldScale cs (caElemFieldIdx xv) = 1 → caFieldScale cs (caElemFieldIdx yv) = 1 →
        caFieldScale cs1 (caElemFieldIdx outE) = 1) ∧
      (CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
        ∀ zx zy, caDen cs.toRef xv = some zx → caDen cs.toRef yv = some zy →
          caDen cs1.toRef outE =
            some ((if isSub ≠ 0#64 then CComplex.cSub else CComplex.cAdd) zx zy)) ∧
      (CaCtxFullAt L ctx st' ar' cs1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
        CaFullSlot lx ⋆ CaFullSlot ly ⋆ CaFullAt st' out outE ⋆ CaFullSlot res ⋆ R) ml) ∧
    (ok = 0#64 →
      (CaCtxFullAt L ctx st' ar' cs1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
        CaFullSlot lx ⋆ CaFullSlot ly ⋆ CaFullSlot out ⋆ CaFullSlot res ⋆ R) ml)

theorem ca_binop_nf_pre_pack {L : CaCtxLayout} {fslot lx ly out res : BitVec 64}
    {st : PoolState} {ar : ArenaState} {fi : Nat} {Px Py : FmpqPoly}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FP st ⋆
      (cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st lx (.nf fi Px) ⋆ CaFullAt st ly (.nf fi Py) ⋆
       cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆
       FmpqPolySlot (out + 32#64) ⋆ region (out + 64#64) 80 ⋆ CaFullSlot res ⋆ R)) m) :
    (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆
     (if out + 32#64 = lx + 32#64 then FmpqPolyAt st (out + 32#64) Px
      else FmpqPolySlot (out + 32#64)) ⋆
     (fun mR => (out + 32#64 ≠ lx + 32#64 → FmpqPolyReads st mR (lx + 32#64) Px) ∧
       FmpqPolyReads st mR (ly + 32#64) Py ∧
       (FP st ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st lx (.nf fi Px) ⋆
        CaFullAt st ly (.nf fi Py) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
        BigRat.Slot (out + 16#64) ⋆ region (out + 64#64) 80 ⋆ CaFullSlot res ⋆ R) mR)) m := by
  have hne : out + 32#64 ≠ lx + 32#64 := fun heq => by
    have h0 : out = lx := by have := congrArg (· - 32#64) heq; simpa using this
    subst h0
    have hSl : (CaFullAt st out (.nf fi Px) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆
        (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FP st ⋆
         cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st ly (.nf fi Py) ⋆
         cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆ FmpqPolySlot (out + 32#64) ⋆
         region (out + 64#64) 80 ⋆ CaFullSlot res ⋆ R)) m := by framecalc using hm
    obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp
      (by framecalc using hSl :
        (CaFullAt st out (.nf fi Px) ⋆ (cell64 out (BitVec.ofNat 64 fi) ⋆ _)) m)
    obtain ⟨mC, _, hu, _, hC, _⟩ := sep_iff.mp h2
    have hp1 : out ∈ m1 := caFullAt_head_mem h1
    have hp2 : out ∈ m2 := by
      rw [← hu, union_eq, mem_union_iff]; left
      have hreg := cell64_to_region hC
      obtain ⟨bs, hlen, hbs⟩ := hreg
      rw [hbs, mem_At_iff]; exact ⟨0, by omega, by simp⟩
    exact (eq_empty_iff_forall_not_mem.mp hd out)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hp2⟩)
  simp only [hne, ↓reduceIte]
  obtain ⟨mA, mR, rfl, hd, hA, hR⟩ := sep_iff.mp
    (by framecalc using hm :
      ((CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FmpqPolySlot (out + 32#64)) ⋆
       (FP st ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st lx (.nf fi Px) ⋆
        CaFullAt st ly (.nf fi Py) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
        BigRat.Slot (out + 16#64) ⋆ region (out + 64#64) 80 ⋆ CaFullSlot res ⋆ R)) m)
  exact sep_iff.mpr ⟨mA, mR, rfl, hd, hA,
    fun _ => caFullAt_nf_reads (fi := fi)
      (F := FP st ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st ly (.nf fi Py) ⋆
        cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆
        region (out + 64#64) 80 ⋆ CaFullSlot res ⋆ R) (by framecalc using hR),
    caFullAt_nf_reads (fi := fi)
      (F := FP st ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st lx (.nf fi Px) ⋆
        cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆
        region (out + 64#64) 80 ⋆ CaFullSlot res ⋆ R) (by framecalc using hR), hR⟩

theorem ca_binop_mq_pre_pack {L : CaCtxLayout} {fslot lx ly out res : BitVec 64}
    {st : PoolState} {ar : ArenaState} {fi : Nat}
    {Nx Dx Ny Dy : FmpzMpoly} {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FP st ⋆
      (cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st lx (.mpolyQ fi Nx Dx) ⋆
       CaFullAt st ly (.mpolyQ fi Ny Dy) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆
       cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
       FmpzMpolyQSlot (out + 64#64) ⋆ CaFullSlot res ⋆ R)) m) :
    (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FmpzMpolyQSlot (out + 64#64) ⋆
     (fun mR => FmpzMpolyQReads st mR (lx + 64#64) ⟨Nx, Dx⟩ ∧
       FmpzMpolyQReads st mR (ly + 64#64) ⟨Ny, Dy⟩ ∧
       (FP st ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st lx (.mpolyQ fi Nx Dx) ⋆
        CaFullAt st ly (.mpolyQ fi Ny Dy) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆
        cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
        CaFullSlot res ⋆ R) mR)) m := by
  obtain ⟨mA, mR, rfl, hd, hA, hR⟩ := sep_iff.mp
    (by framecalc using hm :
      ((CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FmpzMpolyQSlot (out + 64#64)) ⋆
       (FP st ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st lx (.mpolyQ fi Nx Dx) ⋆
        CaFullAt st ly (.mpolyQ fi Ny Dy) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆
        cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
        CaFullSlot res ⋆ R)) m)
  exact sep_iff.mpr ⟨mA, mR, rfl, hd, hA,
    caFullAt_mq_reads (by framecalc using hR),
    caFullAt_mq_reads (by framecalc using hR), hR⟩

private theorem ca_binop_drop_lx_ly {st : PoolState} {lx ly : BitVec 64} {lxE lyE : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullAt st lx lxE ⋆ CaFullAt st ly lyE ⋆ F) m) :
    (CaFullSlot lx ⋆ CaFullSlot ly ⋆ F) m := by
  have h1 := sep_mono (P' := CaFullSlot lx) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using hm : (CaFullAt st lx lxE ⋆ (CaFullAt st ly lyE ⋆ F)) m)
  have h2 := sep_mono (P' := CaFullSlot ly) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using h1 : (CaFullAt st ly lyE ⋆ (CaFullSlot lx ⋆ F)) m)
  framecalc using h2

theorem ca_fullSlot_to_unaryPre_out {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {res out : BitVec 64} {outE : CaElemRef} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullSlot res ⋆ CaFullAt st out outE ⋆ F) m) :
    CaUnaryPre L st cs res out outE (CaFullAt st out outE ⋆ F) m := by
  have hne : res ≠ out := caFullAt_ne_caFullSlot (m := m) (by framecalc using hm)
  obtain ⟨mR, mOF, rfl, hd, hR, hOF⟩ := sep_iff.mp
    (by framecalc using hm : (CaFullSlot res ⋆ (CaFullAt st out outE ⋆ F)) m)
  unfold CaUnaryPre; simp only [hne, ↓reduceIte]
  exact sep_iff.mpr ⟨mR, mOF, rfl, hd, hR, fun _ => Or.inl (caFullAt_to_caReads hOF), hOF⟩

theorem ca_binop_nf_oom_core {L : CaCtxLayout} {ctx res fslot lx ly out : BitVec 64}
    {st1 st2 : PoolState} {ar5 ar6 : ArenaState} {cs1 : CaCtxState} {fi : Nat} {Px Py : FmpqPoly}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hPoly : CaPolyStep st1 st2 ar5 ar6)
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' a' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' a' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' a' cs1 ⋆ R') m')
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar6 ⋆ FmpqPolySlot (out + 32#64) ⋆
      (FP st1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st1 lx (.nf fi Px) ⋆
       CaFullAt st1 ly (.nf fi Py) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
       BigRat.Slot (out + 16#64) ⋆ region (out + 64#64) 80 ⋆ CaFullSlot res ⋆ R)) m) :
    (CaCtxFullAt L ctx st2 ar6 cs1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
      CaFullSlot lx ⋆ CaFullSlot ly ⋆ CaFullSlot out ⋆ CaFullSlot res ⋆ R) m := by
  have hFp := sep_mono (P' := FP st2) (fun _ h => hMonoP st1 st2 _ hPoly.2.1 h)
    (by framecalc using hm : (FP st1 ⋆ _) m)
  have hSlXY := ca_binop_drop_lx_ly (by framecalc using hFp :
    (CaFullAt st1 lx (.nf fi Px) ⋆ CaFullAt st1 ly (.nf fi Py) ⋆ _) m)
  have hSlOut := sep_mono (P' := CaFullSlot out) (fun _ h => ca_nf_slot_to_fullSlot h)
    (by framecalc using hSlXY :
      ((cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆
        FmpqPolySlot (out + 32#64) ⋆ region (out + 64#64) 80) ⋆ _) m)
  have hCtx := hReP st2 ar6 (cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullSlot lx ⋆ CaFullSlot ly ⋆
    CaFullSlot out ⋆ CaFullSlot res ⋆ R) m (by framecalc using hSlOut)
  framecalc using hCtx

theorem ca_binop_mq_oom_core {L : CaCtxLayout} {ctx res fslot lx ly out : BitVec 64}
    {st1 st2 : PoolState} {ar5 ar6 : ArenaState} {cs1 : CaCtxState} {fi : Nat}
    {Nx Dx Ny Dy : FmpzMpoly} {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hPoly : CaPolyStep st1 st2 ar5 ar6)
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' a' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' a' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' a' cs1 ⋆ R') m')
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar6 ⋆ FmpzMpolyQSlot (out + 64#64) ⋆
      (FP st1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st1 lx (.mpolyQ fi Nx Dx) ⋆
       CaFullAt st1 ly (.mpolyQ fi Ny Dy) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆
       cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
       CaFullSlot res ⋆ R)) m) :
    (CaCtxFullAt L ctx st2 ar6 cs1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
      CaFullSlot lx ⋆ CaFullSlot ly ⋆ CaFullSlot out ⋆ CaFullSlot res ⋆ R) m := by
  have hFp := sep_mono (P' := FP st2) (fun _ h => hMonoP st1 st2 _ hPoly.2.1 h)
    (by framecalc using hm : (FP st1 ⋆ _) m)
  have hSlXY := ca_binop_drop_lx_ly (by framecalc using hFp :
    (CaFullAt st1 lx (.mpolyQ fi Nx Dx) ⋆ CaFullAt st1 ly (.mpolyQ fi Ny Dy) ⋆ _) m)
  have hSlOut := sep_mono (P' := CaFullSlot out) (fun _ h => ca_mq_slot_to_fullSlot h)
    (by framecalc using hSlXY :
      ((cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆
        region (out + 32#64) 32 ⋆ FmpzMpolyQSlot (out + 64#64)) ⋆ _) m)
  have hCtx := hReP st2 ar6 (cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullSlot lx ⋆ CaFullSlot ly ⋆
    CaFullSlot out ⋆ CaFullSlot res ⋆ R) m (by framecalc using hSlOut)
  framecalc using hCtx

theorem ca_binop_nf_ok_core {L : CaCtxLayout} {ctx res fslot lx ly out : BitVec 64}
    {st1 st2 : PoolState} {ar5 ar6 : ArenaState} {cs1 : CaCtxState} {fi : Nat}
    {Px Py Pout : FmpqPoly} {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hPoly : CaPolyStep st1 st2 ar5 ar6)
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' a' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' a' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' a' cs1 ⋆ R') m')
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar6 ⋆
      FmpqPolyAt st2 (out + 32#64) Pout ⋆
      (FP st1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st1 lx (.nf fi Px) ⋆
       CaFullAt st1 ly (.nf fi Py) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
       BigRat.Slot (out + 16#64) ⋆ region (out + 64#64) 80 ⋆ CaFullSlot res ⋆ R)) m) :
    (CaCtxFullAt L ctx st2 ar6 cs1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
      CaFullSlot lx ⋆ CaFullSlot ly ⋆ CaFullAt st2 out (.nf fi Pout) ⋆ CaFullSlot res ⋆ R) m := by
  have hFp := sep_mono (P' := FP st2) (fun _ h => hMonoP st1 st2 _ hPoly.2.1 h)
    (by framecalc using hm : (FP st1 ⋆ _) m)
  have hSlXY := ca_binop_drop_lx_ly (by framecalc using hFp :
    (CaFullAt st1 lx (.nf fi Px) ⋆ CaFullAt st1 ly (.nf fi Py) ⋆ _) m)
  have hCtx := hReP st2 ar6 (cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullSlot lx ⋆ CaFullSlot ly ⋆
    CaFullAt st2 out (.nf fi Pout) ⋆ CaFullSlot res ⋆ R) m
    (by dsimp only [CaFullAt]; framecalc using hSlXY)
  framecalc using hCtx

theorem ca_binop_mq_ok_core {L : CaCtxLayout} {ctx res fslot lx ly out : BitVec 64}
    {st1 st2 : PoolState} {ar5 ar6 : ArenaState} {cs1 : CaCtxState} {fi : Nat}
    {Nx Dx Ny Dy : FmpzMpoly} {resQ : FmpzMpolyQ}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hPoly : CaPolyStep st1 st2 ar5 ar6)
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' a' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' a' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' a' cs1 ⋆ R') m')
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar6 ⋆
      FmpzMpolyQAt st2 (out + 64#64) resQ ⋆
      (FP st1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st1 lx (.mpolyQ fi Nx Dx) ⋆
       CaFullAt st1 ly (.mpolyQ fi Ny Dy) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆
       cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
       CaFullSlot res ⋆ R)) m) :
    mpolyQIsCanonical resQ ∧ mpolyExpsU32 resQ.num.terms ∧ mpolyExpsU32 resQ.den.terms ∧
    (CaCtxFullAt L ctx st2 ar6 cs1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
      CaFullSlot lx ⋆ CaFullSlot ly ⋆ CaFullAt st2 out (.mpolyQ fi resQ.num resQ.den) ⋆
      CaFullSlot res ⋆ R) m := by
  obtain ⟨mQ0, _, _, _, ⟨hCanQ, hPairQ⟩, _⟩ := sep_iff.mp
    (by framecalc using hm : (FmpzMpolyQAt st2 (out + 64#64) resQ ⋆ _) m)
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hU32N, _⟩, ⟨_, _, _, _, _, _, hU32D, _⟩⟩ :=
    sep_iff.mp hPairQ
  have hFp := sep_mono (P' := FP st2) (fun _ h => hMonoP st1 st2 _ hPoly.2.1 h)
    (by framecalc using hm : (FP st1 ⋆ _) m)
  have hSlXY := ca_binop_drop_lx_ly (by framecalc using hFp :
    (CaFullAt st1 lx (.mpolyQ fi Nx Dx) ⋆ CaFullAt st1 ly (.mpolyQ fi Ny Dy) ⋆ _) m)
  have hCtx := hReP st2 ar6 (cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullSlot lx ⋆ CaFullSlot ly ⋆
    CaFullAt st2 out (.mpolyQ fi resQ.num resQ.den) ⋆ CaFullSlot res ⋆ R) m
    (by dsimp only [CaFullAt]; framecalc using hSlXY)
  exact ⟨hCanQ, hU32N, hU32D, by framecalc using hCtx⟩

private theorem caAddsubJoinedInv_of_nf {L : CaCtxLayout} {ctx res fslot lx ly out : BitVec 64}
    {st st1 st2 : PoolState} {ar ar5 ar6 : ArenaState} {cs cs1 : CaCtxState}
    {xv yv : CaElemRef} {fi e0 : Nat} {nfMod Px Py : FmpqPoly} {isSub : BitVec 64}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hStep15 : CaStep st st1 ar ar5 cs cs1) (hPoly : CaPolyStep st1 st2 ar5 ar6)
    (hfiLt : fi < cs1.fields.length) (hfiGet : cs1.fields[fi]? = some (.nf e0 nfMod))
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' a' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' a' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' a' cs1 ⋆ R') m')
    (hDenX : CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
      ∀ zx, caDen cs.toRef xv = some zx → caDen cs1.toRef (.nf fi Px) = some zx)
    (hDenY : CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
      ∀ zy, caDen cs.toRef yv = some zy → caDen cs1.toRef (.nf fi Py) = some zy)
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar6 ⋆
      FmpqPolyAt st2 (out + 32#64) (if isSub ≠ 0#64 then qPolySub Px Py else qPolyAdd Px Py) ⋆
      (FP st1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st1 lx (.nf fi Px) ⋆
       CaFullAt st1 ly (.nf fi Py) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
       BigRat.Slot (out + 16#64) ⋆ region (out + 64#64) 80 ⋆ CaFullSlot res ⋆ R)) m) :
    caAddsubJoinedInv L ctx res fslot lx ly out st ar cs cs1 xv yv fi isSub R 1#64 m := by
  let Pout : FmpqPoly := if isSub ≠ 0#64 then qPolySub Px Py else qPolyAdd Px Py
  refine ⟨Or.inr rfl, st2, ar6, .nf fi Pout,
    CaStep.trans hStep15 ⟨hPoly.1, hPoly.2.1, hPoly.2.2.1, hPoly.2.2.2,
      CaCtxState.Extends.refl cs1, id, id⟩, fun _ => ?_, fun h => absurd h (by decide)⟩
  refine ⟨⟨hfiLt, ⟨e0, nfMod, hfiGet⟩,
      by dsimp only [Pout]; split <;> exact (qPolyNormalise_idem_ops _).symm⟩,
    fun _ _ => by simp only [caFieldScale, caElemFieldIdx, hfiGet, Option.map_some,
      CaFieldEntry.scale, Option.getD_some],
    fun hcomp zx zy hzx hzy => ?_, ca_binop_nf_ok_core hPoly hMonoP hReP hm⟩
  have hdx := hDenX hcomp zx hzx; have hdy := hDenY hcomp zy hzy
  simp only [caDen, CaCtxState.toRef, List.getElem?_map, hfiGet, Option.map_some] at hdx hdy ⊢
  cases hdx; cases hdy; congr 1; dsimp only [Pout]; split
  · exact evalQPolyC_subC Px Py _
  · exact evalQPolyC_add Px Py _

private theorem caAddsubJoinedInv_of_nf_oom {L : CaCtxLayout} {ctx res fslot lx ly out : BitVec 64}
    {st st1 st2 : PoolState} {ar ar5 ar6 : ArenaState} {cs cs1 : CaCtxState}
    {xv yv : CaElemRef} {fi : Nat} {Px Py : FmpqPoly} {isSub : BitVec 64}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hStep15 : CaStep st st1 ar ar5 cs cs1) (hPoly : CaPolyStep st1 st2 ar5 ar6)
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' a' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' a' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' a' cs1 ⋆ R') m')
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar6 ⋆ FmpqPolySlot (out + 32#64) ⋆
      (FP st1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st1 lx (.nf fi Px) ⋆
       CaFullAt st1 ly (.nf fi Py) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
       BigRat.Slot (out + 16#64) ⋆ region (out + 64#64) 80 ⋆ CaFullSlot res ⋆ R)) m) :
    caAddsubJoinedInv L ctx res fslot lx ly out st ar cs cs1 xv yv fi isSub R 0#64 m :=
  ⟨Or.inl rfl, st2, ar6, .rat 0, CaStep.trans hStep15 ⟨hPoly.1, hPoly.2.1, hPoly.2.2.1, hPoly.2.2.2,
    CaCtxState.Extends.refl cs1, id, id⟩, fun h => absurd h (by decide),
    fun _ => ca_binop_nf_oom_core hPoly hMonoP hReP hm⟩

private theorem caAddsubJoinedInv_of_mq {L : CaCtxLayout} {ctx res fslot lx ly out : BitVec 64}
    {st st1 st2 : PoolState} {ar ar5 ar6 : ArenaState} {cs cs1 : CaCtxState}
    {xv yv : CaElemRef} {fi : Nat} {es : List Nat} {ideal : List FmpzMpoly} {iv : Bool}
    {sc : Int} {vp : FmpzPoly} {Nx Dx Ny Dy : FmpzMpoly} {resQ : FmpzMpolyQ} {isSub : BitVec 64}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hStep15 : CaStep st st1 ar ar5 cs cs1) (hPoly : CaPolyStep st1 st2 ar5 ar6)
    (hfiGet : cs1.fields[fi]? = some (.mpoly es ideal iv sc vp))
    (hfScale : caFieldScale cs (caElemFieldIdx xv) = 1 →
      caFieldScale cs (caElemFieldIdx yv) = 1 → (CaFieldEntry.mpoly es ideal iv sc vp).scale = 1)
    (hnvR : resQ.num.nvars = es.length)
    (hevR : ∀ v, evalMpolyC Dx v ≠ (0, 0) → evalMpolyC Dy v ≠ (0, 0) →
      evalMpolyC resQ.den v ≠ (0, 0) ∧
      caComplexDiv (evalMpolyC resQ.num v) (evalMpolyC resQ.den v) =
        (if isSub ≠ 0#64 then CComplex.cSub else CComplex.cAdd)
          (caComplexDiv (evalMpolyC Nx v) (evalMpolyC Dx v))
          (caComplexDiv (evalMpolyC Ny v) (evalMpolyC Dy v)))
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' a' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' a' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' a' cs1 ⋆ R') m')
    (hDenX : CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
      ∀ zx, caDen cs.toRef xv = some zx → caDen cs1.toRef (.mpolyQ fi Nx Dx) = some zx)
    (hDenY : CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
      ∀ zy, caDen cs.toRef yv = some zy → caDen cs1.toRef (.mpolyQ fi Ny Dy) = some zy)
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar6 ⋆
      FmpzMpolyQAt st2 (out + 64#64) resQ ⋆
      (FP st1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st1 lx (.mpolyQ fi Nx Dx) ⋆
       CaFullAt st1 ly (.mpolyQ fi Ny Dy) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆
       cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
       CaFullSlot res ⋆ R)) m) :
    caAddsubJoinedInv L ctx res fslot lx ly out st ar cs cs1 xv yv fi isSub R 1#64 m := by
  obtain ⟨hCanQ, hU32N, hU32D, hCtx⟩ := ca_binop_mq_ok_core hPoly hMonoP hReP hm
  refine ⟨Or.inr rfl, st2, ar6, .mpolyQ fi resQ.num resQ.den,
    CaStep.trans hStep15 ⟨hPoly.1, hPoly.2.1, hPoly.2.2.1, hPoly.2.2.2,
      CaCtxState.Extends.refl cs1, id, id⟩, fun _ => ?_, fun h => absurd h (by decide)⟩
  refine ⟨⟨es, ideal, iv, sc, vp, hfiGet, hnvR, hCanQ.1.symm.trans hnvR, hCanQ, hU32N, hU32D⟩,
    fun hsx hsy => by
      simp only [caFieldScale, caElemFieldIdx, hfiGet, Option.map_some, hfScale hsx hsy,
        Option.getD_some], fun hcomp zx zy hzx hzy => ?_, hCtx⟩
  have hdx := hDenX hcomp zx hzx; have hdy := hDenY hcomp zy hzy
  simp only [caDen, CaCtxState.toRef, List.getElem?_map, hfiGet, Option.map_some] at hdx hdy ⊢
  split at hdx
  · cases hdx
  · split at hdy
    · cases hdy
    · rename_i hdXne hdYne; obtain ⟨hdRne, heqR⟩ := hevR _ hdXne hdYne
      simp only [hdRne, ↓reduceIte, heqR, Option.some.inj hdx, Option.some.inj hdy]

private theorem caAddsubJoinedInv_of_mq_oom {L : CaCtxLayout} {ctx res fslot lx ly out : BitVec 64}
    {st st1 st2 : PoolState} {ar ar5 ar6 : ArenaState} {cs cs1 : CaCtxState}
    {xv yv : CaElemRef} {fi : Nat} {Nx Dx Ny Dy : FmpzMpoly} {isSub : BitVec 64}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hStep15 : CaStep st st1 ar ar5 cs cs1) (hPoly : CaPolyStep st1 st2 ar5 ar6)
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' a' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' a' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' a' cs1 ⋆ R') m')
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar6 ⋆ FmpzMpolyQSlot (out + 64#64) ⋆
      (FP st1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st1 lx (.mpolyQ fi Nx Dx) ⋆
       CaFullAt st1 ly (.mpolyQ fi Ny Dy) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆
       cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
       CaFullSlot res ⋆ R)) m) :
    caAddsubJoinedInv L ctx res fslot lx ly out st ar cs cs1 xv yv fi isSub R 0#64 m :=
  ⟨Or.inl rfl, st2, ar6, .rat 0, CaStep.trans hStep15 ⟨hPoly.1, hPoly.2.1, hPoly.2.2.1, hPoly.2.2.2,
    CaCtxState.Extends.refl cs1, id, id⟩, fun h => absurd h (by decide),
    fun _ => ca_binop_mq_oom_core hPoly hMonoP hReP hm⟩

theorem caIsPole_mono_ctx {L : CaCtxLayout} {cs cs1 : CaCtxState} {x : CaElemRef}
    (hwf : cs.Wf L) (hExt : cs.Extends cs1) (hp : CaIsPole cs x) : CaIsPole cs1 x := by
  cases x with
  | special _ => trivial
  | rat _ | nf _ _ => exact hp
  | mpolyQ fi num den =>
    obtain ⟨f, hf, hnum, hden⟩ := hp
    have hlt : fi < cs.fields.length := by
      apply Classical.byContradiction; intro h
      rw [List.getElem?_eq_none (by omega)] at hf; cases hf
    have hf1 : cs1.fields[fi]? = some f := (hExt.2.2.2.2.1 fi hlt).trans hf
    have htoRef := caFieldEntry_toRef_mono hExt (hwf.2.2.2.2.2.2.1 f (List.mem_of_getElem? hf))
    exact ⟨f, hf1, by rw [htoRef]; exact hnum, by rw [htoRef]; exact hden⟩

theorem caComplexDiv_zero_num (d : CComplex) : caComplexDiv (0, 0) d = (0, 0) := by
  unfold caComplexDiv; rcases caComplexInv d with ⟨a, b⟩
  simp only [CComplex.cMul]; apply Prod.ext <;> grind

theorem ca_binop_lift_sem {L : CaCtxLayout} {cs cs1 : CaCtxState}
    {xv yv lxE lyE : CaElemRef} {fi : Nat} (hwf0 : cs.Wf L) (hCsExt : cs.Extends cs1)
    (hfxNat : (BitVec.ofNat 64 (caElemFieldIdx xv)).toNat = caElemFieldIdx xv)
    (hfyNat : (BitVec.ofNat 64 (caElemFieldIdx yv)).toNat = caElemFieldIdx yv)
    (hfiNat : (BitVec.ofNat 64 fi).toNat = fi)
    (hfCompat : CaFieldCompatible cs (BitVec.ofNat 64 (caElemFieldIdx xv)).toNat
        (BitVec.ofNat 64 (caElemFieldIdx yv)).toNat →
      CaFieldCompatible cs1 (BitVec.ofNat 64 (caElemFieldIdx xv)).toNat fi ∧
      CaFieldCompatible cs1 (BitVec.ofNat 64 (caElemFieldIdx yv)).toNat fi)
    (hSemLx : CaFieldCompatible cs1 (caElemFieldIdx xv) (BitVec.ofNat 64 fi).toNat →
      (∀ z, caDen cs1.toRef xv = some z →
        caDen cs1.toRef lxE = some z ∧ caElemFieldIdx lxE = (BitVec.ofNat 64 fi).toNat) ∧
      (CaIsPole cs1 xv → CaIsPole cs1 lxE))
    (hSemLy : CaFieldCompatible cs1 (caElemFieldIdx yv) (BitVec.ofNat 64 fi).toNat →
      (∀ z, caDen cs1.toRef yv = some z →
        caDen cs1.toRef lyE = some z ∧ caElemFieldIdx lyE = (BitVec.ofNat 64 fi).toNat) ∧
      (CaIsPole cs1 yv → CaIsPole cs1 lyE)) :
    (CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
      ∀ zx, caDen cs.toRef xv = some zx → caDen cs1.toRef lxE = some zx) ∧
    (CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
      ∀ zy, caDen cs.toRef yv = some zy → caDen cs1.toRef lyE = some zy) ∧
    (CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
      CaIsPole cs yv → CaIsPole cs1 lyE) := by
  refine ⟨fun hcomp zx hzx => ?_, fun hcomp zy hzy => ?_, fun hcomp hpy => ?_⟩
  · have hcp := hfCompat (by rw [hfxNat, hfyNat]; exact hcomp); rw [hfxNat] at hcp
    exact ((hSemLx (by rw [hfiNat]; exact hcp.1)).1 zx (caDen_mono_ctx hwf0 hCsExt hzx)).1
  · have hcp := hfCompat (by rw [hfxNat, hfyNat]; exact hcomp); rw [hfyNat] at hcp
    exact ((hSemLy (by rw [hfiNat]; exact hcp.2)).1 zy (caDen_mono_ctx hwf0 hCsExt hzy)).1
  · have hcp := hfCompat (by rw [hfxNat, hfyNat]; exact hcomp); rw [hfyNat] at hcp
    exact (hSemLy (by rw [hfiNat]; exact hcp.2)).2 (caIsPole_mono_ctx hwf0 hCsExt hpy)

theorem ca_unp4_ready {L : CaCtxLayout} {ctx fslot lx ly out res x y : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xv yv : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfNe : fslot ≠ 0#64) (hlxNe : lx ≠ 0#64) (hlyNe : ly ≠ 0#64) (houtNe : out ≠ 0#64)
    (hCtx : (CaCtxFullAt L ctx st ar cs ⋆ (caOptReg fslot 8 ⋆ caOptReg lx 144 ⋆
      caOptReg ly 144 ⋆ caOptReg out 144 ⋆ CaBinPre L st cs res x y xv yv R)) m) :
    ∃ wf0 : BitVec 64,
      (CaCtxFullAt L ctx st ar cs ⋆ cell64 fslot wf0 ⋆ CaFullSlot lx ⋆
       CaFullSlot ly ⋆ CaFullSlot out ⋆ CaBinPre L st cs res x y xv yv R) m := by
  unfold caOptReg at hCtx
  simp only [hfNe, hlxNe, hlyNe, houtNe, ↓reduceIte] at hCtx
  have h1 := sep_mono (P' := CaFullSlot lx) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using hCtx : (region lx 144 ⋆ _) m)
  have h2 := sep_mono (P' := CaFullSlot ly) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using h1 : (region ly 144 ⋆ _) m)
  have h3 := sep_mono (P' := CaFullSlot out) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using h2 : (region out 144 ⋆ _) m)
  obtain ⟨mF0, mRestF, huF, hdF, hRegF, hRestF⟩ := sep_iff.mp
    (by framecalc using h3 : (region fslot 8 ⋆ _) m)
  obtain ⟨wf0, hwf0c⟩ := region8_to_cell64 hRegF
  have h0 := sep_iff.mpr ⟨mF0, mRestF, huF, hdF, hwf0c, hRestF⟩
  exact ⟨wf0, by framecalc using h0⟩

theorem ca_binop_retire_copy {L : CaCtxLayout} {ctx fslot lx ly out wf : BitVec 64}
    {st st' : PoolState} {ar ar' ar1 : ArenaState} {cs cs' : CaCtxState}
    {outR : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hStep : CaStep st st' ar ar' cs cs') (har1 : ArenaState.Wf ar1)
    (hE1 : ar'.Extends ar1)
    (hm : (CaCtxFullAt L ctx st' ar1 cs' ⋆ CaFullAt st' out outR ⋆
      cell64 fslot wf ⋆ CaFullSlot lx ⋆ CaFullSlot ly ⋆ R) m) :
    ∃ ar2 : ArenaState, CaStep st st' ar ar2 cs cs' ∧
      (CaCtxFullAt L ctx st' ar2 cs' ⋆ R) m := by
  have hOutSl := sep_mono (P' := CaFullSlot out) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using hm : (CaFullAt st' out outR ⋆ _) m)
  obtain ⟨ar2, har2, hE2, hC2⟩ := caCtxFullAt_retire_cell_3slots (m := m) (R := R) har1
    (by framecalc using hOutSl)
  exact ⟨ar2, CaStep.trans hStep ⟨hStep.1, PoolState.Extends.refl st', har2,
    ArenaState.Extends.trans hE1 hE2, CaCtxState.Extends.refl cs', id, id⟩, hC2⟩

theorem ca_binop_retire_oom {L : CaCtxLayout} {ctx fslot lx ly out res wf : BitVec 64}
    {st st' : PoolState} {ar ar' : ArenaState} {cs cs' : CaCtxState}
    {R : Mem 64 → Prop} {m : Mem 64} (hStep : CaStep st st' ar ar' cs cs')
    (hm : (CaCtxFullAt L ctx st' ar' cs' ⋆ cell64 fslot wf ⋆ CaFullSlot lx ⋆
      CaFullSlot ly ⋆ CaFullSlot out ⋆ CaFullSlot res ⋆ R) m) :
    ∃ ar2 : ArenaState, CaStep st st' ar ar2 cs cs' ∧
      (CaCtxFullAt L ctx st' ar2 cs' ⋆ CaFullSlot res ⋆ R) m := by
  obtain ⟨ar2, har2, hE2, hC2⟩ := caCtxFullAt_retire_cell_3slots (m := m)
    (R := CaFullSlot res ⋆ R) hStep.2.2.1 (by framecalc using hm)
  exact ⟨ar2, CaStep.trans hStep ⟨hStep.1, PoolState.Extends.refl st', har2, hE2,
    CaCtxState.Extends.refl cs', id, id⟩, by framecalc using hC2⟩

theorem ca_binop_retire_ly_oom {L : CaCtxLayout} {ctx fslot lx ly out res x y wf :
      BitVec 64}
    {st st2 st3 : PoolState} {ar ar7 : ArenaState} {cs cs1 : CaCtxState}
    {xv yv lxE : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hStep : CaStep st st3 ar ar7 cs cs1)
    (hm : (CaCtxFullAt L ctx st3 ar7 cs1 ⋆ CaFullSlot ly ⋆
      (CaBinPre L st2 cs1 res x y xv yv R ⋆ cell64 fslot wf ⋆ CaFullAt st2 lx lxE ⋆
        CaFullSlot out)) m) :
    ∃ ar8 : ArenaState, CaStep st st3 ar ar8 cs cs1 ∧
      (CaCtxFullAt L ctx st3 ar8 cs1 ⋆ CaFullSlot res ⋆ R) m := by
  have hB := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caBinPre_to_slot h)
    (by framecalc using hm : (CaBinPre L st2 cs1 res x y xv yv R ⋆ _) m)
  have hLx := sep_mono (P' := CaFullSlot lx) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using hB : (CaFullAt st2 lx lxE ⋆ _) m)
  exact ca_binop_retire_oom hStep (by framecalc using hLx)

theorem ca_binop_retire_lx_oom {L : CaCtxLayout} {ctx fslot lx ly out res x y wf :
      BitVec 64}
    {st st1 st2 : PoolState} {ar ar6 : ArenaState} {cs cs1 : CaCtxState}
    {xv yv : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hStep : CaStep st st2 ar ar6 cs cs1)
    (hm : (CaCtxFullAt L ctx st2 ar6 cs1 ⋆ CaFullSlot lx ⋆
      (CaBinPre L st1 cs1 res x y xv yv R ⋆ cell64 fslot wf ⋆ CaFullSlot ly ⋆ CaFullSlot out)) m) :
    ∃ ar7 : ArenaState, CaStep st st2 ar ar7 cs cs1 ∧
      (CaCtxFullAt L ctx st2 ar7 cs1 ⋆ CaFullSlot res ⋆ R) m := by
  have hB := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caBinPre_to_slot h)
    (by framecalc using hm : (CaBinPre L st1 cs1 res x y xv yv R ⋆ _) m)
  exact ca_binop_retire_oom hStep (by framecalc using hB)

theorem ca_binop_retire_join_oom {L : CaCtxLayout} {ctx fslot lx ly out res x y wf :
      BitVec 64}
    {st st1 : PoolState} {ar ar5 : ArenaState} {cs cs1 : CaCtxState}
    {xv yv : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hStep : CaStep st st1 ar ar5 cs cs1)
    (hm : (CaCtxFullAt L ctx st1 ar5 cs1 ⋆ cell64 fslot wf ⋆ CaFullSlot lx ⋆ CaFullSlot ly ⋆
      CaFullSlot out ⋆ CaBinPre L st cs res x y xv yv R) m) :
    ∃ ar6 : ArenaState, CaStep st st1 ar ar6 cs cs1 ∧
      (CaCtxFullAt L ctx st1 ar6 cs1 ⋆ CaFullSlot res ⋆ R) m := by
  have hB := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caBinPre_to_slot h)
    (by framecalc using hm : (CaBinPre L st cs res x y xv yv R ⋆ _) m)
  exact ca_binop_retire_oom hStep (by framecalc using hB)

theorem ca_binop_prep_fkind {L : CaCtxLayout} {ctx out : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs1 : CaCtxState} {fi : Nat} {f : CaFieldEntry}
    {F : Mem 64 → Prop} {m8 : Mem 64} (hfiLt : fi < cs1.fields.length)
    (hfiGet : cs1.fields[fi]? = some f)
    (hm8 : (CaInitAt st out ⋆ CaCtxFullAt L ctx st ar cs1 ⋆ F) m8) :
    let m9 := storeMem m8 i64 out (BitVec.ofNat 64 fi)
    storeOk m8 i64 out ∧
    loadVal m9 i64 (ctx + 48#64) = some L.fieldsPtr ∧
    loadVal m9 i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) = some (caFieldKindBv f) ∧
    loadVal m9 i64 ctx = some L.polyPtr ∧
    (cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆
      FmpqPolySlot (out + 32#64) ⋆ region (out + 64#64) 80 ⋆
      CaCtxFullAt L ctx st ar cs1 ⋆ F) m9 ∧
    (cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆
      region (out + 32#64) 32 ⋆ FmpzMpolyQSlot (out + 64#64) ⋆
      CaCtxFullAt L ctx st ar cs1 ⋆ F) m9 := by
  obtain ⟨hokF, hstNf⟩ := caInitAt_set_field_nf (fi := fi)
    (by framecalc using hm8 : (CaInitAt st out ⋆ (CaCtxFullAt L ctx st ar cs1 ⋆ F)) m8)
  obtain ⟨_, hstMq⟩ := caInitAt_set_field_mq (fi := fi)
    (by framecalc using hm8 : (CaInitAt st out ⋆ (CaCtxFullAt L ctx st ar cs1 ⋆ F)) m8)
  let m9 := storeMem m8 i64 out (BitVec.ofNat 64 fi)
  have hfeq : cs1.fields[fi]'hfiLt = f :=
    Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hfiGet)
  refine ⟨hokF, caCtxFullAt_load_fields (by framecalc using hstNf), ?_,
    caCtxFullAt_load_poly (by framecalc using hstNf), by framecalc using hstNf,
    by framecalc using hstMq⟩
  have h0 := caCtxFullAt_load_field_kind (m := storeMem m8 i64 out (BitVec.ofNat 64 fi)) (fi := fi)
    hfiLt (by framecalc using hstNf)
  rw [bv64_mul_nat_ofNat 96 fi]; simpa [hfeq] using h0

private def caBrJoinInv (L : CaCtxLayout) (res w0 w1 : BitVec 64) (st : PoolState) (qr : Rat)
    (FP : PoolState → Mem 64 → Prop) (R : Mem 64 → Prop) (ok : Val i64) (ml : Mem 64) : Prop :=
  (ok = 0#64 ∨ ok = 1#64) ∧ ∃ st1 : PoolState, CaPoolStep st st1 ∧
  (ok = 1#64 → (BiPool.At L.poolPtr st1 ⋆ BigRat.AtRat st1 (res + 16#64) qr ⋆
    FP st1 ⋆ cell64 res w0 ⋆ cell64 (res + 8#64) w1 ⋆ region (res + 32#64) 112 ⋆ R) ml) ∧
  (ok = 0#64 → (BiPool.At L.poolPtr st1 ⋆ BigRat.Slot (res + 16#64) ⋆
    FP st1 ⋆ cell64 res w0 ⋆ cell64 (res + 8#64) w1 ⋆ region (res + 32#64) 112 ⋆ R) ml)

private theorem ca_br_inv_ok {L : CaCtxLayout} {res w0 w1 : BitVec 64} {st st1 : PoolState}
    {qr : Rat} {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hPool1 : CaPoolStep st st1) (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hm1 : (BiPool.At L.poolPtr st1 ⋆ BigRat.AtRat st1 (res + 16#64) qr ⋆
      (FP st ⋆ cell64 res w0 ⋆ cell64 (res + 8#64) w1 ⋆ region (res + 32#64) 112 ⋆ R)) m1) :
    caBrJoinInv L res w0 w1 st qr FP R 1#64 m1 := by
  have hm1' := sep_mono (P' := FP st1) (fun _ h => hMonoP st st1 _ hPool1.2 h)
    (by framecalc using hm1 : (FP st ⋆ _) m1)
  exact ⟨Or.inr rfl, st1, hPool1, fun _ => by framecalc using hm1', fun h => absurd h (by decide)⟩

private theorem ca_br_inv_oom {L : CaCtxLayout} {res w0 w1 : BitVec 64} {st st1 : PoolState}
    {qr : Rat} {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hPool1 : CaPoolStep st st1) (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hm1 : (BiPool.At L.poolPtr st1 ⋆ BigRat.Slot (res + 16#64) ⋆
      (FP st ⋆ cell64 res w0 ⋆ cell64 (res + 8#64) w1 ⋆ region (res + 32#64) 112 ⋆ R)) m1) :
    caBrJoinInv L res w0 w1 st qr FP R 0#64 m1 := by
  have hm1' := sep_mono (P' := FP st1) (fun _ h => hMonoP st st1 _ hPool1.2 h)
    (by framecalc using hm1 : (FP st ⋆ _) m1)
  exact ⟨Or.inl rfl, st1, hPool1, fun h => absurd h (by decide), fun _ => by framecalc using hm1'⟩

private theorem ca_addsub_den_zero_r {cs : CaCtxState} (isSub : BitVec 64) {zx zy : CComplex}
    (hzy : caDen cs.toRef (.rat 0) = some zy) :
    (if isSub ≠ 0#64 then CComplex.cSub else CComplex.cAdd) zx zy = zx := by
  simp only [caDen] at hzy; cases hzy; rcases zx with ⟨ax, ay⟩
  split <;> simp only [CComplex.cSub, CComplex.cAdd, CReal.ofRat_zero] <;> apply Prod.ext <;> grind

private theorem ca_addsub_den_zero_l {cs : CaCtxState} (isSub : BitVec 64) {zx zy : CComplex}
    (hzx : caDen cs.toRef (.rat 0) = some zx) :
    (if isSub ≠ 0#64 then CComplex.cSub else CComplex.cAdd) zx zy =
      if isSub ≠ 0#64 then caCNeg zy else zy := by
  simp only [caDen] at hzx; cases hzx; rcases zy with ⟨bx, by_⟩
  split <;> simp only [caCNeg, CComplex.cSub, CComplex.cAdd, CReal.ofRat_zero] <;>
    apply Prod.ext <;> grind

private theorem ca_addsub_den_rat (isSub : BitVec 64) (qx qy : Rat) :
    (CReal.ofRat (if isSub ≠ 0#64 then qx - qy else qx + qy), (0 : CReal)) =
      (if isSub ≠ 0#64 then CComplex.cSub else CComplex.cAdd)
        (CReal.ofRat qx, 0) (CReal.ofRat qy, 0) := by
  split
  · rw [CReal.ofRat_sub]; simp only [CComplex.cSub]; apply Prod.ext <;> grind
  · rw [CReal.ofRat_add]; simp only [CComplex.cAdd]; apply Prod.ext <;> grind

theorem ca_binop_prep_lift_lx {L : CaCtxLayout} {ctx fslot lx ly out res x y : BitVec 64}
    {st st1 : PoolState} {ar5 : ArenaState} {cs cs1 : CaCtxState} {xv yv : CaElemRef}
    {fi : Nat} {f : CaFieldEntry} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hSt : st.Extends st1) (hCs : cs.Extends cs1) (hfiGet : cs1.fields[fi]? = some f)
    (hm5 : (CaCtxFullAt L ctx st1 ar5 cs1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
      (CaFullSlot lx ⋆ CaFullSlot ly ⋆ CaFullSlot out ⋆ CaBinPre L st cs res x y xv yv R)) m5) :
    cs1.Wf L ∧ fi < cs1.fields.length ∧ (BitVec.ofNat 64 fi).toNat = fi ∧
    loadVal m5 i64 fslot = some (BitVec.ofNat 64 fi) ∧
    (CaCtxFullAt L ctx st1 ar5 cs1 ⋆ CaUnaryPre L st1 cs1 lx x xv
      (CaBinPre L st1 cs1 res x y xv yv R ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
        CaFullSlot ly ⋆ CaFullSlot out)) m5 := by
  have hwf1 : cs1.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm5 : (CaCtxFullAt L ctx st1 ar5 cs1 ⋆ _) m5)).1
  have hfiLt : fi < cs1.fields.length := by
    apply Classical.byContradiction; intro h
    rw [List.getElem?_eq_none (by omega)] at hfiGet; cases hfiGet
  have hfiNat : (BitVec.ofNat 64 fi).toNat = fi := by
    have := hwf1.2.2.1; have := hwf1.1.2.2.2.2.2.2.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hB5 := sep_mono (P' := CaBinPre L st1 cs1 res x y xv yv R)
    (fun _ h => caBinPre_mono hSt hCs h)
    (by framecalc using hm5 : (CaBinPre L st cs res x y xv yv R ⋆ _) m5)
  have hU1 := sep_mono
    (P' := CaCtxFullAt L ctx st1 ar5 cs1 ⋆
      CaUnaryPre L st1 cs1 lx x xv (CaBinPre L st1 cs1 res x y xv yv R))
    (fun _ h => caBinPre_with_slot_to_unary_x h)
    (by framecalc using hB5 :
      ((CaCtxFullAt L ctx st1 ar5 cs1 ⋆ CaFullSlot lx ⋆ CaBinPre L st1 cs1 res x y xv yv R) ⋆
        (cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullSlot ly ⋆ CaFullSlot out)) m5)
  have hU2 := sep_mono
    (P' := CaUnaryPre L st1 cs1 lx x xv
      ((cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullSlot ly ⋆ CaFullSlot out) ⋆
        CaBinPre L st1 cs1 res x y xv yv R))
    (fun _ h => caUnaryPre_frame_right h)
    (by framecalc using hU1 :
      (((cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullSlot ly ⋆ CaFullSlot out) ⋆
        CaUnaryPre L st1 cs1 lx x xv (CaBinPre L st1 cs1 res x y xv yv R)) ⋆ _) m5)
  have hEq : ((cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullSlot ly ⋆ CaFullSlot out) ⋆
      CaBinPre L st1 cs1 res x y xv yv R) =
      (CaBinPre L st1 cs1 res x y xv yv R ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
        CaFullSlot ly ⋆ CaFullSlot out) := by
    funext m0; exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  rw [hEq] at hU2
  exact ⟨hwf1, hfiLt, hfiNat, loadVal_cell64 (by framecalc using hm5), by framecalc using hU2⟩

theorem ca_binop_prep_lift_ly {L : CaCtxLayout} {ctx fslot lx ly out res x y : BitVec 64}
    {st1 st2 : PoolState} {ar6 : ArenaState} {cs1 : CaCtxState} {xv yv lxE : CaElemRef}
    {fi : Nat} {R : Mem 64 → Prop} {m6 : Mem 64} (hSt : st1.Extends st2)
    (hm6 : (CaCtxFullAt L ctx st2 ar6 cs1 ⋆ CaFullAt st2 lx lxE ⋆
      (CaBinPre L st1 cs1 res x y xv yv R ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
        CaFullSlot ly ⋆ CaFullSlot out)) m6) :
    (CaCtxFullAt L ctx st2 ar6 cs1 ⋆ CaUnaryPre L st2 cs1 ly y yv
      (CaBinPre L st2 cs1 res x y xv yv R ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
        CaFullAt st2 lx lxE ⋆ CaFullSlot out)) m6 := by
  have hB6 := sep_mono (P' := CaBinPre L st2 cs1 res x y xv yv R)
    (fun _ h => caBinPre_mono hSt (CaCtxState.Extends.refl cs1) h)
    (by framecalc using hm6 : (CaBinPre L st1 cs1 res x y xv yv R ⋆ _) m6)
  have hU1 := sep_mono
    (P' := CaCtxFullAt L ctx st2 ar6 cs1 ⋆
      CaUnaryPre L st2 cs1 ly y yv (CaBinPre L st2 cs1 res x y xv yv R))
    (fun _ h => caBinPre_with_slot_to_unary_y h)
    (by framecalc using hB6 :
      ((CaCtxFullAt L ctx st2 ar6 cs1 ⋆ CaFullSlot ly ⋆ CaBinPre L st2 cs1 res x y xv yv R) ⋆
        (cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st2 lx lxE ⋆ CaFullSlot out)) m6)
  have hU2 := sep_mono
    (P' := CaUnaryPre L st2 cs1 ly y yv
      ((cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st2 lx lxE ⋆ CaFullSlot out) ⋆
        CaBinPre L st2 cs1 res x y xv yv R))
    (fun _ h => caUnaryPre_frame_right h)
    (by framecalc using hU1 :
      (((cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st2 lx lxE ⋆ CaFullSlot out) ⋆
        CaUnaryPre L st2 cs1 ly y yv (CaBinPre L st2 cs1 res x y xv yv R)) ⋆ _) m6)
  have hEq : ((cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st2 lx lxE ⋆ CaFullSlot out) ⋆
      CaBinPre L st2 cs1 res x y xv yv R) =
      (CaBinPre L st2 cs1 res x y xv yv R ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
        CaFullAt st2 lx lxE ⋆ CaFullSlot out) := by
    funext m0; exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  rw [hEq] at hU2; framecalc using hU2

theorem ca_binop_prep_out_init {L : CaCtxLayout} {ctx fslot lx ly out res x y wf :
      BitVec 64}
    {st2 st3 : PoolState} {ar7 : ArenaState} {cs1 : CaCtxState} {xv yv lxE lyE : CaElemRef}
    {R : Mem 64 → Prop} {m7 : Mem 64} (har7 : ar7.Wf) (hSt23 : st2.Extends st3)
    (hm7 : (CaCtxFullAt L ctx st3 ar7 cs1 ⋆ CaFullAt st3 ly lyE ⋆
      (CaBinPre L st2 cs1 res x y xv yv R ⋆ cell64 fslot wf ⋆ CaFullAt st2 lx lxE ⋆
        CaFullSlot out)) m7) :
    ∃ ar8 : ArenaState, ar8.Wf ∧ ar7.Extends ar8 ∧
      (CaHdrSlot out ⋆ CaCtxFullAt L ctx st3 ar8 cs1 ⋆ cell64 fslot wf ⋆
        CaFullAt st3 lx lxE ⋆ CaFullAt st3 ly lyE ⋆ CaFullSlot res ⋆ R) m7 := by
  have hB7 := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caBinPre_to_slot h)
    (by framecalc using hm7 : (CaBinPre L st2 cs1 res x y xv yv R ⋆ _) m7)
  have hLx3 := sep_mono (P' := CaFullAt st3 lx lxE) (fun _ h => CaFullAt.mono hSt23 h)
    (by framecalc using hB7 : (CaFullAt st2 lx lxE ⋆ _) m7)
  obtain ⟨ar8, har8, hE8, hOutH⟩ := caCtxFullAt_retire_slot har7
    (by framecalc using hLx3 : (CaCtxFullAt L ctx st3 ar7 cs1 ⋆ CaFullSlot out ⋆
      (cell64 fslot wf ⋆ CaFullAt st3 lx lxE ⋆ CaFullAt st3 ly lyE ⋆ CaFullSlot res ⋆ R)) m7)
  exact ⟨ar8, har8, hE8, by framecalc using hOutH⟩

theorem ca_binop_prep_copy_out {L : CaCtxLayout} {ctx fslot lx ly out res wf : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {outR : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st out outR ⋆
      cell64 fslot wf ⋆ CaFullSlot lx ⋆ CaFullSlot ly ⋆ CaFullSlot res ⋆ R) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs res out outR
      (CaFullAt st out outR ⋆ (cell64 fslot wf ⋆ CaFullSlot lx ⋆ CaFullSlot ly ⋆ R))) m := by
  have h := sep_mono (P' := CaUnaryPre L st cs res out outR
      (CaFullAt st out outR ⋆ (cell64 fslot wf ⋆ CaFullSlot lx ⋆ CaFullSlot ly ⋆ R)))
    (fun _ hx => ca_fullSlot_to_unaryPre_out hx)
    (by framecalc using hm : ((CaFullSlot res ⋆ CaFullAt st out outR ⋆ _) ⋆ _) m)
  framecalc using h

theorem ca_binop_spec_nonneg {cs : CaCtxState} {x : CaElemRef}
    (hxwf : CaElemWf cs x) (h0 : caElemSpecBv x = 0#64) : ∀ tag, x ≠ .special tag := fun tag h => by
  subst h; simp only [caElemSpecBv] at h0
  have := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxwf.2, show (0#64).toNat = 0 from rfl] at this
  have := hxwf.1; omega

theorem ca_binop_oom4_retire {L : CaCtxLayout} {ctx fslot lx ly out res x y : BitVec 64}
    {st : PoolState} {ar ar4 : ArenaState} {cs : CaCtxState} {xv yv : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64} (hst : st.Wf) (har4 : ar4.Wf) (hE14 : ar.Extends ar4)
    (hCtx4 : (CaCtxFullAt L ctx st ar4 cs ⋆ (caOptReg fslot 8 ⋆ caOptReg lx 144 ⋆
      caOptReg ly 144 ⋆ caOptReg out 144 ⋆ CaBinPre L st cs res x y xv yv R)) m) :
    ∃ ar5 : ArenaState, CaStep st st ar ar5 cs cs ∧
      (CaCtxFullAt L ctx st ar5 cs ⋆ CaFullSlot res ⋆ R) m := by
  obtain ⟨ar5, har5, hE5, hC5⟩ := caCtxFullAt_retire_opt4 (m := m)
    (n1 := 8) (n2 := 144) (n3 := 144) (n4 := 144) har4
    (by decide) (by decide) (by decide) (by decide) (by framecalc using hCtx4)
  have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caBinPre_to_slot h)
    (by framecalc using hC5 : (CaBinPre L st cs res x y xv yv R ⋆ _) m)
  exact ⟨ar5, ⟨hst, PoolState.Extends.refl st, har5, ArenaState.Extends.trans hE14 hE5,
    CaCtxState.Extends.refl cs, id, id⟩, by framecalc using hSl⟩

theorem ca_binop_not_special {x y z : CaElemRef}
    (hx : ∀ t, x ≠ .special t) (hy : ∀ t, y ≠ .special t) :
    ((∃ t, x = .special t) ∨ (∃ t, y = .special t)) → ∃ t, z = .special t :=
  fun h => h.elim (fun ⟨t, ht⟩ => absurd ht (hx t)) (fun ⟨t, ht⟩ => absurd ht (hy t))

theorem ca_binop_not_special_rat_r {x z : CaElemRef} {q : Rat} (hx : ∀ t, x ≠ .special t) :
    ((∃ t, x = .special t) ∨ (∃ t, CaElemRef.rat q = .special t)) → ∃ t, z = .special t :=
  fun h => h.elim (fun ⟨t, ht⟩ => absurd ht (hx t)) (fun ⟨_, ht⟩ => by cases ht)

theorem ca_binop_not_special_rat_l {y z : CaElemRef} {q : Rat} (hy : ∀ t, y ≠ .special t) :
    ((∃ t, CaElemRef.rat q = .special t) ∨ (∃ t, y = .special t)) → ∃ t, z = .special t :=
  fun h => h.elim (fun ⟨_, ht⟩ => by cases ht) (fun ⟨t, ht⟩ => absurd ht (hy t))

theorem ca_binop_not_special_rat2 {z : CaElemRef} {qx qy : Rat} :
    ((∃ t, CaElemRef.rat qx = .special t) ∨ (∃ t, CaElemRef.rat qy = .special t)) →
      ∃ t, z = .special t :=
  fun h => h.elim (fun ⟨_, ht⟩ => by cases ht) (fun ⟨_, ht⟩ => by cases ht)

theorem ca_binop_spec_exists {x : CaElemRef} (hne : caElemSpecBv x ≠ 0#64) :
    ∃ t, x = .special t := by
  cases x with
  | special t => exact ⟨t, rfl⟩
  | rat _ | nf _ _ | mpolyQ _ _ _ => exact absurd rfl hne

/-! ## 15. `ca_addsub_wp` -/

theorem ca_addsub_wp (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomSpec)
    (hNeg : Γ.Has "ca_neg" caNegFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hJoin : Γ.Has "ca_field_join" caFieldJoinFullSpec)
    (hLift : Γ.Has "ca_lift_to_field" caLiftToFieldFullSpec)
    (hQpAdd : Γ.Has "fmpq_poly_add" CaDeps.fmpqPolyAddSpec)
    (hQpSub : Γ.Has "fmpq_poly_sub" CaDeps.fmpqPolySubSpec)
    (hMqAdd : Γ.Has "fmpz_mpoly_q_add" CaDeps.fmpzMpolyQAddSpec)
    (hMqSub : Γ.Has "fmpz_mpoly_q_sub" CaDeps.fmpzMpolyQSubSpec)
    (hRed : Γ.Has "ca_reduce_in_field" caReduceInFieldFullSpec) :
    ∀ xs m Q X, caAddsubFullSpec xs m Q X → Func.wp Γ ca_addsub.body xs m Q X := by
  rintro ⟨ctx, res, x, y, isSub, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xv, yv, R, hst, har, hxwf, hywf, hm, hQ⟩
  have hwf0 : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hrx : CaReads st m x xv := caBinPre_reads_x (F := emp) (by framecalc using hm)
  have hry : CaReads st m y yv := caBinPre_reads_y (F := emp) (by framecalc using hm)
  dsimp only [Func.wp, ca_addsub, ca_addsub_body]
  refine wp_join_group
    (fun _ m0 => m0 = m ∧ ((∃ t, xv = .special t) ∨ (∃ t, yv = .special t)))
    (fun _ _ m0 ⟨hm0, hsp⟩ => by
      subst m0
      have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caBinPre_to_slot h)
        (by framecalc using hm : (CaBinPre L st cs res x y xv yv R ⋆ _) m)
      obtain ⟨ar1, har1, hExt1, hmH⟩ := caCtxFullAt_retire_slot har
        (by framecalc using hSl : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot res ⋆ R) m)
      refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
      refine ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ R, hst, by framecalc using hmH, fun m1 hm1 => ?_⟩
      dsimp only; obtain ⟨hokS, hstS⟩ := caInitAt_set_special (tag := 1) hm1
      wp_unfold; refine ⟨hokS, ?_⟩
      have hStep1 : CaStep st st ar ar1 cs cs :=
        ⟨hst, PoolState.Extends.refl st, har1, hExt1, CaCtxState.Extends.refl cs, id, id⟩
      exact (hQ 1#64 st ar1 cs (.special 1) _ (Or.inr rfl) hStep1).1 rfl ⟨by decide, by decide⟩
        (fun _ _ => caFieldScale_zeroA hwf0)
        (fun _ _ _ hzx hzy => by rcases hsp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [caDen] at hzx hzy)
        (fun _ => ⟨1, rfl⟩) (by framecalc using hstS)) ?_
  intro Js hJs
  wp_unfold; refine ⟨caElemSpecBv xv, caReads_load_special hrx, ?_⟩
  fbranch hSpX hNoSpX
  · exact hJs () m ⟨rfl, Or.inl (ca_binop_spec_exists hSpX)⟩
  · have hnsX := ca_binop_spec_nonneg hxwf hNoSpX
    refine ⟨caElemSpecBv yv, caReads_load_special hry, ?_⟩
    fbranch hSpY hNoSpY
    · exact hJs () m ⟨rfl, Or.inr (ca_binop_spec_exists hSpY)⟩
    · have hnsY := ca_binop_spec_nonneg hywf hNoSpY
      clear Js hJs hNoSpX hNoSpY
      refine wp_join_group
        (fun _ m0 => m0 = m ∧ ¬(BitVec.ofNat 64 (caElemFieldIdx xv) = 0#64 ∧
          BitVec.ofNat 64 (caElemFieldIdx yv) = 0#64))
        (fun _ _ m0 ⟨hm0, hNotBothQ⟩ => by
          subst m0
          refine wp_join_group (fun _ m1 => m1 = m) (fun _ _ m1 hm1 => by
            subst m1
            refine wp_join_group (fun _ m2 => m2 = m) (fun _ _ m2 hm2 => by
              subst m2
              obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (m := m)
                (R := CaBinPre L st cs res x y xv yv R) (by framecalc using hm)
              wp_unfold; refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
                L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
              refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
              refine ⟨ar, FA ⋆ CaBinPre L st cs res x y xv yv R, har, by framecalc using hSpA,
                fun fslot mA1 hA1 => ?_⟩
              obtain ⟨ar1, har1, hE1, hmA1⟩ := ca_alloc_to_opt (al := 8) har (by decide) hA1
              refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
              refine ⟨ar1, caOptReg fslot 8 ⋆ FA ⋆ CaBinPre L st cs res x y xv yv R, har1,
                by framecalc using hmA1, fun lx mA2 hA2 => ?_⟩
              obtain ⟨ar2, har2, hE2, hmA2⟩ := ca_alloc_to_opt (al := 144) har1 (by decide) hA2
              refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
              refine ⟨ar2, caOptReg lx 144 ⋆ caOptReg fslot 8 ⋆ FA ⋆
                CaBinPre L st cs res x y xv yv R, har2, by framecalc using hmA2,
                fun ly mA3 hA3 => ?_⟩
              obtain ⟨ar3, har3, hE3, hmA3⟩ := ca_alloc_to_opt (al := 144) har2 (by decide) hA3
              refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
              refine ⟨ar3, caOptReg ly 144 ⋆ caOptReg lx 144 ⋆ caOptReg fslot 8 ⋆ FA ⋆
                CaBinPre L st cs res x y xv yv R, har3, by framecalc using hmA3,
                fun out mA4 hA4 => ?_⟩
              obtain ⟨ar4, har4, hE4, hmA4⟩ := ca_alloc_to_opt (al := 144) har3 (by decide) hA4
              have hE14 : ar.Extends ar4 := ArenaState.Extends.trans hE1
                (ArenaState.Extends.trans hE2 (ArenaState.Extends.trans hE3 hE4))
              have hCtx4 := hReA ar4 (caOptReg fslot 8 ⋆ caOptReg lx 144 ⋆ caOptReg ly 144 ⋆
                caOptReg out 144 ⋆ CaBinPre L st cs res x y xv yv R) mA4 (by framecalc using hmA4)
              clear hSpA hReA FA hA1 hA2 hA3 hA4 hmA1 hmA2 hmA3 hmA4
              have hOom : Q (0#64, ()) mA4 := by
                obtain ⟨ar5, hStep0, hSl⟩ := ca_binop_oom4_retire hst har4 hE14 hCtx4
                exact (hQ 0#64 st ar5 cs (.rat 0) mA4 (Or.inl rfl) hStep0).2 rfl hSl
              wp_unfold
              fbranch hf0 hfNe; · exact hOom
              fbranch hlx0 hlxNe; · exact hOom
              fbranch hly0 hlyNe; · exact hOom
              fbranch hout0 houtNe; · exact hOom
              clear hOom
              obtain ⟨wf0, hReady4⟩ := ca_unp4_ready hfNe hlxNe hlyNe houtNe hCtx4
              have hrx4 := caBinPre_reads_x (by framecalc using hReady4 :
                ((CaCtxFullAt L ctx st ar4 cs ⋆ CaBinPre L st cs res x y xv yv R) ⋆ _) mA4)
              have hry4 := caBinPre_reads_y (by framecalc using hReady4 :
                ((CaCtxFullAt L ctx st ar4 cs ⋆ CaBinPre L st cs res x y xv yv R) ⋆ _) mA4)
              refine ⟨BitVec.ofNat 64 (caElemFieldIdx xv), caReads_load_field hnsX hrx4,
                BitVec.ofNat 64 (caElemFieldIdx yv), caReads_load_field hnsY hry4, ?_⟩
              have hfxNat : (BitVec.ofNat 64 (caElemFieldIdx xv)).toNat = caElemFieldIdx xv := by
                have := (caElemWf_field_lt hwf0 hxwf).2
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hfyNat : (BitVec.ofNat 64 (caElemFieldIdx yv)).toNat = caElemFieldIdx yv := by
                have := (caElemWf_field_lt hwf0 hywf).2
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              refine wp_call_spec hJoin ?_; dsimp only [vals, Arg.val]
              refine ⟨L, st, ar4, cs, wf0,
                CaFullSlot lx ⋆ CaFullSlot ly ⋆ CaFullSlot out ⋆ CaBinPre L st cs res x y xv yv R,
                hst, har4, by rw [hfxNat]; exact (caElemWf_field_lt hwf0 hxwf).1,
                by rw [hfyNat]; exact (caElemWf_field_lt hwf0 hywf).1,
                by framecalc using hReady4, fun rcJ st1 ar5 cs1 fi m5 hrcJ hStepJ => ?_⟩
              have hStep15 : CaStep st st1 ar ar5 cs cs1 :=
                ⟨hStepJ.1, hStepJ.2.1, hStepJ.2.2.1, ArenaState.Extends.trans hE14 hStepJ.2.2.2.1,
                  hStepJ.2.2.2.2.1, hStepJ.2.2.2.2.2.1, hStepJ.2.2.2.2.2.2⟩
              dsimp only; refine ⟨fun h1j hFjoin hm5 => ?_, fun h0j hm5 => ?_⟩
              · subst h1j; fbranch hbadj _hj; · exact absurd hbadj (by decide)
                obtain ⟨f, hfiGet, hfNonQ, hfScale, hfCompat, _, _⟩ := hFjoin
                have hNotQQ : f ≠ .qq := hfNonQ (by
                  by_cases hx0 : BitVec.ofNat 64 (caElemFieldIdx xv) = 0#64
                  · exact Or.inr fun hy0 => hNotBothQ ⟨hx0, hy0⟩
                  · exact Or.inl hx0)
                obtain ⟨hwf1, hfiLt, hfiNat, hldFi, hPreLx⟩ :=
                  ca_binop_prep_lift_lx hStepJ.2.1 hStepJ.2.2.2.2.1 hfiGet hm5
                wp_unfold; refine ⟨BitVec.ofNat 64 fi, hldFi, ?_⟩
                refine wp_call_spec hLift ?_; dsimp only [vals, Arg.val]
                refine ⟨L, st1, ar5, cs1, xv, f,
                  CaBinPre L st1 cs1 res x y xv yv R ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
                    CaFullSlot ly ⋆ CaFullSlot out,
                  hStepJ.1, hStepJ.2.2.1, caElemWf_mono_ctx hStepJ.2.2.2.2.1 hxwf,
                  by rw [hfiNat]; exact hfiGet, hPreLx, fun rcLx st2 ar6 lxE m6 hrcLx hPolyLx => ?_⟩
                have hStep16 := CaStep.trans hStep15 ⟨hPolyLx.1, hPolyLx.2.1, hPolyLx.2.2.1,
                  hPolyLx.2.2.2, CaCtxState.Extends.refl cs1, id, id⟩
                dsimp only; refine ⟨fun h1lx hwfLx hNsLx _ hSemLx hm6 => ?_, fun h0lx hm6 => ?_⟩
                · subst h1lx; fbranch hbadlx _hlx; · exact absurd hbadlx (by decide)
                  refine wp_call_spec hLift ?_; dsimp only [vals, Arg.val]
                  refine ⟨L, st2, ar6, cs1, yv, f,
                    CaBinPre L st2 cs1 res x y xv yv R ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
                      CaFullAt st2 lx lxE ⋆ CaFullSlot out,
                    hPolyLx.1, hPolyLx.2.2.1, caElemWf_mono_ctx hStepJ.2.2.2.2.1 hywf,
                    by rw [hfiNat]; exact hfiGet, ca_binop_prep_lift_ly hPolyLx.2.1 hm6,
                    fun rcLy st3 ar7 lyE m7 hrcLy hPolyLy => ?_⟩
                  have hStep17 := CaStep.trans hStep16 ⟨hPolyLy.1, hPolyLy.2.1, hPolyLy.2.2.1,
                    hPolyLy.2.2.2, CaCtxState.Extends.refl cs1, id, id⟩
                  dsimp only; refine ⟨fun h1ly hwfLy hNsLy _ hSemLy hm7 => ?_, fun h0ly hm7 => ?_⟩
                  · subst h1ly; fbranch hbadly _hly; · exact absurd hbadly (by decide)
                    obtain ⟨ar8, har8, hE8, hOutH⟩ := ca_binop_prep_out_init hPolyLy.2.2.1
                      hPolyLy.2.1 hm7
                    have hStep18 := CaStep.trans hStep17 ⟨hPolyLy.1, PoolState.Extends.refl st3,
                      har8, hE8, CaCtxState.Extends.refl cs1, id, id⟩
                    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
                    refine ⟨st3, CaCtxFullAt L ctx st3 ar8 cs1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
                      CaFullAt st3 lx lxE ⋆ CaFullAt st3 ly lyE ⋆ CaFullSlot res ⋆ R,
                      hPolyLy.1, by framecalc using hOutH, fun m8 hm8 => ?_⟩
                    dsimp only
                    obtain ⟨hokF, hldFs, hldFk, hldPoly, hstNf, hstMq⟩ :=
                      ca_binop_prep_fkind hfiLt hfiGet (by framecalc using hm8 :
                        (CaInitAt st3 out ⋆ CaCtxFullAt L ctx st3 ar8 cs1 ⋆
                          (cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st3 lx lxE ⋆
                           CaFullAt st3 ly lyE ⋆ CaFullSlot res ⋆ R)) m8)
                    obtain ⟨hDenLx, hDenLy, _⟩ := ca_binop_lift_sem hwf0 hStepJ.2.2.2.2.1
                      hfxNat hfyNat hfiNat hfCompat hSemLx hSemLy
                    obtain ⟨hNsLx', hFiLx⟩ := hNsLx hnsX; obtain ⟨hNsLy', hFiLy⟩ := hNsLy hnsY
                    rw [hfiNat] at hFiLx hFiLy
                    have hFscale : caFieldScale cs (caElemFieldIdx xv) = 1 →
                        caFieldScale cs (caElemFieldIdx yv) = 1 → f.scale = 1 :=
                      fun hsx hsy => hfScale (by rw [hfxNat]; exact hsx) (by rw [hfyNat]; exact hsy)
                    wp_unfold; refine ⟨hokF, L.fieldsPtr, hldFs, caFieldKindBv f, hldFk, ?_⟩
                    fjoin_vars (inv := fun ok ml => caAddsubJoinedInv L ctx res fslot lx ly out
                      st ar cs cs1 xv yv fi isSub R ok ml)
                    · rintro ⟨hrcOk, st4, ar9, outE, hStep19, h1ok, h0ok⟩
                      rcases hrcOk with rfl | rfl
                      · fbranch _hok hbadok
                        · obtain ⟨ar10, hStep0, hC10⟩ := ca_binop_retire_oom hStep19 (h0ok rfl)
                          exact (hQ 0#64 st4 ar10 cs1 (.rat 0) _ (Or.inl rfl) hStep0).2 rfl hC10
                        · exact absurd rfl hbadok
                      · fbranch hbadok _hok; · exact absurd hbadok (by decide)
                        obtain ⟨hwfO, hscO, hdenO, hmO⟩ := h1ok rfl
                        refine wp_call_spec hRed ?_; dsimp only [vals, Arg.val]
                        refine ⟨L, st4, ar9, cs1, outE, cell64 fslot (BitVec.ofNat 64 fi) ⋆
                          CaFullSlot lx ⋆ CaFullSlot ly ⋆ CaFullSlot res ⋆ R,
                          hStep19.1, hStep19.2.2.1, caElemWf_to_reduceWf hwfO,
                          by have h := sep_mono (P' := CaFullReduceAt st4 out outE)
                              (fun _ hx => caFullAt_to_caFullReduceAt hx)
                              (by framecalc using hmO : (CaFullAt st4 out outE ⋆ _) ml)
                             framecalc using h,
                          fun rcR st5 ar10 outR mR hrcR hPolyR => ?_⟩
                        have hStep110 := CaStep.trans hStep19 ⟨hPolyR.1, hPolyR.2.1, hPolyR.2.2.1,
                          hPolyR.2.2.2, CaCtxState.Extends.refl cs1, id, id⟩
                        dsimp only
                        refine ⟨fun h1r hwfR hscR hdenR _ hmR => ?_, fun h0r hmR => ?_⟩
                        · subst h1r; fbranch hbadr _hr; · exact absurd hbadr (by decide)
                          refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
                          refine Or.inl ⟨L, st5, ar10, cs1, outR, CaFullAt st5 out outR ⋆
                            (cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullSlot lx ⋆ CaFullSlot ly ⋆ R),
                            hPolyR.1, hPolyR.2.2.1, hwfR,
                            ca_binop_prep_copy_out (by framecalc using hmR),
                            fun rcC ar11 mC hrcC har11 hE11 => ?_⟩
                          dsimp only; refine ⟨fun h1c hmC => ?_, fun h0c hmC => ?_⟩
                          · subst h1c; wp_unfold
                            obtain ⟨ar12, hStepFin, hC12⟩ := ca_binop_retire_copy (m := mC)
                              (R := CaFullAt st5 res outR ⋆ R) hStep110 har11 hE11
                              (by framecalc using hmC)
                            exact (hQ 1#64 st5 ar12 cs1 outR mC (Or.inr rfl) hStepFin).1 rfl hwfR
                              (fun hsx hsy => hscR (hscO hsx hsy))
                              (fun hcomp zx zy hzx hzy => hdenR _ (hdenO hcomp zx zy hzx hzy))
                              (ca_binop_not_special hnsX hnsY) (by framecalc using hC12)
                          · subst h0c; wp_unfold
                            obtain ⟨ar12, hStepFin, hC12⟩ := ca_binop_retire_copy (m := mC)
                              (R := CaFullSlot res ⋆ R) hStep110 har11 hE11
                              (by framecalc using hmC)
                            exact (hQ 0#64 st5 ar12 cs1 (.rat 0) mC (Or.inl rfl) hStepFin).2 rfl
                              (by framecalc using hC12)
                        · subst h0r; fbranch _hr hbadr
                          · obtain ⟨ar11, hStepFin, hC11⟩ := ca_binop_retire_oom (m := mR)
                              (res := res) (R := R) hStep110 (by framecalc using hmR)
                            exact (hQ 0#64 st5 ar11 cs1 (.rat 0) mR (Or.inl rfl) hStepFin).2 rfl
                              hC11
                          · exact absurd rfl hbadr
                    · cases hfEq : f with
                      | qq => exact absurd hfEq hNotQQ
                      | nf e0 nfMod =>
                        rw [hfEq] at hfiGet; simp only [caFieldKindBv]
                        obtain ⟨Px, rfl⟩ := ca_elem_of_nf_field hwfLx hNsLx' hFiLx hfiGet
                          hwf1.2.2.2.2.1
                        obtain ⟨Py, rfl⟩ := ca_elem_of_nf_field hwfLy hNsLy' hFiLy hfiGet
                          hwf1.2.2.2.2.1
                        obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_poly
                          (m := storeMem m8 i64 out (BitVec.ofNat 64 fi))
                          (R := cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st3 lx (.nf fi Px) ⋆
                            CaFullAt st3 ly (.nf fi Py) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆
                            cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆
                            FmpqPolySlot (out + 32#64) ⋆ region (out + 64#64) 80 ⋆
                            CaFullSlot res ⋆ R) (by framecalc using hstNf)
                        have hQpPre := ca_binop_nf_pre_pack hSpP
                        fbranch _hnf hbadnf
                        · fjoin_vars (inv := fun ok ml => caAddsubJoinedInv L ctx res fslot lx ly
                            out st ar cs cs1 xv yv fi isSub R ok ml)
                          · intro h; exact hJ _ _ h
                          · fbranch hSub hAdd
                            · wp_unfold; refine ⟨L.polyPtr, hldPoly, ?_⟩
                              refine wp_call_spec hQpSub ?_; dsimp only [vals, Arg.val]
                              refine ⟨L.poolPtr, L.arenaPtr, st3, ar8, Px, Py, _,
                                hPolyLy.1, har8, hQpPre, fun rcQ st4 ar9 mQ hrcQ hPolyQ => ?_⟩
                              dsimp only; refine ⟨fun h1q hmQ => ?_, fun h0q hmQ => ?_⟩
                              · subst h1q; exact hJ 1#64 mQ (caAddsubJoinedInv_of_nf hStep18 hPolyQ
                                  hfiLt hfiGet hMonoP hReP hDenLx hDenLy
                                  (by split; exact hmQ; contradiction))
                              · subst h0q; exact hJ 0#64 mQ (caAddsubJoinedInv_of_nf_oom hStep18
                                  hPolyQ hMonoP hReP hmQ)
                            · wp_unfold; refine ⟨L.polyPtr, hldPoly, ?_⟩
                              refine wp_call_spec hQpAdd ?_; dsimp only [vals, Arg.val]
                              refine ⟨L.poolPtr, L.arenaPtr, st3, ar8, Px, Py, _,
                                hPolyLy.1, har8, hQpPre, fun rcQ st4 ar9 mQ hrcQ hPolyQ => ?_⟩
                              dsimp only; refine ⟨fun h1q hmQ => ?_, fun h0q hmQ => ?_⟩
                              · subst h1q; exact hJ 1#64 mQ (caAddsubJoinedInv_of_nf hStep18 hPolyQ
                                  hfiLt hfiGet hMonoP hReP hDenLx hDenLy
                                  (by simp [hAdd]; exact hmQ))
                              · subst h0q; exact hJ 0#64 mQ (caAddsubJoinedInv_of_nf_oom hStep18
                                  hPolyQ hMonoP hReP hmQ)
                        · exact absurd rfl hbadnf
                      | mpoly es ideal iv sc vp =>
                        rw [hfEq] at hfiGet hFscale; simp only [caFieldKindBv]
                        obtain ⟨Nx, Dx, rfl⟩ := ca_elem_of_mpoly_field hwfLx hNsLx' hFiLx hfiGet
                          hwf1.2.2.2.2.1
                        obtain ⟨Ny, Dy, rfl⟩ := ca_elem_of_mpoly_field hwfLy hNsLy' hFiLy hfiGet
                          hwf1.2.2.2.2.1
                        have hnvNx : Nx.nvars = es.length := by
                          obtain ⟨_, _, _, _, _, h1g, hn1, _⟩ := hwfLx
                          rw [hfiGet] at h1g; cases h1g; exact hn1
                        have hnvEq : Nx.nvars = Ny.nvars := by
                          obtain ⟨_, _, _, _, _, h2g, hn2, _⟩ := hwfLy
                          rw [hfiGet] at h2g; cases h2g; rw [hnvNx, hn2]
                        obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_poly
                          (m := storeMem m8 i64 out (BitVec.ofNat 64 fi))
                          (R := cell64 fslot (BitVec.ofNat 64 fi) ⋆
                            CaFullAt st3 lx (.mpolyQ fi Nx Dx) ⋆
                            CaFullAt st3 ly (.mpolyQ fi Ny Dy) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆
                            cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆
                            region (out + 32#64) 32 ⋆ FmpzMpolyQSlot (out + 64#64) ⋆
                            CaFullSlot res ⋆ R) (by framecalc using hstMq)
                        have hMqPre := ca_binop_mq_pre_pack hSpP
                        fbranch hbadnf _hmp; · exact absurd hbadnf (by decide)
                        fjoin_vars (inv := fun ok ml => caAddsubJoinedInv L ctx res fslot lx ly
                          out st ar cs cs1 xv yv fi isSub R ok ml)
                        · intro h; exact hJ _ _ h
                        · fbranch hSub hAdd
                          · wp_unfold; refine ⟨L.polyPtr, hldPoly, ?_⟩
                            refine wp_call_spec hMqSub ?_; dsimp only [vals, Arg.val]
                            refine ⟨L.poolPtr, L.arenaPtr, st3, ar8, ⟨Nx, Dx⟩, ⟨Ny, Dy⟩, _,
                              hPolyLy.1, har8, hnvEq, hMqPre,
                              fun rcQ st4 ar9 resQ mQ hrcQ hPolyQ => ?_⟩
                            dsimp only; refine ⟨fun h1q hnvQ hevQ hmQ => ?_, fun h0q hmQ => ?_⟩
                            · subst h1q; exact hJ 1#64 mQ (caAddsubJoinedInv_of_mq hStep18 hPolyQ
                                hfiGet hFscale (hnvQ.trans hnvNx)
                                (fun v hx hy => by
                                  split; exact hevQ v hx hy trivial; contradiction)
                                hMonoP hReP hDenLx hDenLy hmQ)
                            · subst h0q; exact hJ 0#64 mQ (caAddsubJoinedInv_of_mq_oom hStep18
                                hPolyQ hMonoP hReP hmQ)
                          · wp_unfold; refine ⟨L.polyPtr, hldPoly, ?_⟩
                            refine wp_call_spec hMqAdd ?_; dsimp only [vals, Arg.val]
                            refine ⟨L.poolPtr, L.arenaPtr, st3, ar8, ⟨Nx, Dx⟩, ⟨Ny, Dy⟩, _,
                              hPolyLy.1, har8, hnvEq, hMqPre,
                              fun rcQ st4 ar9 resQ mQ hrcQ hPolyQ => ?_⟩
                            dsimp only; refine ⟨fun h1q hnvQ hevQ hmQ => ?_, fun h0q hmQ => ?_⟩
                            · subst h1q; exact hJ 1#64 mQ (caAddsubJoinedInv_of_mq hStep18 hPolyQ
                                hfiGet hFscale (hnvQ.trans hnvNx)
                                (fun v hx hy => by simp [hAdd]; exact hevQ v hx hy trivial)
                                hMonoP hReP hDenLx hDenLy hmQ)
                            · subst h0q; exact hJ 0#64 mQ (caAddsubJoinedInv_of_mq_oom hStep18
                                hPolyQ hMonoP hReP hmQ)
                  · subst h0ly; fbranch _hly hbadly
                    · obtain ⟨ar8, hStep0, hC8⟩ := ca_binop_retire_ly_oom hStep17 hm7
                      exact (hQ 0#64 st3 ar8 cs1 (.rat 0) m7 (Or.inl rfl) hStep0).2 rfl hC8
                    · exact absurd rfl hbadly
                · subst h0lx; fbranch _hlx hbadlx
                  · obtain ⟨ar7, hStep0, hC7⟩ := ca_binop_retire_lx_oom hStep16 hm6
                    exact (hQ 0#64 st2 ar7 cs1 (.rat 0) m6 (Or.inl rfl) hStep0).2 rfl hC7
                  · exact absurd rfl hbadlx
              · subst h0j; fbranch _hj hbadj
                · obtain ⟨ar6, hStep0, hC6⟩ := ca_binop_retire_join_oom (m := m5) hStep15
                    (by framecalc using hm5)
                  exact (hQ 0#64 st1 ar6 cs1 (.rat 0) m5 (Or.inl rfl) hStep0).2 rfl hC6
                · exact absurd rfl hbadj) ?_
            intro Jy0 hJy0
            wp_unfold; refine ⟨BitVec.ofNat 64 (caElemFieldIdx yv), caReads_load_field hnsY hry, ?_⟩
            fbranch hy0 hyNz
            · obtain ⟨qy, rfl⟩ := (ca_elem_field_zero_iff_rat hwf0 hywf hnsY).mp hy0
              obtain ⟨qyn, _, hldYn, _, hqyn, _⟩ := caReads_rat_unpack hry
              refine ⟨qyn, hldYn, ?_⟩
              fbranch hynZ hynNz
              · have hqy0 : qy = 0 := (bi_zero_iff_rat_zero hqyn).mp hynZ; subst hqy0
                have hUx := sep_mono (P' := CaUnaryPre L st cs res x xv R)
                  (fun _ h => caBinPre_drop_y_to_unary_x h)
                  (by framecalc using hm : (CaBinPre L st cs res x y xv (.rat 0) R ⋆ _) m)
                refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
                refine Or.inl ⟨L, st, ar, cs, xv, R, hst, har, hxwf, by framecalc using hUx,
                  fun rc ar1 m1 hrc har1 hExt1 => ?_⟩
                have hStep1 : CaStep st st ar ar1 cs cs :=
                  ⟨hst, PoolState.Extends.refl st, har1, hExt1, CaCtxState.Extends.refl cs, id, id⟩
                dsimp only; refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
                · subst h1; wp_unfold
                  exact (hQ 1#64 st ar1 cs xv m1 (Or.inr rfl) hStep1).1 rfl hxwf (fun h _ => h)
                    (fun _ zx zy hzx hzy => by rw [hzx, ca_addsub_den_zero_r isSub hzy])
                    (ca_binop_not_special_rat_r hnsX) hm1
                · subst h0; wp_unfold
                  exact (hQ 0#64 st ar1 cs (.rat 0) m1 (Or.inl rfl) hStep1).2 rfl hm1
              · exact hJy0 () m rfl
            · exact hJy0 () m rfl) ?_
          intro Jx0 hJx0
          wp_unfold; refine ⟨BitVec.ofNat 64 (caElemFieldIdx xv), caReads_load_field hnsX hrx, ?_⟩
          fbranch hx0 hxNz
          · obtain ⟨qx, rfl⟩ := (ca_elem_field_zero_iff_rat hwf0 hxwf hnsX).mp hx0
            obtain ⟨qxn, _, hldXn, _, hqxn, _⟩ := caReads_rat_unpack hrx
            refine ⟨qxn, hldXn, ?_⟩
            fbranch hxnZ hxnNz
            · have hqx0 : qx = 0 := (bi_zero_iff_rat_zero hqxn).mp hxnZ; subst hqx0
              have hUy := sep_mono (P' := CaUnaryPre L st cs res y yv R)
                (fun _ h => caBinPre_drop_x_to_unary_y h)
                (by framecalc using hm : (CaBinPre L st cs res x y (.rat 0) yv R ⋆ _) m)
              fjoin_vars (inv := fun rc ml => Q (rc, ()) ml)
              · intro h; wp_unfold; exact h
              · fbranch hSub hAdd
                · refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
                  refine ⟨L, st, ar, cs, yv, R, hst, har, hywf, by framecalc using hUy,
                    fun rc st1 ar1 cs1 xr m1 hrc hStep1 => ?_⟩
                  dsimp only; refine ⟨fun h1 hxrwf hsc hden _ hm1 => ?_, fun h0 hm1 => ?_⟩
                  · subst h1; exact hJ 1#64 m1
                      ((hQ 1#64 st1 ar1 cs1 xr m1 (Or.inr rfl) hStep1).1 rfl hxrwf
                        (fun _ h => hsc h) (fun _ zx zy hzx hzy => by
                          rw [ca_addsub_den_zero_l isSub hzx]; split
                          · exact hden zy hzy trivial
                          · exact absurd (by assumption) (show ¬(isSub ≠ 0#64) → False from
                              fun h => h hSub)) (ca_binop_not_special_rat_l hnsY) hm1)
                  · subst h0; exact hJ 0#64 m1
                      ((hQ 0#64 st1 ar1 cs1 (.rat 0) m1 (Or.inl rfl) hStep1).2 rfl hm1)
                · refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
                  refine Or.inl ⟨L, st, ar, cs, yv, R, hst, har, hywf, by framecalc using hUy,
                    fun rc ar1 m1 hrc har1 hExt1 => ?_⟩
                  have hStep1 : CaStep st st ar ar1 cs cs :=
                    ⟨hst, PoolState.Extends.refl st, har1, hExt1,
                      CaCtxState.Extends.refl cs, id, id⟩
                  dsimp only; refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
                  · subst h1; exact hJ 1#64 m1
                      ((hQ 1#64 st ar1 cs yv m1 (Or.inr rfl) hStep1).1 rfl hywf (fun _ h => h)
                        (fun _ zx zy hzx hzy => by
                          rw [ca_addsub_den_zero_l isSub hzx]; simp [hAdd]; exact hzy)
                        (ca_binop_not_special_rat_l hnsY) hm1)
                  · subst h0; exact hJ 0#64 m1
                      ((hQ 0#64 st ar1 cs (.rat 0) m1 (Or.inl rfl) hStep1).2 rfl hm1)
            · exact hJx0 () m rfl
          · exact hJx0 () m rfl) ?_
      intro Jnq hJnq
      wp_unfold; refine ⟨BitVec.ofNat 64 (caElemFieldIdx xv), caReads_load_field hnsX hrx, ?_⟩
      fbranch hx0 hxNz
      · refine ⟨BitVec.ofNat 64 (caElemFieldIdx yv), caReads_load_field hnsY hry, ?_⟩
        fbranch hy0 hyNz
        · obtain ⟨qx, rfl⟩ := (ca_elem_field_zero_iff_rat hwf0 hxwf hnsX).mp hx0
          obtain ⟨qy, rfl⟩ := (ca_elem_field_zero_iff_rat hwf0 hywf hnsY).mp hy0
          obtain ⟨ar1, w0, w1, FP, har1, hExt1, hMonoP, hBrPre, hReP⟩ :=
            caBinPre_rat_to_brPre har hm
          have hldP := caCtxFullAt_load_poly (m := m) (by framecalc using hm)
          have hldPool := caCtxFullAt_load_pool (m := m) (by framecalc using hm)
          let qr : Rat := if isSub ≠ 0#64 then qx - qy else qx + qy
          fjoin_vars (inv := fun ok ml => caBrJoinInv L res w0 w1 st qr FP R ok ml)
          · rintro ⟨hrc, st1, hPool1, h1ok, h0ok⟩
            have hStep1 : CaStep st st1 ar ar1 cs cs :=
              ⟨hPool1.1, hPool1.2, har1, hExt1, CaCtxState.Extends.refl cs, id, id⟩
            rcases hrc with rfl | rfl
            · obtain ⟨s0, s1, hSl⟩ := ca_br_post_pack_slot hReP (h0ok rfl)
              wp_unfold
              exact ⟨s0, s1, (hQ 0#64 st1 ar1 cs (.rat 0) _ (Or.inl rfl) hStep1).2 rfl hSl⟩
            · obtain ⟨s0, s1, hAt⟩ := ca_br_post_pack_rat hReP (h1ok rfl)
              wp_unfold
              refine ⟨s0, s1, (hQ 1#64 st1 ar1 cs (.rat qr) _ (Or.inr rfl) hStep1).1 rfl
                trivial (fun _ _ => caFieldScale_zeroA hwf0) (fun _ zx zy hzx hzy => by
                  simp only [caDen] at hzx hzy ⊢; cases hzx; cases hzy
                  exact congrArg some (ca_addsub_den_rat isSub qx qy))
                ca_binop_not_special_rat2 hAt⟩
          · fbranch hSub hAdd
            · wp_unfold; refine ⟨L.polyPtr, hldP, L.poolPtr, hldPool, ?_⟩
              refine wp_call_spec hBrSub ?_; dsimp only [vals, Arg.val]
              refine ⟨st, qx, qy, _, hst, trivial, hBrPre, fun rc st1 m1 hrc hPool1 => ?_⟩
              dsimp only; refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
              · subst h1; exact hJ 1#64 m1 (ca_br_inv_ok hPool1 hMonoP (by
                  have hqr : qr = qx - qy := by dsimp only [qr]; split; rfl; contradiction
                  rw [hqr]; exact hm1))
              · subst h0; exact hJ 0#64 m1 (ca_br_inv_oom hPool1 hMonoP hm1)
            · wp_unfold; refine ⟨L.polyPtr, hldP, L.poolPtr, hldPool, ?_⟩
              refine wp_call_spec hBrAdd ?_; dsimp only [vals, Arg.val]
              refine ⟨st, qx, qy, _, hst, trivial, hBrPre, fun rc st1 m1 hrc hPool1 => ?_⟩
              dsimp only; refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
              · subst h1; exact hJ 1#64 m1 (ca_br_inv_ok hPool1 hMonoP (by
                  dsimp only [qr]; simp [hAdd]; exact hm1))
              · subst h0; exact hJ 0#64 m1 (ca_br_inv_oom hPool1 hMonoP hm1)
        · exact hJnq () m ⟨rfl, fun ⟨_, h⟩ => hyNz h⟩
      · exact hJnq () m ⟨rfl, fun ⟨h, _⟩ => hxNz h⟩

end

end LeanQbe.T.Examples.Flint.Proofs
