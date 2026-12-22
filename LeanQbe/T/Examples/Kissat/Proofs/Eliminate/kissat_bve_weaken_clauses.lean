/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Soundness Proof for `kissat_bve_weaken_clauses`
(`Proofs.Eliminate.kissat_bve_weaken_clauses`)

Verifies `Src.Eliminate.kissat_bve_weaken_clauses_body` against
`Spec.Eliminate.bveWeakenClausesSpec` via direct `O(1)` `FC.Head` steps.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Gates LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Eliminate LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Compact `ArrVals` Setters, Balanced Memory Representation & Pure Helpers -/

private def wclsSetAr (vs : ArrVals) (a : List (BitVec 32)) : ArrVals := { vs with arena := a }
private def wclsSetFl (vs : ArrVals) (a : List (BitVec 32)) : ArrVals := { vs with flags := a }
private def wclsSetWs2 (vs : ArrVals) (a : List (BitVec 32)) : ArrVals :=
  { vs with work_stk2 := a }
private def wclsSetScr (vs : ArrVals) (a : List (BitVec 32)) : ArrVals :=
  { vs with scratch_buf := a }
private def wclsSetExt (vs : ArrVals) (a : List (BitVec 32)) : ArrVals :=
  { vs with extend_stk := a }
private def wclsSetDelBin (vs : ArrVals) (fl wv ws : List (BitVec 32)) : ArrVals :=
  { vs with flags := fl, watch_vec := wv, watch_stk := ws }
private def wclsSetPushPre (vs : ArrVals) (fl ws1 : List (BitVec 32)) (ss : List (BitVec 64)) :
    ArrVals :=
  { vs with flags := fl, work_stk1 := ws1, sim_sig := ss }

private theorem wclsSetAr_eq (vs : ArrVals) (a : List (BitVec 32)) :
    wclsSetAr vs a = vs.set .arena a := by cases vs; rfl
private theorem wclsSetWs2_eq (vs : ArrVals) (a : List (BitVec 32)) :
    wclsSetWs2 vs a = vs.set .work_stk2 a := by cases vs; rfl
private theorem wclsSetScr_eq (vs : ArrVals) (a : List (BitVec 32)) :
    wclsSetScr vs a = vs.set .scratch_buf a := by cases vs; rfl
private theorem wclsSetExt_eq (vs : ArrVals) (a : List (BitVec 32)) :
    wclsSetExt vs a = vs.set .extend_stk a := by cases vs; rfl
private theorem wclsSetDelBin_eq (vs : ArrVals) (fl wv ws : List (BitVec 32)) :
    wclsSetDelBin vs fl wv ws = ((vs.set .flags fl).set .watch_vec wv).set .watch_stk ws := by
  cases vs; rfl
private theorem wclsSetPushPre_eq (vs : ArrVals) (fl ws1 : List (BitVec 32))
    (ss : List (BitVec 64)) :
    wclsSetPushPre vs fl ws1 ss = ((vs.set .flags fl).set .work_stk1 ws1).set .sim_sig ss := by
  cases vs; rfl

private def WclsVL (c : FullHdrCfg) (vs : ArrVals) : Mem 64 → Prop :=
  array (t := i8) c.values vs.values ⋆ array (t := i32) c.level vs.level

private def WclsW (c : FullHdrCfg) (vs : ArrVals) : Mem 64 → Prop :=
  array (t := i32) c.watch_vec vs.watch_vec ⋆ array (t := i32) c.watch_stk vs.watch_stk

private def WclsHp (c : FullHdrCfg) (vs : ArrVals) : Mem 64 → Prop :=
  array (t := i32) c.q_stamp vs.q_stamp ⋆ array64 c.score vs.score ⋆
  array (t := i32) c.work_stk1 vs.work_stk1 ⋆ array64 c.sim_sig vs.sim_sig ⋆
  array (t := i32) c.work_stk2 vs.work_stk2

private def WclsMem (hp : BitVec 64) (c : FullHdrCfg) (hL : FullHdr) (vsL : ArrVals)
    (F : ElimExtraFrame) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hL.At hp) ⋆
    ((F hp hL ⋆ (WclsVL c vsL ⋆ (array (t := i32) c.arena vsL.arena ⋆
      array (t := i32) c.extend_stk vsL.extend_stk))) ⋆
     ((array (t := i32) c.flags vsL.flags ⋆ WclsW c vsL) ⋆
      (WclsHp c vsL ⋆ (array (t := i32) c.scratch_buf vsL.scratch_buf ⋆ R))))

private def WclsWBFrame (c : FullHdrCfg) (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) c.arena vs.arena ⋆
    ((array (t := i32) c.flags vs.flags ⋆ WclsW c vs) ⋆
     (WclsHp c vs ⋆ (array (t := i32) c.scratch_buf vs.scratch_buf ⋆ R)))

private def WclsWCFrame (c : FullHdrCfg) (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  (array (t := i32) c.flags vs.flags ⋆ WclsW c vs) ⋆
    (WclsHp c vs ⋆ (array (t := i32) c.scratch_buf vs.scratch_buf ⋆ R))

private def WclsDBFrame (c : FullHdrCfg) (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  (WclsVL c vs ⋆ (array (t := i32) c.arena vs.arena ⋆
    array (t := i32) c.extend_stk vs.extend_stk)) ⋆
    (WclsHp c vs ⋆ (array (t := i32) c.scratch_buf vs.scratch_buf ⋆ R))

private def WclsDecFrame (c : FullHdrCfg) (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  (WclsVL c vs ⋆ (array (t := i32) c.arena vs.arena ⋆
    array (t := i32) c.extend_stk vs.extend_stk)) ⋆
    ((array (t := i32) c.flags vs.flags ⋆ WclsW c vs) ⋆
     (WclsHp c vs ⋆ (array (t := i32) c.scratch_buf vs.scratch_buf ⋆ R)))

private def WclsPushFrame (c : FullHdrCfg) (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  (WclsVL c vs ⋆ (array (t := i32) c.arena vs.arena ⋆
    array (t := i32) c.extend_stk vs.extend_stk)) ⋆
    (array (t := i32) c.flags vs.flags ⋆ (array (t := i32) c.scratch_buf vs.scratch_buf ⋆ R))

private theorem wcls_swap_mid {A B C : Mem 64 → Prop} : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc A B C, sep_comm A B, sep_assoc B A C]

private theorem wcls_pull_r {A B C D : Mem 64 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ D))) = (C ⋆ (A ⋆ (B ⋆ D))) := by
  rw [wcls_swap_mid (A := B) (B := C), wcls_swap_mid (A := A) (B := C)]

private theorem wcls_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveWeakenArrs vs =
      (WclsVL h.cfg vs ⋆ (array (t := i32) h.arena vs.arena ⋆
        (array (t := i32) h.extend_stk vs.extend_stk ⋆ (array (t := i32) h.flags vs.flags ⋆
          (WclsW h.cfg vs ⋆
            (WclsHp h.cfg vs ⋆ array (t := i32) h.scratch_buf vs.scratch_buf)))))) := by
  dsimp only [bveWeakenArrs, ArrSet, List.map, ArrSet.sepL, arrAtom, WclsVL, WclsW, WclsHp]
  rw [sep_emp]
  rw [wcls_swap_mid (A := array (t := i32) h.flags vs.flags)
        (B := array (t := i32) h.level vs.level),
    ← sep_assoc (array (t := i8) h.values vs.values) (array (t := i32) h.level vs.level)]
  rw [wcls_swap_mid (A := array (t := i32) h.flags vs.flags)
        (B := array (t := i32) h.arena vs.arena)]
  rw [wcls_swap_mid (A := array (t := i32) h.work_stk2 vs.work_stk2)
        (B := array64 h.sim_sig vs.sim_sig)]
  rw [← sep_assoc (array (t := i32) h.watch_vec vs.watch_vec)
        (array (t := i32) h.watch_stk vs.watch_stk)]
  rw [← sep_assoc (array (t := i32) h.q_stamp vs.q_stamp) (array64 h.score vs.score),
    ← sep_assoc (array (t := i32) h.q_stamp vs.q_stamp ⋆ array64 h.score vs.score)
      (array (t := i32) h.work_stk1 vs.work_stk1),
    ← sep_assoc (_ ⋆ array (t := i32) h.work_stk1 vs.work_stk1) (array64 h.sim_sig vs.sim_sig),
    ← sep_assoc (_ ⋆ array64 h.sim_sig vs.sim_sig) (array (t := i32) h.work_stk2 vs.work_stk2)]
  rw [wcls_swap_mid (A := array (t := i32) h.q_stamp vs.q_stamp ⋆ _ ⋆ _ ⋆ _ ⋆ _)
      (B := array (t := i32) h.extend_stk vs.extend_stk),
    wcls_swap_mid (A := array (t := i32) h.watch_vec vs.watch_vec ⋆ _)
      (B := array (t := i32) h.extend_stk vs.extend_stk),
    wcls_swap_mid (A := array (t := i32) h.flags vs.flags)
      (B := array (t := i32) h.extend_stk vs.extend_stk)]

private theorem wcls_mem_pack {H F VL A E Fl W Hp S R : Mem 64 → Prop} :
    (H ⋆ (VL ⋆ (A ⋆ (E ⋆ (Fl ⋆ (W ⋆ (Hp ⋆ S)))))) ⋆ F ⋆ R) =
      (H ⋆ ((F ⋆ (VL ⋆ (A ⋆ E))) ⋆ ((Fl ⋆ W) ⋆ (Hp ⋆ (S ⋆ R))))) := by
  rw [sep_assoc H _ F, sep_assoc H _ R, sep_assoc _ F R, wcls_swap_mid (B := F)]
  rw [sep_assoc VL _ R, sep_assoc A _ R, sep_assoc E _ R, sep_assoc Fl _ R,
    sep_assoc W _ R, sep_assoc Hp S R]
  rw [← sep_assoc Fl W _, ← sep_assoc A E _, ← sep_assoc VL (A ⋆ E) _,
    ← sep_assoc F (VL ⋆ (A ⋆ E)) _]

private theorem wcls_mem_iff {h0 hL : FullHdr} {vsL : ArrVals}
    {hp : BitVec 64} {F : ElimExtraFrame} {R : Mem 64 → Prop} {mL : Mem 64}
    (hcfg : h0.CfgEq hL) :
    (Eq (hL.At hp) ⋆ ArrSet hL bveWeakenArrs vsL ⋆ F hp hL ⋆ R) mL ↔
      WclsMem hp h0.cfg hL vsL F R mL := by
  rw [← ArrSet.congr_hdr hcfg, wcls_arrSet_eq h0 vsL]
  exact Iff.of_eq (congrFun wcls_mem_pack mL)

private theorem wcls_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h
private theorem wcls_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem wcls_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem wcls_add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem wcls_shl1_u32 (x : BitVec 32) :
    (x.setWidth 64 <<< (1 : Nat)).toNat = 2 * x.toNat := by
  have hx : 2 * x.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt (by decide)) (by decide)
  rw [BitVec.toNat_shiftLeft, wcls_z64, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt hx]
private theorem wcls_shl1_add1_u32 (x : BitVec 32) :
    (x.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * x.toNat + 1 := by
  have hx : 2 * x.toNat + 1 < 2 ^ 64 := Nat.lt_trans
    (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left x.isLt (by decide)) 1) (by decide)
  rw [wcls_add64 (by rw [wcls_shl1_u32]; exact hx), wcls_shl1_u32]; rfl
private theorem wcls_u32_add2 (x : BitVec 32) : (x.setWidth 64 + 2#64).toNat = x.toNat + 2 := by
  have h : x.toNat + 2 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right x.isLt 2) (by decide)
  rw [wcls_add64 (by rw [wcls_z64]; exact h), wcls_z64]; rfl
private theorem wcls_u32_add3_j (x j : BitVec 32) :
    (x.setWidth 64 + 3#64 + j.setWidth 64).toNat = x.toNat + 3 + j.toNat := by
  have h1 : x.toNat + 3 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right x.isLt 3) (by decide)
  have h1e : (x.setWidth 64 + 3#64).toNat = x.toNat + 3 := by
    rw [wcls_add64 (by rw [wcls_z64]; exact h1), wcls_z64]; rfl
  have h2 : x.toNat + 3 + j.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right x.isLt 3) j.isLt) (by decide)
  rw [wcls_add64 (by rw [h1e, wcls_z64]; exact h2), h1e, wcls_z64]
private theorem wcls_2x_add1_lt {a b : Nat} (h : a < 2 * b) : 2 * a + 1 < 4 * b := by
  have h1 := Nat.mul_le_mul_left 2 h; rw [Nat.mul_succ, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem wcls_addr4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]; rfl)
private theorem wcls_addr1 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul, ← hn,
      Nat.mod_eq_of_lt idx.isLt])
private theorem wcls_scrFrame_set {s0 s1 : List (BitVec 32)} {k : Nat} {v : BitVec 32}
    (hf : ScrFrame s0 s1 k (k + 1)) : ScrFrame s0 (s1.set k v) k (k + 1) :=
  ⟨by rw [List.length_set, hf.1], fun i hi hne => by
    rw [List.getElem?_set_ne (hne.elim Nat.ne_of_gt (fun h => Nat.ne_of_lt h))]
    exact hf.2 i hi hne⟩
private theorem wcls_dec_cfg (h : FullHdr) (hdr : BitVec 32) :
    h.CfgEq (decClauseCountHdr h hdr) := by
  unfold decClauseCountHdr
  by_cases h1 : (hdr &&& 0x00080000#32) ≠ 0#32
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]; by_cases h2 : (hdr &&& 0x00400000#32) ≠ 0#32
    · rw [ite_eq_left h2]; by_cases h3 : 0#64 < h.num_redundant
      · rw [ite_eq_left h3]; rfl
      · rw [ite_eq_right h3]
    · rw [ite_eq_right h2]; by_cases h3 : 0#64 < h.num_irred
      · rw [ite_eq_left h3]; rfl
      · rw [ite_eq_right h3]
private theorem wcls_frame_dec {h0 hL : FullHdr} {hdr : BitVec 32}
    (hfr : BveWeakenFrame h0 hL) : BveWeakenFrame h0 (decClauseCountHdr hL hdr) := by
  have hstep : BveWeakenFrame hL (decClauseCountHdr hL hdr) := by
    unfold decClauseCountHdr
    by_cases h1 : (hdr &&& 0x00080000#32) ≠ 0#32
    · rw [ite_eq_left h1]; exact BveWeakenFrame.refl hfr.extend_len_le
    · rw [ite_eq_right h1]; by_cases h2 : (hdr &&& 0x00400000#32) ≠ 0#32
      · rw [ite_eq_left h2]; by_cases h3 : 0#64 < hL.num_redundant
        · rw [ite_eq_left h3]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hfr.extend_len_le, rfl⟩
        · rw [ite_eq_right h3]; exact BveWeakenFrame.refl hfr.extend_len_le
      · rw [ite_eq_right h2]; by_cases h3 : 0#64 < hL.num_irred
        · rw [ite_eq_left h3]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hfr.extend_len_le, rfl⟩
        · rw [ite_eq_right h3]; exact BveWeakenFrame.refl hfr.extend_len_le
  exact hfr.trans hstep
private theorem wcls_bveHeapIdx_eq {h0 hL : FullHdr} (hcfg : h0.CfgEq hL) :
    bveHeapIdx hL = bveHeapIdx h0 := by
  have hsc : hL.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  unfold bveHeapIdx; rw [hsc]
private theorem wcls_bveHeapIdx_lt {h : FullHdr} (hb : BveWeakenBounds h) :
    bveHeapIdx h < h.scratch_cap.toNat := by
  unfold bveHeapIdx; by_cases h16 : 16384 ≤ h.scratch_cap.toNat
  · rw [ite_eq_left h16]; exact Nat.lt_of_lt_of_le (by decide : 4133 < 16384) h16
  · rw [ite_eq_right h16]; exact Nat.lt_of_lt_of_le (by decide : 1059 < 1060) hb.scr_min

private theorem wcls_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp)
private theorem wcls_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, h1⟩ := sep_extract_eq2 hm; let h := hs hp
  ⟨storeOk_frame h1 h.1, sep_eq_subst h.2 (storeMem_frame h1 h.1 v)⟩
private theorem wcls_ld_arr {P B : Mem 64 → Prop} {t : Ty} {base : BitVec 64} {xs : List (Val t)}
    {m : Mem 64} {i : Nat} (heq : P = (array (t := t) base xs ⋆ B)) (ht : t.bytes ≤ 2 ^ 64)
    (hi : i < xs.length) (hm : P m) :
    loadVal m t (base + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array ht hi (heq ▸ hm)
private theorem wcls_st_arr {P P' B : Mem 64 → Prop} {t : Ty} {base : BitVec 64}
    {xs : List (Val t)} {m : Mem 64} {i : Nat} (v : Val t)
    (heq1 : P = (array (t := t) base xs ⋆ B))
    (heq2 : P' = (array (t := t) base (xs.set i v) ⋆ B))
    (ht : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : P m) :
    storeOk m t (base + BitVec.ofNat 64 (t.bytes * i)) ∧
      P' (storeMem m t (base + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let h := store_array v ht hi (heq1 ▸ hm); ⟨h.1, heq2.symm ▸ h.2⟩

private theorem wcls_ld_hdr_cell {h : FullHdr} {hp : BitVec 64} {off : Nat} {val : BitVec 64}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : Eq (h.At hp) m1) :
    loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; exact loadVal_cell64 (hsp ▸ (show bytes hp h.toBytes m1 from hh))
private theorem wcls_st_hdr_cell {h h' : FullHdr} {hp : BitVec 64} {off : Nat} {v0 v : BitVec 64}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hh : Eq (h.At hp) m1) :
    storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h'.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hr := store_cell64 v (hsp ▸ (show bytes hp h.toBytes m1 from hh))
  refine ⟨hr.1, ?_⟩; show bytes hp h'.toBytes _
  rw [← hu, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]
  exact hr.2

/-! ### Folded Atomic AST Primitives & Fused `FC.Head` Rules -/

private def wclsLd64 {τ : List Ty} (hp : Val i64) (off : BitVec 64)
    (k : Val i64 → Expr Val Cont τ) : Expr Val Cont τ :=
  .let_ ⟨.add i64, (.var hp, .imm off, ())⟩ fun p => .load i64 (.var p.1) k

private def wclsLd32Z {τ : List Ty} (base : BitVec 64) (idx : BitVec 32)
    (k : Val i32 → Expr Val Cont τ) : Expr Val Cont τ :=
  .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z => .let_ ⟨.mul i64, (.var z.1, .imm 4#64, ())⟩ fun o =>
  .let_ ⟨.add i64, (.var base, .var o.1, ())⟩ fun p => .load i32 (.var p.1) k

private def wclsLdWsize {τ : List Ty} (base : BitVec 64) (lit : BitVec 32)
    (k : Val i32 → Expr Val Cont τ) : Expr Val Cont τ :=
  .let_ ⟨.zext 32 64, (.var lit, ())⟩ fun z => .let_ ⟨.sext 32 64, (.imm 1#32, ())⟩ fun s =>
  .let_ ⟨.shl i64, (.var z.1, .var s.1, ())⟩ fun sh =>
  .let_ ⟨.add i64, (.var sh.1, .imm 1#64, ())⟩ fun a1 =>
  .let_ ⟨.mul i64, (.var a1.1, .imm 4#64, ())⟩ fun o =>
  .let_ ⟨.add i64, (.var base, .var o.1, ())⟩ fun p => .load i32 (.var p.1) k

private def wclsJnzVal0Expr {τ : List Ty} (base : BitVec 64) (v : BitVec 32)
    (e₁ e₂ : Expr Val Cont τ) : Expr Val Cont τ :=
  .let_ ⟨.zext 32 64, (.var v, ())⟩ fun p13 =>
  .let_ ⟨.sext 32 64, (.imm 1#32, ())⟩ fun p14 =>
  .let_ ⟨.shl i64, (.var p13.1, .var p14.1, ())⟩ fun p15 =>
  .let_ ⟨.add i64, (.var base, .var p15.1, ())⟩ fun p16 => .load i8 (.var p16.1) fun ld2 =>
  .let_ ⟨.trunc 32 8, (.imm 0#32, ())⟩ fun p17 =>
  .let_ ⟨.sext 8 32, (.var ld2, ())⟩ fun p18 =>
  .let_ ⟨.sext 8 32, (.var p17.1, ())⟩ fun p19 =>
  .let_ ⟨.cmp .eq i32 .bool rfl, (.var p18.1, .var p19.1, ())⟩ fun p20 =>
  .jnz (.var p20.1) e₁ e₂

private def wclsOrFl16Expr {τ : List Ty} (base : BitVec 64) (v : BitVec 32)
    (k : Expr Val Cont τ) : Expr Val Cont τ :=
  .let_ ⟨.zext 32 64, (.var v, ())⟩ fun p21 =>
  .let_ ⟨.mul i64, (.var p21.1, .imm 4#64, ())⟩ fun p22 =>
  .let_ ⟨.add i64, (.var base, .var p22.1, ())⟩ fun p23 =>
  wclsLd32Z base v fun ld3 =>
  .let_ ⟨.or i32, (.var ld3, .imm 16#32, ())⟩ fun p27 => .store (.var p27.1) (.var p23.1) k

private def wclsMarkArExpr {τ : List Ty} (ar : BitVec 64) (w whdr : BitVec 32)
    (k : Val i32 → Expr Val Cont τ) : Expr Val Cont τ :=
  .let_ ⟨.zext 32 64, (.var w, ())⟩ fun zw2 =>
  .let_ ⟨.add i64, (.var zw2.1, .imm 2#64, ())⟩ fun w2 =>
  .let_ ⟨.mul i64, (.var w2.1, .imm 4#64, ())⟩ fun ow2 =>
  .let_ ⟨.add i64, (.var ar, .var ow2.1, ())⟩ fun pw2 => .load i32 (.var pw2.1) fun sz =>
  .let_ ⟨.zext 32 64, (.var w, ())⟩ fun zw3 =>
  .let_ ⟨.mul i64, (.var zw3.1, .imm 4#64, ())⟩ fun ow3 =>
  .let_ ⟨.add i64, (.var ar, .var ow3.1, ())⟩ fun pw3 =>
  .let_ ⟨.or i32, (.var whdr, .imm 0x00080000#32, ())⟩ fun gh =>
  .store (.var gh.1) (.var pw3.1) (k sz)

private def wclsAddGarbExpr {τ : List Ty} (hp : BitVec 64) (sz : BitVec 32)
    (k : Expr Val Cont τ) : Expr Val Cont τ :=
  wclsLd64 hp 472#64 fun ag =>
  .let_ ⟨.add i64, (.var ag, .imm 3#64, ())⟩ fun ag3 =>
  .let_ ⟨.zext 32 64, (.var sz, ())⟩ fun zsz =>
  .let_ ⟨.add i64, (.var ag3.1, .var zsz.1, ())⟩ fun agn =>
  .let_ ⟨.add i64, (.var hp, .imm 472#64, ())⟩ fun pag =>
  .store (.var agn.1) (.var pag.1) k

section HeadKit
variable {τ : List Ty} {Γ : Env} {Q : Post τ} {X : XPost} {m : Mem 64}

private theorem wcls_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont τ} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (wclsLd64 hp (BitVec.ofNat 64 off) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (wcls_ld_l hm fun hh => wcls_ld_hdr_cell hoff hs hh) hk

private theorem wcls_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont τ} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .store (t := i64) v (.var p.1) k) m :=
  head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl <|
    let hst := wcls_st_l (v := v.val) hm fun hh => wcls_st_hdr_cell hoff hs hu hh
    ⟨hst.1, hk _ hst.2⟩

private theorem wcls_ld32_z {base : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont τ}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (wclsLd32Z base idx k) m :=
  head_wp_zext (va := idx) rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (wcls_addr4 base _ (wcls_z64 idx) ▸ hl) hk

private theorem wcls_ld_wsize {base : BitVec 64} {lit : BitVec 32} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont τ}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * (2 * lit.toNat + 1))) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (wclsLdWsize base lit k) m :=
  head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (va := lit.setWidth 64) (c := 1) rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (wcls_addr4 base _ (wcls_shl1_add1_u32 lit) ▸ hl) hk

private theorem wcls_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont τ} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))

private theorem wcls_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont τ} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))

private theorem wcls_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont τ} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem wcls_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont τ} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem wcls_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont τ} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .uge (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.lt_of_not_le (of_decide_eq_false h)))

private theorem wcls_jnz_val0 {base : BitVec 64} {v : BitVec 32} {val : BitVec 8}
    {e₁ e₂ : Expr Val Cont τ}
    (hl : loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * (2 * v.toNat))) = some val)
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (wclsJnzVal0Expr base v e₁ e₂) m :=
  head_wp_zext (va := v) rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (va := v.setWidth 64) (c := 1) rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_load rfl (wcls_addr1 base _ (wcls_shl1_u32 v) ▸ hl) <|
    head_wp_trunc_lit (v := 0#8) (by decide) rfl <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| wcls_jnz_eq rfl rfl (fun _ => hT) (fun _ => hF)

private theorem wcls_or_fl16 {base : BitVec 64} {v old : BitVec 32} {P : Mem 64 → Prop}
    {k : Expr Val Cont τ}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * v.toNat)) = some old)
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * v.toNat)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * v.toNat)) (old ||| 16#32)))
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (wclsOrFl16Expr base v k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wcls_ld32_z hl <| head_wp_or (va := old) (vb := 16#32) rfl rfl
      ⟨wcls_addr4 base _ (wcls_z64 v) ▸ hs.1, hk _ (wcls_addr4 base _ (wcls_z64 v) ▸ hs.2)⟩

private theorem wcls_mark_ar {ar : BitVec 64} {w whdr sz : BitVec 32} {P : Mem 64 → Prop}
    {k : Val i32 → Expr Val Cont τ}
    (hl : loadVal m i32 (ar + BitVec.ofNat 64 (i32.bytes * (w.toNat + 2))) = some sz)
    (hs : storeOk m i32 (ar + BitVec.ofNat 64 (i32.bytes * w.toNat)) ∧
      P (storeMem m i32 (ar + BitVec.ofNat 64 (i32.bytes * w.toNat)) (whdr ||| 0x00080000#32)))
    (hk : ∀ m', P m' → wp Γ Q X (k sz) m') :
    wp Γ Q X (wclsMarkArExpr ar w whdr k) m :=
  head_wp_zext (va := w) rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (wcls_addr4 ar _ (wcls_u32_add2 w) ▸ hl) <|
    head_wp_zext (va := w) rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_or rfl rfl <|
      ⟨wcls_addr4 ar _ (wcls_z64 w) ▸ hs.1, hk _ (wcls_addr4 ar _ (wcls_z64 w) ▸ hs.2)⟩

private theorem wcls_add_garb {h2 : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {sz : BitVec 32}
    {k : Expr Val Cont τ} (hm : (Eq (h2.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq ((h2.set_arena_garbage (h2.arena_garbage + 3#64 + sz.setWidth 64)).At hp) ⋆ R)
      m' → wp Γ Q X k m') :
    wp Γ Q X (wclsAddGarbExpr hp sz k) m :=
  wcls_ld_hdr (by decide) h2.slice_arena_garbage hm <|
    head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wcls_st_hdr (h' := h2.set_arena_garbage (h2.arena_garbage + 3#64 + sz.setWidth 64)) (off := 472)
      (by decide) h2.slice_arena_garbage
      (h2.set_arena_garbage_toBytes (h2.arena_garbage + 3#64 + sz.setWidth 64)) hm hk

end HeadKit

/-! ## 2. Direct Array Accessors on `WclsMem` & Balanced Loop Invariant (`WclsInv`) -/

private theorem wcls_focus_val {H F V L AE C : Mem 64 → Prop} :
    (H ⋆ ((F ⋆ ((V ⋆ L) ⋆ AE)) ⋆ C)) = (V ⋆ (H ⋆ ((F ⋆ (L ⋆ AE)) ⋆ C))) := by
  rw [sep_assoc V L AE, wcls_swap_mid (A := F) (B := V), sep_assoc V (F ⋆ (L ⋆ AE)) C,
    wcls_swap_mid (A := H) (B := V)]

private theorem wcls_focus_ar {H F VL A E C : Mem 64 → Prop} :
    (H ⋆ ((F ⋆ (VL ⋆ (A ⋆ E))) ⋆ C)) = (A ⋆ (H ⋆ ((F ⋆ (VL ⋆ E)) ⋆ C))) := by
  rw [wcls_swap_mid (A := VL) (B := A), wcls_swap_mid (A := F) (B := A),
    sep_assoc A (F ⋆ (VL ⋆ E)) C, wcls_swap_mid (A := H) (B := A)]

private theorem wcls_focus_fl {H B Fl W D : Mem 64 → Prop} :
    (H ⋆ (B ⋆ ((Fl ⋆ W) ⋆ D))) = (Fl ⋆ (H ⋆ (B ⋆ (W ⋆ D)))) := by
  rw [sep_assoc Fl W D, wcls_pull_r]

private theorem wcls_focus_wv {H B Fl WV WS D : Mem 64 → Prop} :
    (H ⋆ (B ⋆ ((Fl ⋆ (WV ⋆ WS)) ⋆ D))) = (WV ⋆ (H ⋆ (B ⋆ ((Fl ⋆ WS) ⋆ D)))) := by
  rw [wcls_swap_mid (A := Fl) (B := WV), sep_assoc WV (Fl ⋆ WS) D, wcls_pull_r]

private theorem wcls_focus_ws2 {H B FW Hp4 W2 SR : Mem 64 → Prop} :
    (H ⋆ (B ⋆ (FW ⋆ ((Hp4 ⋆ W2) ⋆ SR)))) = (W2 ⋆ (H ⋆ (B ⋆ (FW ⋆ (Hp4 ⋆ SR))))) := by
  rw [sep_comm Hp4 W2, sep_assoc W2 Hp4 SR, wcls_swap_mid (A := FW) (B := W2), wcls_pull_r]

private theorem wcls_focus_scr {H B FW Hp S R : Mem 64 → Prop} :
    (H ⋆ (B ⋆ (FW ⋆ (Hp ⋆ (S ⋆ R))))) = (S ⋆ (H ⋆ (B ⋆ (FW ⋆ (Hp ⋆ R))))) := by
  rw [wcls_swap_mid (A := Hp) (B := S), wcls_swap_mid (A := FW) (B := S), wcls_pull_r]

private theorem wcls_ld_val {hp : BitVec 64} {c : FullHdrCfg} {hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < vsL.values.length)
    (hm : WclsMem hp c hL vsL F R m) :
    loadVal m i8 (c.values + BitVec.ofNat 64 (i8.bytes * i)) = some (vsL.values[i]'hi) :=
  wcls_ld_arr wcls_focus_val (by decide) hi hm

private theorem wcls_ld_ar {hp : BitVec 64} {c : FullHdrCfg} {hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < vsL.arena.length)
    (hm : WclsMem hp c hL vsL F R m) :
    loadVal m i32 (c.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (vsL.arena[i]'hi) :=
  wcls_ld_arr wcls_focus_ar (by decide) hi hm

private theorem wcls_st_ar {hp : BitVec 64} {c : FullHdrCfg} {hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (v : BitVec 32)
    (hi : i < vsL.arena.length) (hm : WclsMem hp c hL vsL F R m) :
    storeOk m i32 (c.arena + BitVec.ofNat 64 (i32.bytes * i)) ∧
    WclsMem hp c hL (wclsSetAr vsL (vsL.arena.set i v)) F R
      (storeMem m i32 (c.arena + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  wcls_st_arr v wcls_focus_ar wcls_focus_ar (by decide) hi hm

private theorem wcls_ld_fl {hp : BitVec 64} {c : FullHdrCfg} {hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < vsL.flags.length)
    (hm : WclsMem hp c hL vsL F R m) :
    loadVal m i32 (c.flags + BitVec.ofNat 64 (i32.bytes * i)) = some (vsL.flags[i]'hi) :=
  wcls_ld_arr wcls_focus_fl (by decide) hi hm

private theorem wcls_st_fl {hp : BitVec 64} {c : FullHdrCfg} {hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (v : BitVec 32)
    (hi : i < vsL.flags.length) (hm : WclsMem hp c hL vsL F R m) :
    storeOk m i32 (c.flags + BitVec.ofNat 64 (i32.bytes * i)) ∧
    WclsMem hp c hL (wclsSetFl vsL (vsL.flags.set i v)) F R
      (storeMem m i32 (c.flags + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  wcls_st_arr v wcls_focus_fl wcls_focus_fl (by decide) hi hm

private theorem wcls_ld_wv {hp : BitVec 64} {c : FullHdrCfg} {hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < vsL.watch_vec.length)
    (hm : WclsMem hp c hL vsL F R m) :
    loadVal m i32 (c.watch_vec + BitVec.ofNat 64 (i32.bytes * i)) = some (vsL.watch_vec[i]'hi) :=
  wcls_ld_arr wcls_focus_wv (by decide) hi hm

private theorem wcls_ld_ws2 {hp : BitVec 64} {c : FullHdrCfg} {hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < vsL.work_stk2.length)
    (hm : WclsMem hp c hL vsL F R m) :
    loadVal m i32 (c.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) = some (vsL.work_stk2[i]'hi) :=
  wcls_ld_arr wcls_focus_ws2 (by decide) hi hm

private theorem wcls_st_ws2 {hp : BitVec 64} {c : FullHdrCfg} {hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (v : BitVec 32)
    (hi : i < vsL.work_stk2.length) (hm : WclsMem hp c hL vsL F R m) :
    storeOk m i32 (c.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) ∧
    WclsMem hp c hL (wclsSetWs2 vsL (vsL.work_stk2.set i v)) F R
      (storeMem m i32 (c.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  wcls_st_arr v wcls_focus_ws2 wcls_focus_ws2 (by decide) hi hm

private theorem wcls_ld_scr {hp : BitVec 64} {c : FullHdrCfg} {hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat}
    (hi : i < vsL.scratch_buf.length) (hm : WclsMem hp c hL vsL F R m) :
    loadVal m i32 (c.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) =
      some (vsL.scratch_buf[i]'hi) :=
  wcls_ld_arr wcls_focus_scr (by decide) hi hm

private theorem wcls_st_scr {hp : BitVec 64} {c : FullHdrCfg} {hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (v : BitVec 32)
    (hi : i < vsL.scratch_buf.length) (hm : WclsMem hp c hL vsL F R m) :
    storeOk m i32 (c.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) ∧
    WclsMem hp c hL (wclsSetScr vsL (vsL.scratch_buf.set i v)) F R
      (storeMem m i32 (c.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  wcls_st_arr v wcls_focus_scr wcls_focus_scr (by decide) hi hm

private def WclsQPost (F : ElimExtraFrame) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    BveWeakenFrame h0 h' → ArrLensOk h' bveWeakenArrs vs' →
    vs'.values = vs0.values → vs'.level = vs0.level →
    vs'.q_stamp = vs0.q_stamp → vs'.score = vs0.score →
    ScrFrame vs0.scratch_buf vs'.scratch_buf (bveHeapIdx h0) (bveHeapIdx h0 + 1) →
    (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
    ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena →
    Arena.arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena →
    ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
      vs'.arena vs'.watch_vec vs'.watch_stk →
    arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
    (Eq (h'.At hp) ⋆ ArrSet h' bveWeakenArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m'

private def WclsRO (vs0 vsL : ArrVals) : Prop :=
  (vsL.values = vs0.values ∧ vsL.level = vs0.level) ∧
  (vsL.q_stamp = vs0.q_stamp ∧ vsL.score = vs0.score)

private def WclsScr (h0 hL : FullHdr) (vs0 vsL : ArrVals) : Prop :=
  ScrFrame vs0.scratch_buf vsL.scratch_buf (bveHeapIdx h0) (bveHeapIdx h0 + 1) ∧
  (vsL.scratch_buf[bveHeapIdx hL]?.getD 0#32).toNat ≤ hL.cur_vars.toNat

private def WclsAr (F_cur : List (List Nat)) (h0 hL : FullHdr) (vs0 vsL : ArrVals) : Prop :=
  (ArenaClausesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena ∧
   Arena.arenaLargeSrchOk (arenaClauseRefs vsL.arena hL.arena_len.toNat) vsL.arena) ∧
  (ArenaVarsNodup hL.arena_len.toNat vsL.arena ∧
   (ModeWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat hL.wlen.toNat hL.dense_mode
      vsL.arena vsL.watch_vec vsL.watch_stk ∧
    arenaClauseRefs vsL.arena hL.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat))

private def WclsInv (F : ElimExtraFrame) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (hL : FullHdr) (vsL : ArrVals) (mL : Mem 64) : Prop :=
  ((BveWeakenFrame h0 hL ∧ ArrLensOk hL bveWeakenArrs vsL) ∧
   (WclsRO vs0 vsL ∧ WclsScr h0 hL vs0 vsL)) ∧
  (WclsAr F_cur h0 hL vs0 vsL ∧ WclsMem hp h0.cfg hL vsL F R mL)

private theorem wcls_finish {F : ElimExtraFrame} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64} {Q : Post [.bool]}
    (hQ : WclsQPost F F_cur hp h0 vs0 R Q) (ok : Bool)
    (h : WclsInv F F_cur hp h0 vs0 R hL vsL mL) : Q (ok, ()) mL :=
  let h11 := h.1.1; let hro := h.1.2.1; let hsc := h.1.2.2; let har := h.2.1
  hQ ok hL vsL mL h11.1 h11.2 hro.1.1 hro.1.2 hro.2.1 hro.2.2 hsc.1 hsc.2
    har.1.1 har.1.2 har.2.1 har.2.2.1 har.2.2.2 ((wcls_mem_iff h11.1.cfg).mpr h.2.2)

/-! ## 3. Callee Transition Bridges on `WclsInv` -/

private theorem wcls_perm_wb {H F V L A E C : Mem 64 → Prop} :
    (H ⋆ ((F ⋆ ((V ⋆ L) ⋆ (A ⋆ E))) ⋆ C)) = (H ⋆ V ⋆ L ⋆ E ⋆ F ⋆ (A ⋆ C)) := by
  rw [sep_comm A E, ← sep_assoc (V ⋆ L) E A, sep_assoc F _ C, sep_assoc ((V ⋆ L) ⋆ E) A C,
    wcls_swap_mid (A := F) (B := (V ⋆ L) ⋆ E), ← sep_assoc H ((V ⋆ L) ⋆ E) _,
    ← sep_assoc H (V ⋆ L) E, ← sep_assoc H V L, ← sep_assoc (H ⋆ V ⋆ L ⋆ E) F _]

private theorem wcls_perm_wc {H F V L A E C : Mem 64 → Prop} :
    (H ⋆ ((F ⋆ ((V ⋆ L) ⋆ (A ⋆ E))) ⋆ C)) = (H ⋆ V ⋆ L ⋆ A ⋆ E ⋆ F ⋆ C) := by
  rw [sep_comm F _, sep_assoc ((V ⋆ L) ⋆ (A ⋆ E)) F C, ← sep_assoc H _ _,
    ← sep_assoc H (V ⋆ L) (A ⋆ E), ← sep_assoc H V L, ← sep_assoc (H ⋆ V ⋆ L) A E,
    ← sep_assoc _ F C]

private theorem wcls_perm_db {H F VAE Fl WV WS D : Mem 64 → Prop} :
    (H ⋆ ((F ⋆ VAE) ⋆ ((Fl ⋆ (WV ⋆ WS)) ⋆ D))) = (H ⋆ Fl ⋆ WV ⋆ WS ⋆ F ⋆ (VAE ⋆ D)) := by
  rw [sep_assoc F VAE _, wcls_swap_mid (A := VAE) (B := Fl ⋆ (WV ⋆ WS)),
    wcls_swap_mid (A := F) (B := Fl ⋆ (WV ⋆ WS)), ← sep_assoc H _ _,
    ← sep_assoc H Fl (WV ⋆ WS), ← sep_assoc (H ⋆ Fl) WV WS, ← sep_assoc _ F _]

private theorem wcls_perm_dec {H F VAE C : Mem 64 → Prop} :
    (H ⋆ ((F ⋆ VAE) ⋆ C)) = (H ⋆ F ⋆ (VAE ⋆ C)) := by
  rw [sep_assoc F VAE C, ← sep_assoc H F _]

private theorem wcls_perm_push {H F VAE Fl WV WS QS Sc W1 SS W2 SR : Mem 64 → Prop} :
    (H ⋆ ((F ⋆ VAE) ⋆ ((Fl ⋆ (WV ⋆ WS)) ⋆ (((((QS ⋆ Sc) ⋆ W1) ⋆ SS) ⋆ W2) ⋆ SR)))) =
      (H ⋆ WV ⋆ WS ⋆ QS ⋆ Sc ⋆ W1 ⋆ SS ⋆ W2 ⋆ F ⋆ (VAE ⋆ (Fl ⋆ SR))) := by
  let W := WV ⋆ WS; let Hp := QS ⋆ Sc ⋆ W1 ⋆ SS ⋆ W2
  rw [sep_comm Fl W, sep_assoc W Fl _, wcls_swap_mid (A := Fl) (B := Hp), ← sep_assoc W Hp _,
    sep_assoc F VAE _, wcls_swap_mid (A := VAE) (B := W ⋆ Hp),
    wcls_swap_mid (A := F) (B := W ⋆ Hp), ← sep_assoc H (W ⋆ Hp) _,
    ← sep_assoc H W Hp, ← sep_assoc H WV WS, ← sep_assoc (H ⋆ WV ⋆ WS) _ W2,
    ← sep_assoc (H ⋆ WV ⋆ WS) _ SS, ← sep_assoc (H ⋆ WV ⋆ WS) _ W1,
    ← sep_assoc (H ⋆ WV ⋆ WS) QS Sc, ← sep_assoc _ F _]

private theorem wcls_mem_wb {hp : BitVec 64} {hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} :
    WclsMem hp hL.cfg hL vsL F R m ↔
      (Eq (hL.At hp) ⋆ array (t := i8) hL.values vsL.values ⋆ array (t := i32) hL.level vsL.level ⋆
        array (t := i32) hL.extend_stk vsL.extend_stk ⋆ F hp hL ⋆ WclsWBFrame hL.cfg vsL R) m :=
  Iff.of_eq (congrFun wcls_perm_wb m)

private theorem wcls_mem_wc {hp : BitVec 64} {hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} :
    WclsMem hp hL.cfg hL vsL F R m ↔
      (Eq (hL.At hp) ⋆ array (t := i8) hL.values vsL.values ⋆ array (t := i32) hL.level vsL.level ⋆
        array (t := i32) hL.arena vsL.arena ⋆ array (t := i32) hL.extend_stk vsL.extend_stk ⋆
        F hp hL ⋆ WclsWCFrame hL.cfg vsL R) m :=
  Iff.of_eq (congrFun wcls_perm_wc m)

private theorem wcls_mem_db {hp : BitVec 64} {hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} :
    WclsMem hp hL.cfg hL vsL F R m ↔
      (Eq (hL.At hp) ⋆ array (t := i32) hL.flags vsL.flags ⋆
        array (t := i32) hL.watch_vec vsL.watch_vec ⋆ array (t := i32) hL.watch_stk vsL.watch_stk ⋆
        F hp hL ⋆ WclsDBFrame hL.cfg vsL R) m :=
  Iff.of_eq (congrFun wcls_perm_db m)

private theorem wcls_mem_dec {hp : BitVec 64} {c : FullHdrCfg} {hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} :
    WclsMem hp c hL vsL F R m ↔ (Eq (hL.At hp) ⋆ F hp hL ⋆ WclsDecFrame c vsL R) m :=
  Iff.of_eq (congrFun wcls_perm_dec m)

private theorem wcls_mem_push {hp : BitVec 64} {hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} :
    WclsMem hp hL.cfg hL vsL F R m ↔
      (Eq (hL.At hp) ⋆ array (t := i32) hL.watch_vec vsL.watch_vec ⋆
        array (t := i32) hL.watch_stk vsL.watch_stk ⋆ array (t := i32) hL.q_stamp vsL.q_stamp ⋆
        array64 hL.score vsL.score ⋆ array (t := i32) hL.work_stk1 vsL.work_stk1 ⋆
        array64 hL.sim_sig vsL.sim_sig ⋆ array (t := i32) hL.work_stk2 vsL.work_stk2 ⋆ F hp hL ⋆
        WclsPushFrame hL.cfg vsL R) m :=
  Iff.of_eq (congrFun wcls_perm_push m)

private theorem wcls_arrLens_set1 {h h' : FullHdr} {vs : ArrVals} (hcfg : h.CfgEq h')
    (hl : ArrLensOk h bveWeakenArrs vs) (a : ArrayFieldTag) (xs : List (Val a.elemTy))
    (hxs : xs.length = expectedArrLen h a) : ArrLensOk h' bveWeakenArrs (vs.set a xs) :=
  arrLensOk_congr_hdr hcfg (elim_arrLensOk_set hl a xs hxs)

private theorem wcls_inv_upd_ws2 {F : ElimExtraFrame} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h h2 : FullHdr} {vs vs2 : ArrVals} {R : Mem 64 → Prop} {m2 m' : Mem 64}
    {ws2' : List (BitVec 32)} (hi : WclsInv F F_cur hp h vs R h2 vs2 m2)
    (hlen : ws2'.length = vs2.work_stk2.length)
    (hm' : WclsMem hp h.cfg h2 (wclsSetWs2 vs2 ws2') F R m') :
    WclsInv F F_cur hp h vs R h2 (wclsSetWs2 vs2 ws2') m' :=
  let h11 := hi.1.1
  ⟨⟨⟨h11.1, (wclsSetWs2_eq vs2 ws2').symm ▸ elim_arrLensOk_set h11.2 .work_stk2 ws2'
      (hlen.trans (h11.2 .work_stk2 (by decide)))⟩, hi.1.2⟩, ⟨hi.2.1, hm'⟩⟩

private theorem wcls_weakenBin_call {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {blk_lit ot : BitVec 32} {h hL : FullHdr} {vs vsL : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {mL : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont [.bool]}
    (hb : BveWeakenBounds h) (hWb : Γ.Has "kissat_weaken_binary" (weakenBinarySpecWith F))
    (hi : WclsInv F F_cur hp h vs R hL vsL mL)
    (hk : ∀ ok h1 vs1 m1, WclsInv F F_cur hp h vs R h1 vs1 m1 → wp Γ Q X (k (ok, ())) m1) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_weaken_binary"
      (.var hp, .var blk_lit, .var ot, ()) k) mL := by
  have hfr := hi.1.1.1; have hl := hi.1.1.2
  have hmv : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hec : hL.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr.cfg
  refine wp_call_of_spec _ _ (hWb _ mL _ X ?_)
  dsimp only [weakenBinarySpecWith, vals, Arg.val]
  refine ⟨hL, vsL.values, vsL.level, vsL.extend_stk, WclsWBFrame hL.cfg vsL R,
    ⟨hl .values (by decide), hl .level (by decide), hl .extend_stk (by decide), hfr.extend_len_le,
     by rw [hfr.cur_vars, hmv]; exact hb.cur_vars_le,
     hmv.symm ▸ Nat.lt_trans hb.max_vars_lt (by decide),
     hec.symm ▸ Nat.lt_trans hb.extend_cap_lt (by decide)⟩,
    wcls_mem_wb.mp (hfr.cfg.symm ▸ hi.2.2), fun ok el' ext' m1 hext' hel' _ hm1 => ?_⟩
  exact hk ok (hL.set_extend_len el') (wclsSetExt vsL ext') m1
    ⟨⟨⟨hfr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hel', rfl⟩,
       (wclsSetExt_eq vsL ext').symm ▸ wcls_arrLens_set1 rfl hl .extend_stk ext'
         (hext'.trans (hl .extend_stk (by decide)))⟩,
      hi.1.2⟩, ⟨hi.2.1, hfr.cfg ▸ wcls_mem_wb.mpr hm1⟩⟩

private theorem wcls_delBin_call {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {hp : BitVec 64} {blk_lit ot : BitVec 32} {h hL : FullHdr}
    {vs vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post τ} {X : XPost} {mL : Mem 64}
    {k : Tup Val [] → Expr Val Cont τ}
    (hb : BveWeakenBounds h) (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F))
    (hi : WclsInv F F_cur hp h vs R hL vsL mL)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat) (hot : ot.toNat < 2 * h.cur_vars.toNat)
    (hk : ∀ h2 vs2 m2, WclsInv F F_cur hp h vs R h2 vs2 m2 → wp Γ Q X (k ()) m2) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := []) "kissat_delete_binary"
      (.var hp, .var blk_lit, .var ot, ()) k) mL := by
  have hfr := hi.1.1.1; have hl := hi.1.1.2; have har := hi.2.1; have hwat := har.2.2.1
  have hmv : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hwc : hL.wcap = h.wcap := congrArg FullHdrCfg.wcap hfr.cfg
  refine wp_call_of_spec _ _ (hDb _ mL _ X ?_)
  dsimp only [deleteBinarySpecWith, vals, Arg.val]
  refine ⟨hL, vsL.flags, vsL.watch_vec, vsL.watch_stk, WclsDBFrame hL.cfg vsL R,
    hmv.symm ▸ hb.max_vars_lt, hwc.symm ▸ hb.wcap_lt,
    by rw [hfr.cur_vars, hmv]; exact hb.cur_vars_le, by rw [hfr.wlen, hwc]; exact hb.wlen_le,
    hl .flags (by decide), hl .watch_vec (by decide), hl .watch_stk (by decide),
    modeWatchesInv_layout hwat,
    hmv.symm ▸ Nat.lt_of_lt_of_le hblk (Nat.mul_le_mul_left 2 hb.cur_vars_le),
    hmv.symm ▸ Nat.lt_of_lt_of_le hot (Nat.mul_le_mul_left 2 hb.cur_vars_le),
    wcls_mem_db.mp (hfr.cfg.symm ▸ hi.2.2),
    fun wu' nb' fl' wvec' wstk' m2 hfl' hwv' hws' _ hmw_pres hm2 => ?_⟩
  let h2 := (hL.set_wusable wu').set_num_binary nb'
  exact hk h2 (wclsSetDelBin vsL fl' wvec' wstk') m2
    ⟨⟨⟨hfr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hfr.extend_len_le, rfl⟩,
       (wclsSetDelBin_eq vsL fl' wvec' wstk').symm ▸ arrLensOk_congr_hdr (rfl : hL.CfgEq h2)
         (elim_arrLensOk_set (elim_arrLensOk_set (elim_arrLensOk_set hl .flags fl' hfl')
           .watch_vec wvec' hwv') .watch_stk wstk' hws')⟩,
      hi.1.2⟩,
     ⟨⟨har.1, ⟨har.2.1, ⟨hmw_pres F_cur hL.arena_len.toNat vsL.arena hwat, har.2.2.2⟩⟩⟩,
      hfr.cfg ▸ wcls_mem_db.mpr hm2⟩⟩

private theorem wcls_weakenCls_call {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {blk_lit crW : BitVec 32} {h hL : FullHdr} {vs vsL : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {mL : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont [.bool]}
    (hb : BveWeakenBounds h) (hWc : Γ.Has "kissat_weaken_clause" (weakenClauseSpecWith F))
    (hi : WclsInv F F_cur hp h vs R hL vsL mL)
    (hk : ∀ ok el' ext' m1,
      WclsInv F F_cur hp h vs R (hL.set_extend_len el') (wclsSetExt vsL ext') m1 →
      wp Γ Q X (k (ok, ())) m1) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_weaken_clause"
      (.var hp, .var blk_lit, .var crW, ()) k) mL := by
  have hfr := hi.1.1.1; have hl := hi.1.1.2
  have hmv : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hac : hL.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfr.cfg
  have hec : hL.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr.cfg
  refine wp_call_of_spec _ _ (hWc _ mL _ X ?_)
  dsimp only [weakenClauseSpecWith, vals, Arg.val]
  refine ⟨hL, vsL.values, vsL.level, vsL.arena, vsL.extend_stk, WclsWCFrame hL.cfg vsL R,
    ⟨⟨hl .values (by decide), hl .level (by decide), hl .extend_stk (by decide), hfr.extend_len_le,
      by rw [hfr.cur_vars, hmv]; exact hb.cur_vars_le,
      hmv.symm ▸ Nat.lt_trans hb.max_vars_lt (by decide),
      hec.symm ▸ Nat.lt_trans hb.extend_cap_lt (by decide)⟩,
     hl .arena (by decide), by rw [hfr.arena_len, hac]; exact hb.arena_len_le,
     hac.symm ▸ Nat.lt_trans hb.arena_cap_lt (by decide)⟩,
    wcls_mem_wc.mp (hfr.cfg.symm ▸ hi.2.2), fun ok el' ext' m1 hext' hel' _ hm1 => ?_⟩
  exact hk ok el' ext' m1
    ⟨⟨⟨hfr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hel', rfl⟩,
       (wclsSetExt_eq vsL ext').symm ▸ wcls_arrLens_set1 rfl hl .extend_stk ext'
         (hext'.trans (hl .extend_stk (by decide)))⟩,
      hi.1.2⟩, ⟨hi.2.1, hfr.cfg ▸ wcls_mem_wc.mpr hm1⟩⟩

private theorem wcls_dec_call {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {hp : BitVec 64} {hdrW : BitVec 32} {h h1 : FullHdr}
    {vs vs1 : ArrVals} {R : Mem 64 → Prop} {Q : Post τ} {X : XPost} {m1 : Mem 64}
    {k : Tup Val [] → Expr Val Cont τ}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hi : WclsInv F F_cur hp h vs R h1 vs1 m1)
    (hk : ∀ m2, WclsMem hp h.cfg (decClauseCountHdr h1 hdrW) vs1 F R m2 → wp Γ Q X (k ()) m2) :
    wp Γ Q X (.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
      (.var hp, .var hdrW, ()) k) m1 := by
  refine wp_call_of_spec _ _ (hDec _ m1 _ X ?_)
  dsimp only [decClauseCountSpecWith, vals, Arg.val]
  exact ⟨h1, WclsDecFrame h.cfg vs1 R, wcls_mem_dec.mp hi.2.2,
    fun m2 hm2 => hk m2 (wcls_mem_dec.mpr hm2)⟩

private theorem wcls_push_call {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    {R : Mem 64 → Prop} {mL m1 : Mem 64} {hidx ov : BitVec 32} {fl1 : List (BitVec 32)}
    {k : Tup Val [i64] → Expr Val Cont τ} {Q : Post τ} {X : XPost}
    (hb : BveWeakenBounds h0) (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hi : WclsInv F F_cur hp h0 vs0 R hL vsL mL) (hhidx : hidx.toNat = bveHeapIdx h0)
    (hsc_lt : hidx.toNat < vsL.scratch_buf.length)
    (hm1 : WclsMem hp h0.cfg hL (wclsSetFl vsL fl1) F R m1)
    (hK : ∀ hlen' ws1' ss' m2, hlen'.toNat ≤ hL.cur_vars.toNat →
      ws1'.length = 2 * hL.max_vars.toNat → ss'.length = hL.max_vars.toNat →
      WclsMem hp h0.cfg hL (wclsSetPushPre vsL fl1 ws1' ss') F R m2 →
      wp Γ Q X (k (hlen', ())) m2) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_elim_heap_push"
      (.var hp, .var ((vsL.scratch_buf[hidx.toNat]'hsc_lt).setWidth 64), .var ov, ()) k) m1 := by
  have hfr := hi.1.1.1; have hl := hi.1.1.2; have hwat := hi.2.1.2.2.1
  have hmv : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hwc : hL.wcap = h0.wcap := congrArg FullHdrCfg.wcap hfr.cfg
  have hcur_le : ((vsL.scratch_buf[hidx.toNat]'hsc_lt).setWidth 64).toNat ≤ hL.cur_vars.toNat := by
    have hhi := hi.1.2.2.2
    rw [wcls_bveHeapIdx_eq hfr.cfg, ← hhidx, List.getElem?_eq_getElem hsc_lt,
      Option.getD_some] at hhi
    rw [wcls_z64]; exact hhi
  refine wp_call_of_spec _ _ (hPush _ m1 _ X ?_)
  dsimp only [elimHeapPushSpecWith, vals, Arg.val]
  exact ⟨hL, vsL.watch_vec, vsL.watch_stk, vsL.q_stamp, vsL.work_stk1, vsL.work_stk2,
    vsL.score, vsL.sim_sig, WclsPushFrame hL.cfg (wclsSetFl vsL fl1) R,
    ⟨⟨hmv.symm ▸ hb.max_vars_lt, hwc.symm ▸ hb.wcap_lt,
      by rw [hfr.cur_vars, hmv]; exact hb.cur_vars_le, by rw [hfr.wlen, hwc]; exact hb.wlen_le,
      hl .watch_vec (by decide), hl .watch_stk (by decide), hl .q_stamp (by decide),
      hl .score (by decide)⟩,
     ⟨hmv.symm ▸ hb.max_vars_lt, by rw [hfr.cur_vars, hmv]; exact hb.cur_vars_le,
      hl .work_stk1 (by decide), hl .sim_sig (by decide)⟩⟩,
    hl .work_stk2 (by decide), modeWatchesInv_layout hwat,
    wcls_mem_push.mp (hfr.cfg.symm ▸ hm1),
    fun hlen' ws1' ss' m2 hws1' hss' hbd hm2 =>
      hK hlen' ws1' ss' m2 (hbd hcur_le) hws1' hss' (hfr.cfg ▸ wcls_mem_push.mpr hm2)⟩

private theorem wcls_inv_after_push {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop}
    {mL m2 : Mem 64} {hidx : BitVec 32} {hlen' : BitVec 64}
    {fl1 ws1' : List (BitVec 32)} {ss' : List (BitVec 64)}
    (hb : BveWeakenBounds h0) (hi : WclsInv F F_cur hp h0 vs0 R hL vsL mL)
    (hhidx : hidx.toNat = bveHeapIdx h0) (hfl1_len : fl1.length = vsL.flags.length)
    (hws1' : ws1'.length = 2 * hL.max_vars.toNat) (hss' : ss'.length = hL.max_vars.toNat)
    (hbd : hlen'.toNat ≤ hL.cur_vars.toNat)
    (hm2 : WclsMem hp h0.cfg hL
      (wclsSetScr (wclsSetPushPre vsL fl1 ws1' ss')
        (vsL.scratch_buf.set hidx.toNat (hlen'.setWidth 32))) F R m2) :
    WclsInv F F_cur hp h0 vs0 R hL
      (wclsSetScr (wclsSetPushPre vsL fl1 ws1' ss')
        (vsL.scratch_buf.set hidx.toNat (hlen'.setWidth 32))) m2 := by
  have hfr := hi.1.1.1; have hl := hi.1.1.2
  have hscr_len : vsL.scratch_buf.length = h0.scratch_cap.toNat :=
    (hl .scratch_buf (by decide)).trans
      (congrArg BitVec.toNat (congrArg FullHdrCfg.scratch_cap hfr.cfg))
  have hlt : bveHeapIdx h0 < vsL.scratch_buf.length := hscr_len.symm ▸ wcls_bveHeapIdx_lt hb
  have hlen_lt32 : hlen'.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hbd (hfr.cur_vars.symm ▸
    Nat.lt_of_le_of_lt hb.cur_vars_le (Nat.lt_trans hb.max_vars_lt (by decide)))
  have hhi' : ((vsL.scratch_buf.set hidx.toNat (hlen'.setWidth 32))[bveHeapIdx hL]?.getD
      0#32).toNat ≤ hL.cur_vars.toNat := by
    rw [wcls_bveHeapIdx_eq hfr.cfg, hhidx, List.getElem?_set_self hlt, Option.getD_some,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlen_lt32]
    exact hbd
  let vsP := wclsSetPushPre vsL fl1 ws1' ss'
  let scr1 := vsL.scratch_buf.set hidx.toNat (hlen'.setWidth 32)
  have hlP : ArrLensOk hL bveWeakenArrs (wclsSetPushPre vsL fl1 ws1' ss') :=
    (wclsSetPushPre_eq vsL fl1 ws1' ss').symm ▸
    elim_arrLensOk_set (elim_arrLensOk_set
      (elim_arrLensOk_set hl .flags fl1 (hfl1_len.trans (hl .flags (by decide))))
      .work_stk1 ws1' hws1') .sim_sig ss' hss'
  exact ⟨⟨⟨hfr, (wclsSetScr_eq vsP scr1).symm ▸ elim_arrLensOk_set hlP .scratch_buf scr1
      (List.length_set.trans (hl .scratch_buf (by decide)))⟩,
     ⟨hi.1.2.1, ⟨by rw [hhidx]; exact wcls_scrFrame_set hi.1.2.2.1, hhi'⟩⟩⟩,
    ⟨hi.2.1, hm2⟩⟩

private theorem wcls_after_mark_garb {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h h1 : FullHdr} {vs vs1 : ArrVals} {R : Mem 64 → Prop} {m1 m3 : Mem 64}
    {cr : Nat} {hdrW sz : BitVec 32} (hF : ElimFrameOk F)
    (hi1 : WclsInv F F_cur hp h vs R h1 vs1 m1)
    (href1 : cr ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hw_ar : cr < vs1.arena.length) (hal_bd : h1.arena_len.toNat ≤ vs1.arena.length)
    (hhdr : hdrW = vs1.arena[cr]'hw_ar)
    (hm3 : WclsMem hp h.cfg ((decClauseCountHdr h1 hdrW).set_arena_garbage
      ((decClauseCountHdr h1 hdrW).arena_garbage + 3#64 + sz.setWidth 64))
      (wclsSetAr vs1 (vs1.arena.set cr (hdrW ||| 0x00080000#32))) F R m3) :
    WclsInv F F_cur hp h vs R ((decClauseCountHdr h1 hdrW).set_arena_garbage
      ((decClauseCountHdr h1 hdrW).arena_garbage + 3#64 + sz.setWidth 64))
      (wclsSetAr vs1 (vs1.arena.set cr (hdrW ||| 0x00080000#32))) m3 := by
  have hfr1 := hi1.1.1.1; have hl1 := hi1.1.1.2; have har1 := hi1.2.1
  let h2 := decClauseCountHdr h1 hdrW
  let h3 := h2.set_arena_garbage (h2.arena_garbage + 3#64 + sz.setWidth 64)
  let ar1 := vs1.arena.set cr (hdrW ||| 0x00080000#32)
  have hfr2 := wcls_frame_dec (hdr := hdrW) hfr1
  have hfr3 : BveWeakenFrame h h3 := hfr2.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, hfr2.extend_len_le, rfl⟩
  have hmg := arenaClausesInv_markGarb hal_bd har1.1.1 href1
  have har1_eq : (wclsSetAr vs1 ar1).arena =
      vs1.arena.set cr (arenaHdr vs1.arena cr ||| 0x00080000#32) := by
    dsimp only [wclsSetAr, ar1]; unfold arenaHdr
    rw [List.getElem?_eq_getElem hw_ar, Option.getD_some, ← hhdr]
  have hcv3 : h3.cur_vars = h1.cur_vars := hfr3.cur_vars.trans hfr1.cur_vars.symm
  have hal3 : h3.arena_len = h1.arena_len := hfr3.arena_len.trans hfr1.arena_len.symm
  have hwl3 : h3.wlen = h1.wlen := hfr3.wlen.trans hfr1.wlen.symm
  have hdm3 : h3.dense_mode = h1.dense_mode := hfr3.dense_mode.trans hfr1.dense_mode.symm
  have hl2 := arrLensOk_congr_hdr (wcls_dec_cfg h1 hdrW) hl1
  have _ := hF
  exact ⟨⟨⟨hfr3, (wclsSetAr_eq vs1 ar1).symm ▸ arrLensOk_congr_hdr (rfl : h2.CfgEq h3)
      (elim_arrLensOk_set hl2 .arena ar1 (List.length_set.trans (hl2 .arena (by decide))))⟩,
     ⟨hi1.1.2.1, ⟨hi1.1.2.2.1,
       by rw [wcls_bveHeapIdx_eq hfr3.cfg, ← wcls_bveHeapIdx_eq hfr1.cfg, hcv3]
          exact hi1.1.2.2.2⟩⟩⟩,
    ⟨⟨⟨by rw [hcv3, hal3, har1_eq]; exact hmg.2.1,
       by rw [hal3, har1_eq]; exact arenaLargeSrchOk_markGarb hal_bd har1.1.1 href1 har1.1.2⟩,
      ⟨by rw [hal3, har1_eq]; exact hmg.2.2.1 har1.2.1,
       ⟨by rw [hcv3, hal3, hwl3, hdm3]
           exact modeWatchesInv_with_refs har1.2.2.1
             (fun r hr => by rw [har1_eq, hmg.1]; exact hr),
        by rw [hal3, har1_eq, hmg.1]; exact har1.2.2.2⟩⟩⟩, hm3⟩⟩

/-! ## 4. Modular C0 Sub-Expression ASTs & Sub-Proofs -/

private def wclsOccDecSubExpr {τ : List Ty} (occ_p : BitVec 64)
    (lit old_l new_l : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  .let_ ⟨.cmp .ult i32 .bool rfl, (.var new_l, .var old_l, ())⟩ fun p =>
  .jnz (.var p.1)
    (.let_ ⟨.sub i32, (.var old_l, .var new_l, ())⟩ fun pd =>
     .let_ ⟨.zext 32 64, (.var lit, ())⟩ fun p1 =>
     .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
     .let_ ⟨.add i64, (.var occ_p, .var p2.1, ())⟩ fun p3 =>
     .group (sig := [[i32]]) (fun _ => Blocks.cons (fun pv =>
       .store (.var pv.1) (.var p3.1) (.jump J ())) Blocks.nil) fun Js =>
     wclsLd32Z occ_p lit fun ld0 =>
     .let_ ⟨.cmp .ugt i32 .bool rfl, (.var ld0, .var pd.1, ())⟩ fun p7 =>
     .jnz (.var p7.1) (wclsLd32Z occ_p lit fun ld1 =>
       .let_ ⟨.sub i32, (.var ld1, .var pd.1, ())⟩ fun p11 => .jump Js.1 (.var p11.1, ()))
       (.jump Js.1 (.imm 0, ())))
    (.jump J ())

private def wclsOccDecBinExpr {τ : List Ty} (hp wvec_p : BitVec 64)
    (blk_lit ot old_b old_o : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  wclsLd64 hp 1136#64 fun ld =>
  .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld, .imm 1, ())⟩ fun p1 =>
  .jnz (.var p1.1)
    (wclsLd64 hp 856#64 fun occ_p => wclsLdWsize wvec_p blk_lit fun new_b =>
     .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
       .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump J ()) Blocks.nil) fun Jo =>
       .let_ ⟨.cmp .ne i32 .bool rfl, (.var ot, .var blk_lit, ())⟩ fun p9 =>
       .jnz (.var p9.1) (wclsLdWsize wvec_p ot fun new_o =>
         .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Jo.1 ()) Blocks.nil)
           fun Jo2 => wclsOccDecSubExpr occ_p ot old_o new_o Jo2.1)
         (.jump Jo.1 ())) Blocks.nil) fun Jb =>
     wclsOccDecSubExpr occ_p blk_lit old_b new_b Jb.1)
    (.jump J ())

private def wclsPushHeapExpr {τ : List Ty} (hp scr_p : BitVec 64) (v hidx : BitVec 32)
    (J : Cont []) : Expr Val Cont τ :=
  .let_ ⟨.zext 32 64, (.var hidx, ())⟩ fun p28 =>
  .let_ ⟨.mul i64, (.var p28.1, .imm 4, ())⟩ fun p29 =>
  .let_ ⟨.add i64, (.var scr_p, .var p29.1, ())⟩ fun p30 =>
  wclsLd32Z scr_p hidx fun ld4 =>
  .let_ ⟨.zext 32 64, (.var ld4, ())⟩ fun p34 =>
  .call (as := [i64, i64, i32]) (bs := [i64]) "kissat_elim_heap_push"
    (.var hp, .var p34.1, .var v, ()) fun p35 =>
  .let_ ⟨.trunc 64 32, (.var p35.1, ())⟩ fun p36 =>
  .store (.var p36.1) (.var p30.1) (.jump J ())

private def wclsPushCandExpr {τ : List Ty} (hp fl_p vals_p scr_p cv : BitVec 64)
    (v bv hidx : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  .let_ ⟨.zext 32 64, (.var v, ())⟩ fun p0 =>
  .let_ ⟨.cmp .ult i64 .bool rfl, (.var p0.1, .var cv, ())⟩ fun p1 =>
  .jnz (.var p1.1)
    (.let_ ⟨.cmp .ne i32 .bool rfl, (.var v, .var bv, ())⟩ fun p2 =>
     .jnz (.var p2.1) (wclsLd32Z fl_p v fun ld0 =>
       .let_ ⟨.and i32, (.var ld0, .imm 1, ())⟩ fun p6 =>
       .let_ ⟨.cmp .ne i32 .bool rfl, (.var p6.1, .imm 0, ())⟩ fun p7 =>
       .jnz (.var p7.1) (wclsLd32Z fl_p v fun ld1 =>
         .let_ ⟨.and i32, (.var ld1, .imm 2, ())⟩ fun p11 =>
         .let_ ⟨.cmp .eq i32 .bool rfl, (.var p11.1, .imm 0, ())⟩ fun p12 =>
         .jnz (.var p12.1)
           (wclsJnzVal0Expr vals_p v
             (wclsOrFl16Expr fl_p v (wclsPushHeapExpr hp scr_p v hidx J)) (.jump J ()))
           (.jump J ())) (.jump J ())) (.jump J ())) (.jump J ())

private def wclsLargeLoopExpr {τ : List Ty} (hp ar_p fl_p vals_p scr_p cv : BitVec 64)
    (crW sz bv hidx : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  .group (sig := [[i32]]) (fun Js => Blocks.cons (fun j =>
    .let_ ⟨.cmp .ult i32 .bool rfl, (.var j.1, .var sz, ())⟩ fun p0 =>
    .jnz (.var p0.1)
      (.let_ ⟨.zext 32 64, (.var crW, ())⟩ fun p1 =>
       .let_ ⟨.add i64, (.var p1.1, .imm 3, ())⟩ fun p2 =>
       .let_ ⟨.zext 32 64, (.var j.1, ())⟩ fun p3 =>
       .let_ ⟨.add i64, (.var p2.1, .var p3.1, ())⟩ fun p4 =>
       .let_ ⟨.mul i64, (.var p4.1, .imm 4, ())⟩ fun p5 =>
       .let_ ⟨.add i64, (.var ar_p, .var p5.1, ())⟩ fun p6 => .load i32 (.var p6.1) fun ld =>
       .let_ ⟨.lshr i32, (.var ld, .imm 1, ())⟩ fun p7 =>
       .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
         .let_ ⟨.add i32, (.var j.1, .imm 1, ())⟩ fun p8 => .jump Js.1 (.var p8.1, ()))
         Blocks.nil) fun Js2 => wclsPushCandExpr hp fl_p vals_p scr_p cv p7.1 bv hidx Js2.1)
      (.jump J ())) Blocks.nil) fun Js => .jump Js.1 (.imm 0, ())

private def wclsMarkGarbExpr (hp ar fl vals scr cv : BitVec 64)
    (bv hidx w whdr : BitVec 32) (Jl : Cont []) : Expr Val Cont [.bool] :=
  wclsMarkArExpr ar w whdr fun sz =>
    wclsAddGarbExpr hp sz (wclsLargeLoopExpr hp ar fl vals scr cv w sz bv hidx Jl)

private def wclsBinExpr (hp fl vals scr cv : BitVec 64) (blk_lit bv hidx w : BitVec 32)
    (Jn : Cont []) : Expr Val Cont [.bool] :=
  .let_ ⟨.and i32, (.var w, .imm 0x7FFFFFFF#32, ())⟩ fun ot =>
  .call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_weaken_binary"
    (.var hp, .var blk_lit, .var ot.1, ()) fun ok =>
  .jnz (.var ok.1)
    (wclsLd64 hp 104#64 fun wvec =>
     wclsLdWsize wvec blk_lit fun old_b => wclsLdWsize wvec ot.1 fun old_o =>
     .call (as := [i64, i32, i32]) (bs := []) "kissat_delete_binary"
       (.var hp, .var blk_lit, .var ot.1, ()) fun _ =>
     .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
       .let_ ⟨.lshr i32, (.var ot.1, .imm 1#32, ())⟩ fun ov =>
       .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Jn ()) Blocks.nil)
         fun Js => wclsPushCandExpr hp fl vals scr cv ov.1 bv hidx Js.1) Blocks.nil)
       fun Jb => wclsOccDecBinExpr hp wvec blk_lit ot.1 old_b old_o Jb.1)
    (.ret (.imm false, ()))

private def wclsLargeExpr (hp ar fl vals scr cv : BitVec 64) (blk_lit bv hidx w : BitVec 32)
    (Jn : Cont []) : Expr Val Cont [.bool] :=
  wclsLd32Z ar w fun whdr =>
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Jn ()) Blocks.nil) fun Jl =>
  .let_ ⟨.and i32, (.var whdr, .imm 0x00080000#32, ())⟩ fun wg =>
  .let_ ⟨.cmp .eq i32 .bool rfl, (.var wg.1, .imm 0#32, ())⟩ fun cg =>
  .jnz (.var cg.1)
    (.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_weaken_clause"
      (.var hp, .var blk_lit, .var w, ()) fun ok =>
     .jnz (.var ok.1)
       (.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
         (.var hp, .var whdr, ()) fun _ =>
        wclsMarkGarbExpr hp ar fl vals scr cv bv hidx w whdr Jl.1)
       (.ret (.imm false, ())))
    (.jump Jl.1 ())

private def wclsEntryExpr (hp : BitVec 64) (blk_lit : BitVec 32)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 32 → BitVec 32 → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  wclsLd64 hp 920#64 fun scr => wclsLd64 hp 112#64 fun ar =>
  wclsLd64 hp 800#64 fun fl => wclsLd64 hp 64#64 fun vals => wclsLd64 hp 776#64 fun cv =>
  .group (sig := [[i32]]) (fun _ => Blocks.cons (fun ph =>
    .let_ ⟨.lshr i32, (.var blk_lit, .imm 1#32, ())⟩ fun bv =>
    k scr ar fl vals cv ph.1 bv.1) Blocks.nil) fun Jh =>
  wclsLd64 hp 928#64 fun sc =>
  .let_ ⟨.cmp .uge i64 .bool rfl, (.var sc, .imm 16384#64, ())⟩ fun c16 =>
  .jnz (.var c16.1) (.jump Jh.1 (.imm 4133#32, ())) (.jump Jh.1 (.imm 1059#32, ()))

private def wclsMainExpr (hp : BitVec 64) (blk_lit off cnt : BitVec 32) : Expr Val Cont [.bool] :=
  wclsEntryExpr hp blk_lit fun scr ar fl vals cv hidx bv =>
  .group (sig := [[i32]]) (fun Jlp => Blocks.cons (fun pi =>
    .let_ ⟨.cmp .ult i32 .bool rfl, (.var pi.1, .var cnt, ())⟩ fun ci =>
    .jnz (.var ci.1)
      (.let_ ⟨.add i32, (.var off, .var pi.1, ())⟩ fun oi =>
       wclsLd32Z scr oi.1 fun w =>
       .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
         .let_ ⟨.add i32, (.var pi.1, .imm 1#32, ())⟩ fun ni => .jump Jlp.1 (.var ni.1, ()))
         Blocks.nil) fun Jn =>
       .let_ ⟨.and i32, (.var w, .imm 0x80000000#32, ())⟩ fun wb =>
       .let_ ⟨.cmp .ne i32 .bool rfl, (.var wb.1, .imm 0#32, ())⟩ fun cb =>
       .jnz (.var cb.1) (wclsBinExpr hp fl vals scr cv blk_lit bv hidx w Jn.1)
         (wclsLargeExpr hp ar fl vals scr cv blk_lit bv hidx w Jn.1))
      (.ret (.imm true, ()))) Blocks.nil) fun Jlp => .jump Jlp.1 (.imm 0#32, ())

private theorem wcls_entry_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {hp : BitVec 64}
    {blk_lit : BitVec 32} {h : FullHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ hidx : BitVec 32, hidx.toNat = bveHeapIdx h →
      wp Γ Q X (k h.scratch_buf h.arena h.flags h.values h.cur_vars hidx
        (blk_lit >>> (1 : Nat))) m) :
    wp Γ Q X (wclsEntryExpr hp blk_lit k) m := by
  dsimp only [wclsEntryExpr]
  refine wcls_ld_hdr (by decide) h.slice_scratch_buf hm <|
    wcls_ld_hdr (by decide) h.slice_arena hm <| wcls_ld_hdr (by decide) h.slice_flags hm <|
    wcls_ld_hdr (by decide) h.slice_values hm <| wcls_ld_hdr (by decide) h.slice_cur_vars hm <|
    wp_join_state1 (t := i32) (fun x : BitVec 32 => x)
      (fun hidx mJ => hidx.toNat = bveHeapIdx h ∧ mJ = m)
      (fun _ hidx mJ hJ => by
        rw [hJ.2, Blocks.get_here]
        exact head_wp_lshr_imm (va := blk_lit) (c := 1) rfl (by decide) (hk hidx hJ.1))
      fun _ hJh => wcls_ld_hdr (by decide) h.slice_scratch_cap hm <|
        wcls_jnz_uge (va := h.scratch_cap) (vb := 16384#64) rfl rfl
          (fun hge => head_wp_jump rfl rfl <| hJh 4133#32 m
            ⟨by change 16384 ≤ h.scratch_cap.toNat at hge
                unfold bveHeapIdx; rw [ite_eq_left hge]; rfl, rfl⟩)
          (fun hlt => head_wp_jump rfl rfl <| hJh 1059#32 m
            ⟨by change h.scratch_cap.toNat < 16384 at hlt
                unfold bveHeapIdx; rw [ite_eq_right (Nat.not_le.mpr hlt)]; rfl, rfl⟩)

private theorem wcls_occ_dec_sub_wp {τ : List Ty} {Γ : Env} {Q : Post τ} {X : XPost}
    {hp : BitVec 64} {c : FullHdrCfg} {hL : FullHdr} {vsL : ArrVals} {F : ElimExtraFrame}
    {R : Mem 64 → Prop} {lit old_l new_l : BitVec 32} {m : Mem 64} {J : Cont []}
    (hlit : lit.toNat < vsL.work_stk2.length) (hm : WclsMem hp c hL vsL F R m)
    (hJ : ∀ ws2' m', ws2'.length = vsL.work_stk2.length →
      WclsMem hp c hL (wclsSetWs2 vsL ws2') F R m' → J () m') :
    wp Γ Q X (wclsOccDecSubExpr c.work_stk2 lit old_l new_l J) m := by
  dsimp only [wclsOccDecSubExpr]
  refine wcls_jnz_ult rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJ _ m rfl hm))
  refine head_wp_sub rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| wp_join_state1 (t := i32) (fun x : BitVec 32 => x)
      (fun _ m' => m' = m) ?_ ?_
  · intro _ nv _ h; subst h; rw [Blocks.get_here]
    have hst := wcls_st_ws2 nv hlit hm
    exact ⟨wcls_addr4 c.work_stk2 (lit.setWidth 64) (wcls_z64 lit) ▸ hst.1,
      head_wp_jump rfl rfl (hJ _ _ List.length_set
        (wcls_addr4 c.work_stk2 (lit.setWidth 64) (wcls_z64 lit) ▸ hst.2))⟩
  · intro _ hJs
    exact wcls_ld32_z (wcls_ld_ws2 hlit hm) <| wcls_jnz_ugt rfl rfl
      (fun _ => wcls_ld32_z (wcls_ld_ws2 hlit hm) <|
        head_wp_sub rfl rfl <| head_wp_jump rfl rfl (hJs _ m rfl))
      (fun _ => head_wp_jump rfl rfl (hJs 0#32 m rfl))

private theorem wcls_occ_dec_bin_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost} {hp : BitVec 64}
    {blk_lit ot old_b old_o : BitVec 32} {h h2 : FullHdr} {vs vs2 : ArrVals}
    {R : Mem 64 → Prop} {m2 : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h) (hi : WclsInv F F_cur hp h vs R h2 vs2 m2)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat) (hot : ot.toNat < 2 * h.cur_vars.toNat)
    (hJ : ∀ ws2' m', WclsInv F F_cur hp h vs R h2 (wclsSetWs2 vs2 ws2') m' → J () m') :
    wp Γ Q X (wclsOccDecBinExpr hp h.watch_vec blk_lit ot old_b old_o J) m2 := by
  dsimp only [wclsOccDecBinExpr]
  have hfr := hi.1.1.1; have hl := hi.1.1.2; have hm := hi.2.2
  have hmv2 : h2.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hpw2 : h2.work_stk2 = h.work_stk2 := congrArg FullHdrCfg.work_stk2 hfr.cfg
  have hwv_l : vs2.watch_vec.length = 4 * h.max_vars.toNat := hmv2 ▸ hl .watch_vec (by decide)
  have hws2_l : vs2.work_stk2.length = 2 * h.max_vars.toNat := hmv2 ▸ hl .work_stk2 (by decide)
  have hblk_w : blk_lit.toNat < vs2.work_stk2.length :=
    hws2_l.symm ▸ Nat.lt_of_lt_of_le hblk (Nat.mul_le_mul_left 2 hb.cur_vars_le)
  have hot_w : ot.toNat < vs2.work_stk2.length :=
    hws2_l.symm ▸ Nat.lt_of_lt_of_le hot (Nat.mul_le_mul_left 2 hb.cur_vars_le)
  have hblk_v : 2 * blk_lit.toNat + 1 < vs2.watch_vec.length :=
    hwv_l.symm ▸ wcls_2x_add1_lt (Nat.lt_of_lt_of_le hblk (Nat.mul_le_mul_left 2 hb.cur_vars_le))
  have hot_v : 2 * ot.toNat + 1 < vs2.watch_vec.length :=
    hwv_l.symm ▸ wcls_2x_add1_lt (Nat.lt_of_lt_of_le hot (Nat.mul_le_mul_left 2 hb.cur_vars_le))
  refine wcls_ld_hdr (by decide) h2.slice_ant_sz hm <|
    wcls_jnz_eq rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJ vs2.work_stk2 m2 hi))
  refine wcls_ld_hdr (by decide) h2.slice_work_stk2 hm <| wcls_ld_wsize (wcls_ld_wv hblk_v hm) <|
    wp_join_state0 (α := List (BitVec 32))
      (fun ws2a mA => ws2a.length = vs2.work_stk2.length ∧
        WclsMem hp h.cfg h2 (wclsSetWs2 vs2 ws2a) F R mA) ?_ ?_
  · intro _ ws2a mA hA; rw [Blocks.get_here]
    refine wp_join_state0 (α := List (BitVec 32))
      (fun ws2b mB => WclsInv F F_cur hp h vs R h2 (wclsSetWs2 vs2 ws2b) mB)
      (fun _ ws2b mB hiB => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ ws2b mB hiB)) ?_
    intro _ hJo
    refine wcls_jnz_ne rfl rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl (hJo ws2a mA (wcls_inv_upd_ws2 hi hA.1 hA.2)))
    refine wcls_ld_wsize (wcls_ld_wv (vsL := wclsSetWs2 vs2 ws2a) hot_v hA.2) <|
      wp_join_state0 (α := List (BitVec 32))
        (fun ws2b mB => WclsInv F F_cur hp h vs R h2 (wclsSetWs2 vs2 ws2b) mB)
        (fun _ ws2b mB hiB => by
          rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJo ws2b mB hiB))
        fun _ hJo2 => hpw2.symm ▸ wcls_occ_dec_sub_wp (hA.1.symm ▸ hot_w) hA.2
          fun ws2b mB hlB hmB => hJo2 ws2b mB (wcls_inv_upd_ws2 hi (hlB.trans hA.1) hmB)
  · intro _ hJb
    exact hpw2.symm ▸ wcls_occ_dec_sub_wp hblk_w hm fun ws2a mA hlA hmA => hJb ws2a mA ⟨hlA, hmA⟩

private theorem wcls_push_heap_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost} {hp : BitVec 64} {v hidx : BitVec 32}
    {h hC : FullHdr} {vs vsC : ArrVals} {R : Mem 64 → Prop} {mC m1 : Mem 64}
    {fl1 : List (BitVec 32)} {J : Cont []}
    (hb : BveWeakenBounds h) (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hi : WclsInv F F_cur hp h vs R hC vsC mC) (hhidx : hidx.toNat = bveHeapIdx h)
    (hhidx_lt : hidx.toNat < vsC.scratch_buf.length) (hfl1_len : fl1.length = vsC.flags.length)
    (hm1 : WclsMem hp h.cfg hC (wclsSetFl vsC fl1) F R m1)
    (hJ : ∀ vsC' mC', vsC'.arena = vsC.arena →
      WclsInv F F_cur hp h vs R hC vsC' mC' → J () mC') :
    wp Γ Q X (wclsPushHeapExpr hp h.scratch_buf v hidx J) m1 := by
  dsimp only [wclsPushHeapExpr]
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wcls_ld32_z (wcls_ld_scr (vsL := wclsSetFl vsC fl1) hhidx_lt hm1) <|
    head_wp_zext (va := vsC.scratch_buf[hidx.toNat]'hhidx_lt) rfl (by decide) <|
    wcls_push_call hb hPush hi hhidx hhidx_lt hm1 fun hlen' ws1' ss' m2 hbd hws1' hss' hm2 => ?_
  let vsP := wclsSetPushPre vsC fl1 ws1' ss'
  have hst_sc := wcls_st_scr (vsL := vsP) (hlen'.setWidth 32) hhidx_lt hm2
  exact head_wp_trunc (va := hlen') rfl (by decide) <|
    ⟨wcls_addr4 h.scratch_buf _ (wcls_z64 hidx) ▸ hst_sc.1, head_wp_jump rfl rfl <|
      hJ (wclsSetScr vsP (vsC.scratch_buf.set hidx.toNat (hlen'.setWidth 32))) _ rfl <|
      wcls_inv_after_push (fl1 := fl1) hb hi hhidx hfl1_len hws1' hss' hbd
        (wcls_addr4 h.scratch_buf _ (wcls_z64 hidx) ▸ hst_sc.2)⟩

private theorem wcls_push_cand_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost} {hp : BitVec 64} {v bv hidx : BitVec 32}
    {h hC : FullHdr} {vs vsC : ArrVals} {R : Mem 64 → Prop} {mC : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h) (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hi : WclsInv F F_cur hp h vs R hC vsC mC) (hhidx : hidx.toNat = bveHeapIdx h)
    (hJ : ∀ vsC' mC', vsC'.arena = vsC.arena →
      WclsInv F F_cur hp h vs R hC vsC' mC' → J () mC') :
    wp Γ Q X (wclsPushCandExpr hp h.flags h.values h.scratch_buf h.cur_vars v bv hidx J) mC := by
  dsimp only [wclsPushCandExpr]
  have hfr := hi.1.1.1; have hl := hi.1.1.2; have hmC := hi.2.2
  have hmv : hC.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hsc : hC.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr.cfg
  have hva_l : vsC.values.length = 2 * h.max_vars.toNat := hmv ▸ hl .values (by decide)
  have hfl_l : vsC.flags.length = h.max_vars.toNat := hmv ▸ hl .flags (by decide)
  have hscr_l : vsC.scratch_buf.length = h.scratch_cap.toNat := hsc ▸ hl .scratch_buf (by decide)
  have hhidx_lt : hidx.toNat < vsC.scratch_buf.length :=
    hscr_l.symm ▸ hhidx.symm ▸ wcls_bveHeapIdx_lt hb
  have hskip : wp Γ Q X (.jump J ()) mC := head_wp_jump rfl rfl (hJ vsC mC rfl hi)
  refine head_wp_zext (va := v) rfl (by decide) <|
    wcls_jnz_ult (va := v.setWidth 64) (vb := h.cur_vars) rfl rfl (fun hv_lt_z => ?_)
      (fun _ => hskip)
  have hv_lt : v.toNat < h.cur_vars.toNat := by rwa [wcls_z64] at hv_lt_z
  have hv_fl : v.toNat < vsC.flags.length := hfl_l.symm ▸ Nat.lt_of_lt_of_le hv_lt hb.cur_vars_le
  have h2v_val : 2 * v.toNat < vsC.values.length :=
    hva_l.symm ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hv_lt hb.cur_vars_le) (by decide)
  refine wcls_jnz_ne rfl rfl (fun _ => ?_) (fun _ => hskip)
  refine wcls_ld32_z (wcls_ld_fl hv_fl hmC) <| head_wp_and rfl rfl <|
    wcls_jnz_ne rfl rfl (fun _ => ?_) (fun _ => hskip)
  refine wcls_ld32_z (wcls_ld_fl hv_fl hmC) <| head_wp_and rfl rfl <|
    wcls_jnz_eq rfl rfl (fun _ => ?_) (fun _ => hskip)
  refine wcls_jnz_val0 (wcls_ld_val h2v_val hmC) ?_ hskip
  exact wcls_or_fl16 (wcls_ld_fl hv_fl hmC)
    (wcls_st_fl ((vsC.flags[v.toNat]'hv_fl) ||| 16#32) hv_fl hmC) fun _ hm1 =>
    wcls_push_heap_wp hb hPush hi hhidx hhidx_lt List.length_set hm1 hJ

private theorem wcls_large_loop_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost} {hp : BitVec 64} {crW sz bv hidx : BitVec 32}
    {h h3 : FullHdr} {vs vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h) (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hi3 : WclsInv F F_cur hp h vs R h3 vs3 m3)
    (hcr_sz : crW.toNat + 3 + sz.toNat ≤ h.arena_cap.toNat) (hhidx : hidx.toNat = bveHeapIdx h)
    (hK : ∀ vsJ mJ, WclsInv F F_cur hp h vs R h3 vsJ mJ → J () mJ) :
    wp Γ Q X (wclsLargeLoopExpr hp h.arena h.flags h.values h.scratch_buf h.cur_vars
      crW sz bv hidx J) m3 := by
  dsimp only [wclsLargeLoopExpr]
  refine wp_while_state1 (t := i32) (α := BitVec 32 × ArrVals) (fun s => s.1)
    (fun s => sz.toNat - s.1.toNat)
    (fun s mJ => s.1.toNat ≤ sz.toNat ∧ s.2.arena = vs3.arena ∧ WclsInv F F_cur hp h vs R h3 s.2 mJ)
    (fun _ hL => head_wp_jump rfl rfl (hL (0#32, vs3) m3 ⟨Nat.zero_le _, rfl, hi3⟩)) ?_
  intro _ sJ mJ hS hJLoop; rw [Blocks.get_here]
  have hiJ := hS.2.2; have hmJ := hiJ.2.2
  have hac : h3.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hiJ.1.1.1.cfg
  have har_l : sJ.2.arena.length = h.arena_cap.toNat := hac ▸ hiJ.1.1.2 .arena (by decide)
  refine wcls_jnz_ult (va := sJ.1) (vb := sz) rfl rfl (fun hj_lt => ?_)
    (fun _ => head_wp_jump rfl rfl (hK sJ.2 mJ hiJ))
  have hj1_n : (sJ.1 + 1#32).toNat = sJ.1.toNat + 1 := wcls_add32 (Nat.lt_of_le_of_lt hj_lt sz.isLt)
  have hcrj : crW.toNat + 3 + sJ.1.toNat < sJ.2.arena.length :=
    har_l.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) hcr_sz
  exact head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (wcls_addr4 h.arena _ (wcls_u32_add3_j crW sJ.1) ▸ wcls_ld_ar hcrj hmJ) <|
    head_wp_lshr_imm (c := 1) rfl (by decide) <|
    wp_join_state0 (α := ArrVals)
      (fun vsN mN => vsN.arena = vs3.arena ∧ WclsInv F F_cur hp h vs R h3 vsN mN)
      (fun _ vsN mN hN => by
        rw [Blocks.get_here]
        exact head_wp_add (va := sJ.1) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl <|
          hJLoop (sJ.1 + 1#32, vsN) mN (hj1_n.symm ▸ Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _))
            ⟨hj1_n.symm ▸ hj_lt, hN.1, hN.2⟩)
      fun _ hN => wcls_push_cand_wp hb hPush hiJ hhidx
        fun vsN mN hEq hiN => hN vsN mN ⟨hEq.trans hS.2.1, hiN⟩

private theorem wcls_mark_garb_wp {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {Q : Post [.bool]} {X : XPost} {hp : BitVec 64} {bv hidx w : BitVec 32}
    {h hL : FullHdr} {vs vsL : ArrVals} {R : Mem 64 → Prop} {m1 m2 : Mem 64}
    {el' : BitVec 64} {ext' : List (BitVec 32)} {Jl : Cont []}
    (hb : BveWeakenBounds h) (hF : ElimFrameOk F)
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hw_ar : w.toNat < vsL.arena.length) (hw2_ar : w.toNat + 2 < vsL.arena.length)
    (har_l : vsL.arena.length = h.arena_cap.toNat)
    (hcr_sz : w.toNat + 3 + (vsL.arena[w.toNat + 2]'hw2_ar).toNat ≤ h.arena_cap.toNat)
    (hrefL : w.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hi1 : WclsInv F F_cur hp h vs R (hL.set_extend_len el') (wclsSetExt vsL ext') m1)
    (hm2 : WclsMem hp h.cfg (decClauseCountHdr (hL.set_extend_len el') (vsL.arena[w.toNat]'hw_ar))
      (wclsSetExt vsL ext') F R m2)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hJl : ∀ hK vsK mK, WclsInv F F_cur hp h vs R hK vsK mK → Jl () mK) :
    wp Γ Q X (wclsMarkGarbExpr hp h.arena h.flags h.values h.scratch_buf h.cur_vars
      bv hidx w (vsL.arena[w.toNat]'hw_ar) Jl) m2 := by
  dsimp only [wclsMarkGarbExpr]
  let hdrW := vsL.arena[w.toNat]'hw_ar; let vs1 := wclsSetExt vsL ext'
  let h2 := decClauseCountHdr (hL.set_extend_len el') hdrW
  let sz := vsL.arena[w.toNat + 2]'hw2_ar
  let h3 := h2.set_arena_garbage (h2.arena_garbage + 3#64 + sz.setWidth 64)
  refine wcls_mark_ar (wcls_ld_ar (vsL := vs1) hw2_ar hm2)
    (wcls_st_ar (vsL := vs1) (hdrW ||| 0x00080000#32) hw_ar hm2) fun _ hm2' =>
    wcls_add_garb (h2 := h2) (sz := sz) hm2' fun m3 hm3 => ?_
  have hm3' : WclsMem hp h.cfg h3 (wclsSetAr vs1 (vsL.arena.set w.toNat (hdrW ||| 0x00080000#32)))
      F R m3 := by rw [WclsMem, ← hF hp h2 h3 rfl]; exact hm3
  have hi3 := wcls_after_mark_garb (sz := sz) hF hi1 hrefL hw_ar
    (har_l.symm ▸ hi1.1.1.1.arena_len ▸ hb.arena_len_le) rfl hm3'
  exact wcls_large_loop_wp hb hPush hi3 hcr_sz hhidx fun vsJ mJ hiJ => hJl h3 vsJ mJ hiJ

private theorem wcls_bin_wp {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {Q : Post [.bool]} {X : XPost} {hp : BitVec 64} {blk_lit bv hidx w : BitVec 32}
    {h hL : FullHdr} {vs vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64} {Jn : Cont []}
    (hb : BveWeakenBounds h) (hWb : Γ.Has "kissat_weaken_binary" (weakenBinarySpecWith F))
    (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hiL : WclsInv F F_cur hp h vs R hL vsL mL) (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat)
    (hot_lt : (w &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hhidx : hidx.toNat = bveHeapIdx h) (hQ : WclsQPost F F_cur hp h vs R Q)
    (hJn : ∀ hK vsK mK, WclsInv F F_cur hp h vs R hK vsK mK → Jn () mK) :
    wp Γ Q X (wclsBinExpr hp h.flags h.values h.scratch_buf h.cur_vars
      blk_lit bv hidx w Jn) mL := by
  dsimp only [wclsBinExpr]
  refine head_wp_and (va := w) (vb := 0x7FFFFFFF#32) rfl rfl <|
    wcls_weakenBin_call hb hWb hiL fun ok h1 vs1 m1 hi1 =>
    head_wp_jnz (vc := ok) rfl (fun _ => ?_) (fun _ => head_wp_ret rfl (wcls_finish hQ false hi1))
  have hmv1 : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hi1.1.1.1.cfg
  have hpwv1 : h1.watch_vec = h.cfg.watch_vec := congrArg FullHdrCfg.watch_vec hi1.1.1.1.cfg
  have hwv1_l : vs1.watch_vec.length = 4 * h.max_vars.toNat :=
    hmv1 ▸ hi1.1.1.2 .watch_vec (by decide)
  have hblk_v := hwv1_l.symm ▸
    wcls_2x_add1_lt (Nat.lt_of_lt_of_le hblk (Nat.mul_le_mul_left 2 hb.cur_vars_le))
  have hot_v := hwv1_l.symm ▸
    wcls_2x_add1_lt (Nat.lt_of_lt_of_le hot_lt (Nat.mul_le_mul_left 2 hb.cur_vars_le))
  have hm1 := hi1.2.2
  exact wcls_ld_hdr (by decide) h1.slice_watch_vec hm1 <|
    wcls_ld_wsize (hpwv1.symm ▸ wcls_ld_wv hblk_v hm1) <|
    wcls_ld_wsize (hpwv1.symm ▸ wcls_ld_wv hot_v hm1) <|
    wcls_delBin_call hb hDb hi1 hblk hot_lt fun h2 vs2 m2 hi2 =>
    wp_join_state0 (α := List (BitVec 32))
      (fun ws2' m' => WclsInv F F_cur hp h vs R h2 (wclsSetWs2 vs2 ws2') m')
      (fun _ ws2' m2' hi2' => by
        rw [Blocks.get_here]
        exact head_wp_lshr_imm (c := 1) rfl (by decide) <|
          wp_join_state0 (α := FullHdr × ArrVals)
            (fun s mK => WclsInv F F_cur hp h vs R s.1 s.2 mK)
            (fun _ sK mK hiK => by
              rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJn sK.1 sK.2 mK hiK))
            fun _ hK => wcls_push_cand_wp hb hPush hi2' hhidx
              fun vsK mK _ hiK => hK (h2, vsK) mK hiK)
      fun _ hJocc => hpwv1.symm ▸ wcls_occ_dec_bin_wp hb hi2 hblk hot_lt hJocc

private theorem wcls_large_wp {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {Q : Post [.bool]} {X : XPost} {hp : BitVec 64} {blk_lit bv hidx w : BitVec 32}
    {h hL : FullHdr} {vs vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64} {Jn : Cont []}
    (hb : BveWeakenBounds h) (hF : ElimFrameOk F)
    (hWc : Γ.Has "kissat_weaken_clause" (weakenClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hiL : WclsInv F F_cur hp h vs R hL vsL mL)
    (hrefL : w.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hhidx : hidx.toNat = bveHeapIdx h) (hQ : WclsQPost F F_cur hp h vs R Q)
    (hJn : ∀ hK vsK mK, WclsInv F F_cur hp h vs R hK vsK mK → Jn () mK) :
    wp Γ Q X (wclsLargeExpr hp h.arena h.flags h.values h.scratch_buf h.cur_vars
      blk_lit bv hidx w Jn) mL := by
  dsimp only [wclsLargeExpr]
  have hmL := hiL.2.2
  have hacL : hL.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hiL.1.1.1.cfg
  have har_l : vsL.arena.length = h.arena_cap.toNat := hacL ▸ hiL.1.1.2 .arena (by decide)
  have hwf := hiL.2.1.1.1.refs_wf _ hrefL
  have hw_ar : w.toNat < vsL.arena.length := har_l.symm ▸
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hwf.1)
      (hiL.1.1.1.arena_len ▸ hb.arena_len_le)
  have hw2_ar : w.toNat + 2 < vsL.arena.length := har_l.symm ▸
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hwf.1)
      (hiL.1.1.1.arena_len ▸ hb.arena_len_le)
  have hsz_eq : (vsL.arena[w.toNat + 2]'hw2_ar).toNat = arenaClauseSize vsL.arena w.toNat := by
    unfold arenaClauseSize; rw [List.getElem?_eq_getElem hw2_ar, Option.getD_some]
  have hcr_sz : w.toNat + 3 + (vsL.arena[w.toNat + 2]'hw2_ar).toNat ≤ h.arena_cap.toNat :=
    Nat.le_trans (hsz_eq.symm ▸ hwf.2.2.1)
      (Nat.le_trans hwf.2.2.2.1 (hiL.1.1.1.arena_len ▸ hb.arena_len_le))
  refine wcls_ld32_z (wcls_ld_ar hw_ar hmL) <|
    wp_join_state0 (α := FullHdr × ArrVals) (fun s mK => WclsInv F F_cur hp h vs R s.1 s.2 mK)
      (fun _ sK mK hiK => by
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJn sK.1 sK.2 mK hiK))
      fun _ hJl => head_wp_and rfl rfl <| wcls_jnz_eq rfl rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJl (hL, vsL) mL hiL))
  exact wcls_weakenCls_call hb hWc hiL fun ok el' ext' m1 hi1 =>
    head_wp_jnz (vc := ok) rfl
      (fun _ => wcls_dec_call hDec hi1 fun m2 hm2 =>
        wcls_mark_garb_wp hb hF hPush hw_ar hw2_ar har_l hcr_sz hrefL hi1 hm2 hhidx
          fun hK vsK mK hiK => hJl (hK, vsK) mK hiK)
      (fun _ => head_wp_ret rfl (wcls_finish hQ false hi1))

/-! ## 5. Main Framed & Canonical WP Proofs -/

/-- Framed WP soundness proof for `kissat_bve_weaken_clauses`. -/
private theorem kissat_bve_weaken_clauses_wp_framed (Γ : Env)
    (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hWb : Γ.Has "kissat_weaken_binary" (weakenBinarySpecWith F))
    (hWc : Γ.Has "kissat_weaken_clause" (weakenClauseSpecWith F))
    (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F)) :
    ∀ a m Q X, bveWeakenClausesSpecWith F a m Q X →
      Func.wp Γ kissat_bve_weaken_clauses_body a m Q X := by
  rintro ⟨hp, blk_lit, off, cnt, ⟨⟩⟩ m Q X ⟨h, F_cur, vs, R, hsp⟩
  let r1 := hsp.2; let r2 := r1.2; let r3 := r2.2; let r4 := r3.2; let r5 := r4.2
  let r6 := r5.2; let r7 := r6.2; let r8 := r7.2; let r9 := r8.2; let r10 := r9.2
  let r11 := r10.2
  have hb := hsp.1; have hlens := r1.1; have ha := r2.1; have hsrch := r3.1
  have hnd := r4.1; have hw := r5.1; have hblk := r6.1; have hcap_bd := r7.1
  have hdisj := r8.1; have hhi := r9.1; have hit := r10.1; have hm := r11.1; have hQ := r11.2
  have hscr_len0 : vs.scratch_buf.length = h.scratch_cap.toNat := hlens .scratch_buf (by decide)
  have hm0 : WclsMem hp h.cfg h vs F R m := (wcls_mem_iff rfl).mp hm
  refine wcls_func_wp (e := wclsMainExpr hp blk_lit off cnt) rfl <|
    wcls_entry_wp hm0 fun hidx hhidx => ?_
  refine wp_while_state1 (t := i32) (α := BitVec 32 × FullHdr × ArrVals) (fun s => s.1)
    (fun s => cnt.toNat - s.1.toNat)
    (fun s mL => s.1.toNat ≤ cnt.toNat ∧ WclsInv F F_cur hp h vs R s.2.1 s.2.2 mL)
    (fun _ hL => head_wp_jump rfl rfl <| hL (0#32, h, vs) m
      ⟨Nat.zero_le _, ⟨⟨⟨BveWeakenFrame.refl hb.extend_len_le, hlens⟩,
        ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨⟨rfl, fun _ _ _ => rfl⟩, hhi⟩⟩⟩,
       ⟨⟨⟨ha, hsrch⟩, ⟨hnd, ⟨hw, rfl⟩⟩⟩, hm0⟩⟩⟩) ?_
  intro _ sL mL hLp hLoop; rw [Blocks.get_here]
  let i := sL.1; let hL := sL.2.1; let vsL := sL.2.2; have hiL := hLp.2
  have hmL := hiL.2.2
  refine wcls_jnz_ult (va := i) (vb := cnt) rfl rfl (fun hi_lt => ?_)
    (fun _ => head_wp_ret rfl (wcls_finish hQ true hiL))
  have hscL : hL.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hiL.1.1.1.cfg
  have hscr_l : vsL.scratch_buf.length = h.scratch_cap.toNat :=
    hscL ▸ hiL.1.1.2 .scratch_buf (by decide)
  have hidx_lt : off.toNat + i.toNat < vsL.scratch_buf.length :=
    hscr_l.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hcap_bd
  have hoffi_n : (off + i).toNat = off.toNat + i.toNat := wcls_add32
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _)
      (Nat.le_trans hcap_bd (Nat.le_of_lt (Nat.lt_trans hb.scratch_cap_lt
        (by decide : dimacsBound < 2 ^ 32)))))
  have hi1_n : (i + 1#32).toNat = i.toNat + 1 := wcls_add32 (Nat.lt_of_le_of_lt hi_lt cnt.isLt)
  let w := vsL.scratch_buf[off.toNat + i.toNat]'hidx_lt
  have hscr_i := hiL.1.2.2.1.2 (off.toNat + i.toNat)
    (hscr_len0.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hcap_bd)
    (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hdisj))
  have hitem : BveWeakItemOk h.cur_vars.toNat h.arena_len.toNat vs.arena w := by
    have h0 := hit i.toNat hi_lt
    rwa [← hscr_i, List.getElem?_eq_getElem hidx_lt, Option.getD_some] at h0
  refine head_wp_add (va := off) (vb := i) rfl rfl <|
    wcls_ld32_z (hoffi_n.symm ▸ wcls_ld_scr hidx_lt hmL) <|
    wp_join_state0 (α := FullHdr × ArrVals) (fun s mJ => WclsInv F F_cur hp h vs R s.1 s.2 mJ)
      (fun _ sJ mJ hiJ => by
        rw [Blocks.get_here]
        exact head_wp_add (va := i) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl <|
          hLoop (i + 1#32, sJ.1, sJ.2) mJ
            (hi1_n.symm ▸ Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
            ⟨hi1_n.symm ▸ hi_lt, hiJ⟩) fun _ hJn =>
    head_wp_and (va := w) (vb := 0x80000000#32) rfl rfl <|
    wcls_jnz_ne (va := w &&& 0x80000000#32) (vb := 0#32) rfl rfl (fun hbin => ?_) (fun hnb => ?_)
  · unfold BveWeakItemOk at hitem; rw [ite_eq_left hbin] at hitem
    exact wcls_bin_wp hb hWb hDb hPush hiL hblk hitem hhidx hQ
      fun hK vsK mK hiK => hJn (hK, vsK) mK hiK
  · unfold BveWeakItemOk at hitem; rw [ite_eq_right (fun hne => hne hnb)] at hitem
    exact wcls_large_wp hb hF hWc hDec hPush hiL
      (hiL.2.1.2.2.2.symm ▸ hitem) hhidx hQ
      fun hK vsK mK hiK => hJn (hK, vsK) mK hiK

/-- Canonical WP soundness proof for `kissat_bve_weaken_clauses`. -/
public theorem kissat_bve_weaken_clauses_wp (Γ : Env)
    (hWb : Γ.Has "kissat_weaken_binary" weakenBinarySpec)
    (hWc : Γ.Has "kissat_weaken_clause" weakenClauseSpec)
    (hDb : Γ.Has "kissat_delete_binary" deleteBinarySpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) :
    ∀ a m Q X, bveWeakenClausesSpec a m Q X →
      Func.wp Γ kissat_bve_weaken_clauses_body a m Q X := by
  rintro ⟨hp, blk_lit, off, cnt, ⟨⟩⟩ m Q X ⟨h, F_cur, vs, R, hsp⟩
  let r1 := hsp.2; let r2 := r1.2; let r3 := r2.2; let r4 := r3.2; let r5 := r4.2
  let r6 := r5.2; let r7 := r6.2; let r8 := r7.2; let r9 := r8.2; let r10 := r9.2
  let r11 := r10.2
  exact kissat_bve_weaken_clauses_wp_framed Γ elimEmpFrame elimEmpFrame_ok
    (weakenBinarySpecWith_emp_of_spec hWb) (weakenClauseSpecWith_emp_of_spec hWc) hDb
    (decClauseCountSpecWith_emp_of_spec hDec) (elimHeapPushSpecWith_emp_of_spec hPush)
    (hp, blk_lit, off, cnt, ()) m Q X
    ⟨h, F_cur, vs, R, hsp.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1, r9.1, r10.1,
     by rw [elimEmpFrame, sep_emp]; exact r11.1,
     fun ok h' vs' m' hfr hl' hva hlv hqs hsc hscr hhi' ha' hsrch' hnd' hw' hrefs hm' =>
       r11.2 ok h' vs' m' hfr hl' hva hlv hqs hsc hscr hhi' ha' hsrch' hnd' hw' hrefs
         (by rw [elimEmpFrame, sep_emp] at hm'; exact hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
