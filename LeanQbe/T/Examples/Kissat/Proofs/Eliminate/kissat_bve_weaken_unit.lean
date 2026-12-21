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
# WP Soundness Proof for `kissat_bve_weaken_unit`
(`Proofs.Eliminate.kissat_bve_weaken_unit`)

Direct `O(1)` `FC.Head` proof over modular continuation phases (`0` `FrameCalc`, `0` `SubExpr`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Limits LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Clustered Memory, Pure Helpers & Compound `FC.Head` Micro-Kit -/

private def WuW (h0 : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  array (t := i32) h0.watch_vec vs.watch_vec ⋆ array (t := i32) h0.watch_stk vs.watch_stk

private def WuHp (h0 : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  array (t := i32) h0.q_stamp vs.q_stamp ⋆ array64 h0.score vs.score ⋆
  array (t := i32) h0.work_stk1 vs.work_stk1 ⋆ array64 h0.sim_sig vs.sim_sig ⋆
  array (t := i32) h0.work_stk2 vs.work_stk2

private def WuAct (h0 : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  array (t := i32) h0.flags vs.flags ⋆ (WuW h0 vs ⋆ WuHp h0 vs)

private def WuRo (h0 : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  (array (t := i8) h0.values vs.values ⋆ array (t := i32) h0.arena vs.arena) ⋆
  (array (t := i32) h0.extend_stk vs.extend_stk ⋆ array (t := i32) h0.scratch_buf vs.scratch_buf)

private def WuMem (hp : BitVec 64) (h0 hL : FullHdr) (vsL : ArrVals)
    (F : ElimExtraFrame) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hL.At hp) ⋆ (F hp hL ⋆ (WuAct h0 vsL ⋆ (WuRo h0 vsL ⋆ R)))

private theorem wu_swap_mid {A B C : Mem 64 → Prop} : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc A B C, sep_comm A B, sep_assoc B A C]

private theorem wu_emp_frame {A R : Mem 64 → Prop} {hp : BitVec 64} {h : FullHdr} :
    (A ⋆ elimEmpFrame hp h ⋆ R) = (A ⋆ R) := by
  rw [elimEmpFrame, sep_emp]

private theorem wu_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveWeakenUnitArrs vs = (WuAct h vs ⋆ WuRo h vs) := by
  dsimp only [bveWeakenUnitArrs, ArrSet, List.map, ArrSet.sepL, arrAtom, WuAct, WuW, WuHp, WuRo]
  rw [sep_emp, wu_swap_mid (A := array (t := i32) h.work_stk2 vs.work_stk2)
        (B := array64 h.sim_sig vs.sim_sig),
    ← sep_assoc (array (t := i32) h.watch_vec vs.watch_vec)
        (array (t := i32) h.watch_stk vs.watch_stk),
    ← sep_assoc (array (t := i32) h.q_stamp vs.q_stamp) (array64 h.score vs.score),
    ← sep_assoc (_ ⋆ array64 h.score vs.score) (array (t := i32) h.work_stk1 vs.work_stk1),
    ← sep_assoc (_ ⋆ array (t := i32) h.work_stk1 vs.work_stk1) (array64 h.sim_sig vs.sim_sig),
    ← sep_assoc (_ ⋆ array64 h.sim_sig vs.sim_sig) (array (t := i32) h.work_stk2 vs.work_stk2),
    wu_swap_mid (A := array (t := i8) h.values vs.values) (B := array (t := i32) h.flags vs.flags),
    ← sep_assoc (array (t := i8) h.values vs.values) (array (t := i32) h.arena vs.arena),
    wu_swap_mid (A := array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena)
      (B := array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk),
    wu_swap_mid (A := array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena)
      (B := array (t := i32) h.q_stamp vs.q_stamp ⋆ _ ⋆ _ ⋆ _ ⋆ _),
    ← sep_assoc (array (t := i32) h.watch_vec vs.watch_vec ⋆ _)
        (array (t := i32) h.q_stamp vs.q_stamp ⋆ _ ⋆ _ ⋆ _ ⋆ _),
    ← sep_assoc (array (t := i32) h.flags vs.flags) _
        ((array (t := i8) h.values vs.values ⋆ _) ⋆ _)]

private theorem wu_mem_iff {h0 hL : FullHdr} {vsL : ArrVals}
    {hp : BitVec 64} {F : ElimExtraFrame} {R : Mem 64 → Prop} {mL : Mem 64}
    (hcfg : h0.CfgEq hL) :
    (Eq (hL.At hp) ⋆ ArrSet hL bveWeakenUnitArrs vsL ⋆ F hp hL ⋆ R) mL ↔
      WuMem hp h0 hL vsL F R mL := by
  rw [← ArrSet.congr_hdr hcfg, wu_arrSet_eq h0 vsL]
  refine Iff.of_eq (congrFun ?_ mL)
  dsimp only [WuMem]
  rw [sep_assoc (Eq (hL.At hp)) _ (F hp hL), sep_assoc (Eq (hL.At hp)) _ R,
    sep_assoc _ (F hp hL) R, wu_swap_mid (B := F hp hL), sep_assoc (WuAct h0 vsL)]

private theorem wu_mem_F_eq {hp : BitVec 64} {h0 h1 h2 : FullHdr} {vs : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hFeq : F hp h1 = F hp h2)
    (hm : (Eq (h2.At hp) ⋆ (F hp h1 ⋆ (WuAct h0 vs ⋆ (WuRo h0 vs ⋆ R)))) m) :
    WuMem hp h0 h2 vs F R m := by dsimp only [WuMem]; exact hFeq ▸ hm

private theorem wu_db_mem_eq {H F Fl Wv Ws Hp Ro R : Mem 64 → Prop} :
    (H ⋆ (F ⋆ ((Fl ⋆ ((Wv ⋆ Ws) ⋆ Hp)) ⋆ (Ro ⋆ R)))) =
      (H ⋆ Fl ⋆ Wv ⋆ Ws ⋆ F ⋆ (Hp ⋆ (Ro ⋆ R))) := by
  rw [sep_assoc Fl ((Wv ⋆ Ws) ⋆ Hp), sep_assoc (Wv ⋆ Ws) Hp,
    wu_swap_mid (A := F) (B := Fl), wu_swap_mid (A := F) (B := Wv ⋆ Ws),
    ← sep_assoc H Fl, ← sep_assoc (H ⋆ Fl) (Wv ⋆ Ws), ← sep_assoc (H ⋆ Fl) Wv Ws,
    ← sep_assoc (H ⋆ Fl ⋆ Wv ⋆ Ws) F]

private theorem wu_push_mem_eq {H F Fl Wv Ws Qs Sc W1 Ss W2 Ro R : Mem 64 → Prop} :
    (H ⋆ (F ⋆ ((Fl ⋆ ((Wv ⋆ Ws) ⋆ (Qs ⋆ Sc ⋆ W1 ⋆ Ss ⋆ W2))) ⋆ (Ro ⋆ R)))) =
      (H ⋆ Wv ⋆ Ws ⋆ Qs ⋆ Sc ⋆ W1 ⋆ Ss ⋆ W2 ⋆ F ⋆ (Fl ⋆ (Ro ⋆ R))) := by
  rw [sep_assoc Fl ((Wv ⋆ Ws) ⋆ _), sep_assoc (Wv ⋆ Ws) (Qs ⋆ Sc ⋆ W1 ⋆ Ss ⋆ W2),
    wu_swap_mid (A := Fl) (B := Wv ⋆ Ws), wu_swap_mid (A := F) (B := Wv ⋆ Ws),
    wu_swap_mid (A := Fl) (B := Qs ⋆ Sc ⋆ W1 ⋆ Ss ⋆ W2),
    wu_swap_mid (A := F) (B := Qs ⋆ Sc ⋆ W1 ⋆ Ss ⋆ W2),
    ← sep_assoc H (Wv ⋆ Ws), ← sep_assoc H Wv Ws,
    ← sep_assoc (H ⋆ Wv ⋆ Ws) (Qs ⋆ Sc ⋆ W1 ⋆ Ss ⋆ W2),
    ← sep_assoc (H ⋆ Wv ⋆ Ws) _ W2, ← sep_assoc (H ⋆ Wv ⋆ Ws) _ Ss,
    ← sep_assoc (H ⋆ Wv ⋆ Ws) _ W1, ← sep_assoc (H ⋆ Wv ⋆ Ws) Qs Sc,
    ← sep_assoc (H ⋆ Wv ⋆ Ws ⋆ Qs ⋆ Sc ⋆ W1 ⋆ Ss ⋆ W2) F]

private theorem wu_db_from {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hL.At hp) ⋆ array (t := i32) h0.flags vsL.flags ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk vsL.watch_stk ⋆
      F hp hL ⋆ (WuHp h0 vsL ⋆ (WuRo h0 vsL ⋆ R))) m) :
    WuMem hp h0 hL vsL F R m := by dsimp only [WuMem, WuAct, WuW]; exact wu_db_mem_eq.symm ▸ hm

private theorem wu_push_from {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hL.At hp) ⋆ array (t := i32) h0.watch_vec vsL.watch_vec ⋆
      array (t := i32) h0.watch_stk vsL.watch_stk ⋆ array (t := i32) h0.q_stamp vsL.q_stamp ⋆
      array64 h0.score vsL.score ⋆ array (t := i32) h0.work_stk1 vsL.work_stk1 ⋆
      array64 h0.sim_sig vsL.sim_sig ⋆ array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
      F hp hL ⋆ (array (t := i32) h0.flags vsL.flags ⋆ (WuRo h0 vsL ⋆ R))) m) :
    WuMem hp h0 hL vsL F R m := by
  dsimp only [WuMem, WuAct, WuW, WuHp]; exact wu_push_mem_eq.symm ▸ hm

private theorem wu_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private theorem wu_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem wu_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem wu_add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem wu_shl1_u32 (x : BitVec 32) :
    (x.setWidth 64 <<< (1 : Nat)).toNat = 2 * x.toNat := by
  have hx : 2 * x.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt (by decide)) (by decide)
  rw [BitVec.toNat_shiftLeft, wu_z64, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt hx]
private theorem wu_shl1_add1_u32 (x : BitVec 32) :
    (x.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * x.toNat + 1 := by
  have hx : 2 * x.toNat + 1 < 2 ^ 64 := Nat.lt_trans
    (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left x.isLt (by decide)) 1) (by decide)
  rw [wu_add64 (by rw [wu_shl1_u32]; exact hx), wu_shl1_u32]; rfl
private theorem wu_u32_add2 (x : BitVec 32) : (x.setWidth 64 + 2#64).toNat = x.toNat + 2 := by
  have h : x.toNat + 2 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right x.isLt 2) (by decide)
  rw [wu_add64 (by rw [wu_z64]; exact h), wu_z64]; rfl
private theorem wu_u32_add3_j (x j : BitVec 32) :
    (x.setWidth 64 + 3#64 + j.setWidth 64).toNat = x.toNat + 3 + j.toNat := by
  have h1 : x.toNat + 3 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right x.isLt 3) (by decide)
  have h1e : (x.setWidth 64 + 3#64).toNat = x.toNat + 3 := by
    rw [wu_add64 (by rw [wu_z64]; exact h1), wu_z64]; rfl
  have h2 : x.toNat + 3 + j.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right x.isLt 3) j.isLt) (by decide)
  rw [wu_add64 (by rw [h1e, wu_z64]; exact h2), h1e, wu_z64]
private theorem wu_2x_add1_lt {a b : Nat} (h : a < 2 * b) : 2 * a + 1 < 4 * b := by
  have h1 := Nat.mul_le_mul_left 2 h; rw [Nat.mul_succ, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem wu_addr4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]; rfl)
private theorem wu_addr1 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul, ← hn,
      Nat.mod_eq_of_lt idx.isLt])
private theorem wu_scrFrame_set {s0 s1 : List (BitVec 32)} {k : Nat} {v : BitVec 32}
    (hf : ScrFrame s0 s1 k (k + 1)) : ScrFrame s0 (s1.set k v) k (k + 1) :=
  ⟨by rw [List.length_set, hf.1], fun i hi hne => by
    rw [List.getElem?_set_ne (hne.elim Nat.ne_of_gt (fun h => Nat.ne_of_lt h))]
    exact hf.2 i hi hne⟩
private theorem wu_dec_props {h0 hL : FullHdr} {hdr : BitVec 32} (hfr : BveWeakenFrame h0 hL) :
    hL.CfgEq (decClauseCountHdr hL hdr) ∧ (decClauseCountHdr hL hdr).extend_len = hL.extend_len ∧
      BveWeakenFrame h0 (decClauseCountHdr hL hdr) := by
  have hstep : hL.CfgEq (decClauseCountHdr hL hdr) ∧
      (decClauseCountHdr hL hdr).extend_len = hL.extend_len ∧
      BveWeakenFrame hL (decClauseCountHdr hL hdr) := by
    unfold decClauseCountHdr
    by_cases h1 : (hdr &&& 0x00080000#32) ≠ 0#32
    · rw [ite_eq_left h1]; exact ⟨rfl, rfl, BveWeakenFrame.refl hfr.extend_len_le⟩
    · rw [ite_eq_right h1]; by_cases h2 : (hdr &&& 0x00400000#32) ≠ 0#32
      · rw [ite_eq_left h2]; by_cases h3 : 0#64 < hL.num_redundant
        · rw [ite_eq_left h3]
          exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, hfr.extend_len_le, rfl⟩⟩
        · rw [ite_eq_right h3]; exact ⟨rfl, rfl, BveWeakenFrame.refl hfr.extend_len_le⟩
      · rw [ite_eq_right h2]; by_cases h3 : 0#64 < hL.num_irred
        · rw [ite_eq_left h3]
          exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, hfr.extend_len_le, rfl⟩⟩
        · rw [ite_eq_right h3]; exact ⟨rfl, rfl, BveWeakenFrame.refl hfr.extend_len_le⟩
  exact ⟨hstep.1, hstep.2.1, hfr.trans hstep.2.2⟩
private theorem wu_bveHeapIdx_eq {h0 hL : FullHdr} (hcfg : h0.CfgEq hL) :
    bveHeapIdx hL = bveHeapIdx h0 := by
  have hsc : hL.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  unfold bveHeapIdx; rw [hsc]
private theorem wu_bveHeapIdx_lt {h : FullHdr} (hb : BveWeakenBounds h) :
    bveHeapIdx h < h.scratch_cap.toNat := by
  unfold bveHeapIdx; by_cases h16 : 16384 ≤ h.scratch_cap.toNat
  · rw [ite_eq_left h16]; exact Nat.lt_of_lt_of_le (by decide : 4133 < 16384) h16
  · rw [ite_eq_right h16]; exact Nat.lt_of_lt_of_le (by decide : 1059 < 1060) hb.scr_min

private theorem wu_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp)
private theorem wu_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  wu_ld_l (sep_comm P Q ▸ hm) hl
private theorem wu_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, h1⟩ := sep_extract_eq2 hm; let h := hs hp
  ⟨storeOk_frame h1 h.1, sep_eq_subst h.2 (storeMem_frame h1 h.1 v)⟩
private theorem wu_st_r {P Q Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  let h := wu_st_l (sep_comm P Q ▸ hm) hs; ⟨h.1, sep_comm Q' P ▸ h.2⟩
private theorem wu_ld_rr {P Q R : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ (Q ⋆ R)) m) (hl : ∀ {m1}, R m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  wu_ld_r hm fun h1 => wu_ld_r h1 hl
private theorem wu_st_rr {P Q R R' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (hm : (P ⋆ (Q ⋆ R)) m)
    (hs : ∀ {m1}, R m1 → storeOk m1 t a ∧ R' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ (Q ⋆ R')) (storeMem m t a v) :=
  wu_st_r hm fun h1 => wu_st_r h1 hs
private theorem wu_ld_arr32 {base : BitVec 64} {xs : List (BitVec 32)} {i : Nat} {m1 : Mem 64}
    (hi : i < xs.length) (hm : array (t := i32) base xs m1) :
    loadVal m1 i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array (by decide) hi ((sep_emp (array (t := i32) base xs)).symm ▸ hm)
private theorem wu_ld_arr8 {base : BitVec 64} {xs : List (BitVec 8)} {i : Nat} {m1 : Mem 64}
    (hi : i < xs.length) (hm : array (t := i8) base xs m1) :
    loadVal m1 i8 (base + BitVec.ofNat 64 (i8.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array (by decide) hi ((sep_emp (array (t := i8) base xs)).symm ▸ hm)
private theorem wu_st_arr32 {base : BitVec 64} {xs : List (BitVec 32)} {i : Nat} {m1 : Mem 64}
    (v : BitVec 32) (hi : i < xs.length) (hm : array (t := i32) base xs m1) :
    storeOk m1 i32 (base + BitVec.ofNat 64 (i32.bytes * i)) ∧
    array (t := i32) base (xs.set i v)
      (storeMem m1 i32 (base + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  let h := store_array v (by decide) hi ((sep_emp (array (t := i32) base xs)).symm ▸ hm)
  ⟨h.1, sep_emp (array (t := i32) base (xs.set i v)) ▸ h.2⟩

private theorem wu_ld_hdr_cell {h : FullHdr} {hp : BitVec 64} {off : Nat} {val : BitVec 64}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : Eq (h.At hp) m1) :
    loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; exact loadVal_cell64 (hsp ▸ (show bytes hp h.toBytes m1 from hh))
private theorem wu_st_hdr_cell {h h' : FullHdr} {hp : BitVec 64} {off : Nat} {v0 v : BitVec 64}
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

section HeadKit
variable {τ : List Ty} {Γ : Env} {Q : Post τ} {X : XPost} {m : Mem 64}

private theorem wu_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont τ} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (wu_ld_l hm fun hh => wu_ld_hdr_cell hoff hs hh) hk

private theorem wu_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont τ} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .store (t := i64) v (.var p.1) k) m :=
  head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl <|
    let hst := wu_st_l (v := v.val) hm fun hh => wu_st_hdr_cell hoff hs hu hh
    ⟨hst.1, hk _ hst.2⟩

private theorem wu_ld5_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont τ}
    (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : wp Γ Q X (k h.scratch_buf h.arena h.flags h.values h.cur_vars) m) :
    wp Γ Q X
      (.let_ ⟨.add i64, (.var hp, .imm 920#64, ())⟩ fun p0 => .load i64 (.var p0.1) fun l0 =>
       .let_ ⟨.add i64, (.var hp, .imm 112#64, ())⟩ fun p1 => .load i64 (.var p1.1) fun l1 =>
       .let_ ⟨.add i64, (.var hp, .imm 800#64, ())⟩ fun p2 => .load i64 (.var p2.1) fun l2 =>
       .let_ ⟨.add i64, (.var hp, .imm 64#64, ())⟩ fun p3 => .load i64 (.var p3.1) fun l3 =>
       .let_ ⟨.add i64, (.var hp, .imm 776#64, ())⟩ fun p4 => .load i64 (.var p4.1) fun l4 =>
         k l0 l1 l2 l3 l4) m :=
  wu_ld_hdr (by decide) h.slice_scratch_buf hm <| wu_ld_hdr (by decide) h.slice_arena hm <|
    wu_ld_hdr (by decide) h.slice_flags hm <| wu_ld_hdr (by decide) h.slice_values hm <|
    wu_ld_hdr (by decide) h.slice_cur_vars hm hk

private theorem wu_add_garb_hdr {h : FullHdr} {hp : BitVec 64} {sz : BitVec 32}
    {R : Mem 64 → Prop} {k : Expr Val Cont τ} (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq ((h.set_arena_garbage (h.arena_garbage + 3#64 + sz.setWidth 64)).At hp) ⋆ R)
      m' → wp Γ Q X k m') :
    wp Γ Q X
      (.let_ ⟨.add i64, (.var hp, .imm 472#64, ())⟩ fun p0 => .load i64 (.var p0.1) fun ag =>
       .let_ ⟨.add i64, (.var ag, .imm 3#64, ())⟩ fun ag3 =>
       .let_ ⟨.zext 32 64, (.var sz, ())⟩ fun zsz =>
       .let_ ⟨.add i64, (.var ag3.1, .var zsz.1, ())⟩ fun agn =>
       .let_ ⟨.add i64, (.var hp, .imm 472#64, ())⟩ fun pag =>
       .store (.var agn.1) (.var pag.1) k) m :=
  wu_ld_hdr (by decide) h.slice_arena_garbage hm <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wu_st_hdr (by decide) h.slice_arena_garbage (h.set_arena_garbage_toBytes _) hm hk

private theorem wu_ld32_u32 {base : BitVec 64} {idx : BitVec 32} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont τ} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z =>
      .let_ ⟨.mul i64, (.var z.1, .imm 4#64, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var base, .var o.1, ())⟩ fun p => .load i32 (.var p.1) k) m :=
  head_wp_zext (va := idx) rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (wu_addr4 base _ ((wu_z64 idx).trans hn) ▸ hl) hk

private theorem wu_ld32_wv2 {base : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont τ}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * (2 * idx.toNat + 1))) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.sext 32 64, (.imm 1#32, ())⟩ fun p1 =>
      .let_ ⟨.shl i64, (.var p0.1, .var p1.1, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var p2.1, .imm 1#64, ())⟩ fun p3 =>
      .let_ ⟨.mul i64, (.var p3.1, .imm 4#64, ())⟩ fun p4 =>
      .let_ ⟨.add i64, (.var base, .var p4.1, ())⟩ fun p5 => .load i32 (.var p5.1) k) m :=
  head_wp_zext (va := idx) rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (va := idx.setWidth 64) (c := 1) rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (wu_addr4 base _ (wu_shl1_add1_u32 idx) ▸ hl) hk

private theorem wu_ld32_ar2 {base : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont τ}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * (idx.toNat + 2))) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var p0.1, .imm 2#64, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4#64, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 => .load i32 (.var p3.1) k) m :=
  head_wp_zext (va := idx) rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| head_wp_load rfl (wu_addr4 base _ (wu_u32_add2 idx) ▸ hl) hk

private theorem wu_ld32_ar3j {base : BitVec 64} {cr j : BitVec 32} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont τ}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * (cr.toNat + 3 + j.toNat))) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var cr, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var p1.1, .imm 3#64, ())⟩ fun p2 =>
      .let_ ⟨.zext 32 64, (.var j, ())⟩ fun p3 =>
      .let_ ⟨.add i64, (.var p2.1, .var p3.1, ())⟩ fun p4 =>
      .let_ ⟨.mul i64, (.var p4.1, .imm 4#64, ())⟩ fun p5 =>
      .let_ ⟨.add i64, (.var base, .var p5.1, ())⟩ fun p6 => .load i32 (.var p6.1) k) m :=
  head_wp_zext (va := cr) rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_zext (va := j) rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| head_wp_load rfl (wu_addr4 base _ (wu_u32_add3_j cr j) ▸ hl) hk

private theorem wu_st32_u32_or_self {base : BitVec 64} {idx mask v : BitVec 32}
    {k : Expr Val Cont τ} {P : Mem 64 → Prop}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) (v ||| mask)))
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.1, .imm 4#64, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 =>
      .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p3 =>
      .let_ ⟨.mul i64, (.var p3.1, .imm 4#64, ())⟩ fun p4 =>
      .let_ ⟨.add i64, (.var base, .var p4.1, ())⟩ fun p5 => .load i32 (.var p5.1) fun ld =>
      .let_ ⟨.or i32, (.var ld, .imm mask, ())⟩ fun p6 => .store (.var p6.1) (.var p2.1) k) m :=
  head_wp_zext (va := idx) rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wu_ld32_u32 rfl hl <| head_wp_or rfl rfl <|
      ⟨wu_addr4 base _ (wu_z64 idx) ▸ hs.1, hk _ (wu_addr4 base _ (wu_z64 idx) ▸ hs.2)⟩

private theorem wu_st32_u32_or {base : BitVec 64} {idx cur mask : BitVec 32}
    {k : Expr Val Cont τ} {P : Mem 64 → Prop}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) (cur ||| mask)))
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.1, .imm 4#64, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 =>
      .let_ ⟨.or i32, (.var cur, .imm mask, ())⟩ fun p3 => .store (.var p3.1) (.var p2.1) k) m :=
  head_wp_zext (va := idx) rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_or rfl rfl <|
      ⟨wu_addr4 base _ (wu_z64 idx) ▸ hs.1, hk _ (wu_addr4 base _ (wu_z64 idx) ▸ hs.2)⟩

private theorem wu_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont τ} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
private theorem wu_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont τ} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))
private theorem wu_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont τ} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem wu_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont τ} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem wu_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont τ} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .uge (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.lt_of_not_le (of_decide_eq_false h)))
private theorem wu_and_jnz_ne {v mask : BitVec 32} {e₁ e₂ : Expr Val Cont τ}
    (hT : (v &&& mask) ≠ 0#32 → wp Γ Q X e₁ m) (hF : (v &&& mask) = 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.and i32, (.var v, .imm mask, ())⟩ fun p =>
      .let_ ⟨.cmp .ne i32 .bool rfl, (.var p.1, .imm 0#32, ())⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_and rfl rfl <| wu_jnz_ne rfl rfl hT hF
private theorem wu_and_jnz_eq {v mask : BitVec 32} {e₁ e₂ : Expr Val Cont τ}
    (hT : (v &&& mask) = 0#32 → wp Γ Q X e₁ m) (hF : (v &&& mask) ≠ 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.and i32, (.var v, .imm mask, ())⟩ fun p =>
      .let_ ⟨.cmp .eq i32 .bool rfl, (.var p.1, .imm 0#32, ())⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_and rfl rfl <| wu_jnz_eq rfl rfl hT hF
private theorem wu_val_shl1_jnz0 {vals_p : BitVec 64} {v : BitVec 32} {b : BitVec 8}
    {e₁ e₂ : Expr Val Cont τ}
    (hl : loadVal m i8 (vals_p + BitVec.ofNat 64 (i8.bytes * (2 * v.toNat))) = some b)
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var v, ())⟩ fun p0 =>
      .let_ ⟨.sext 32 64, (.imm 1#32, ())⟩ fun p1 =>
      .let_ ⟨.shl i64, (.var p0.1, .var p1.1, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var vals_p, .var p2.1, ())⟩ fun p3 => .load i8 (.var p3.1) fun ld =>
      .let_ ⟨.trunc 32 8, (.imm 0#32, ())⟩ fun p4 =>
      .let_ ⟨.sext 8 32, (.var ld, ())⟩ fun p5 => .let_ ⟨.sext 8 32, (.var p4.1, ())⟩ fun p6 =>
      .let_ ⟨.cmp .eq i32 .bool rfl, (.var p5.1, .var p6.1, ())⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_zext (va := v) rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (va := v.setWidth 64) (c := 1) rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_load rfl (wu_addr1 vals_p _ (wu_shl1_u32 v) ▸ hl) <|
    head_wp_trunc_lit (v := 0#8) (by decide) rfl <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| wu_jnz_eq rfl rfl (fun _ => hT) (fun _ => hF)

private theorem wu_exit_seq {h : FullHdr} {hp : BitVec 64} {blk_lit : BitVec 32}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {m : Mem 64} {P1 : Mem 64 → Prop}
    (hm : (Eq (h.At hp) ⋆ R) m)
    (hs : storeOk m i32 (h.extend_stk + BitVec.ofNat 64 (i32.bytes * h.extend_len.toNat)) ∧
      (Eq (h.At hp) ⋆ P1) (storeMem m i32
        (h.extend_stk + BitVec.ofNat 64 (i32.bytes * h.extend_len.toNat))
        ((blk_lit &&& 0x7FFFFFFF#32) ||| 0x80000000#32)))
    (hk : ∀ m2, (Eq ((h.set_extend_len (h.extend_len + 1#64)).At hp) ⋆ P1) m2 → Q (true, ()) m2) :
    wp Γ Q X
      (.let_ ⟨.add i64, (.var hp, .imm 896#64, ())⟩ fun p0 => .load i64 (.var p0.1) fun ext =>
       .let_ ⟨.add i64, (.var hp, .imm 912#64, ())⟩ fun p1 => .load i64 (.var p1.1) fun p =>
       .let_ ⟨.mul i64, (.var p, .imm 4#64, ())⟩ fun o =>
       .let_ ⟨.add i64, (.var ext, .var o.1, ())⟩ fun pe =>
       .let_ ⟨.and i32, (.var blk_lit, .imm 0x7FFFFFFF#32, ())⟩ fun bl =>
       .let_ ⟨.or i32, (.var bl.1, .imm 0x80000000#32, ())⟩ fun ew =>
       .store (.var ew.1) (.var pe.1)
         (.let_ ⟨.add i64, (.var p, .imm 1#64, ())⟩ fun p2 =>
          .let_ ⟨.add i64, (.var hp, .imm 912#64, ())⟩ fun pel =>
          .store (.var p2.1) (.var pel.1) (.ret (.imm true, ())))) m :=
  wu_ld_hdr (by decide) h.slice_extend_stk hm <| wu_ld_hdr (by decide) h.slice_extend_len hm <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_and rfl rfl <| head_wp_or rfl rfl <|
    ⟨wu_addr4 h.extend_stk h.extend_len rfl ▸ hs.1,
     head_wp_add rfl rfl <| wu_st_hdr (by decide) h.slice_extend_len (h.set_extend_len_toBytes _)
       (wu_addr4 h.extend_stk h.extend_len rfl ▸ hs.2) fun m2 hm2 => head_wp_ret rfl (hk m2 hm2)⟩

end HeadKit

/-! ## 2. Direct Array Accessors on `WuMem` & Balanced Loop Invariant (`WuInv`) -/

private theorem wu_ld_fl {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < vsL.flags.length)
    (hm : WuMem hp h0 hL vsL F R m) :
    loadVal m i32 (h0.flags + BitVec.ofNat 64 (i32.bytes * i)) = some (vsL.flags[i]'hi) :=
  wu_ld_rr hm fun h2 => wu_ld_l h2 fun h3 => wu_ld_l h3 (wu_ld_arr32 hi)

private theorem wu_st_fl {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (v : BitVec 32)
    (hi : i < vsL.flags.length) (hm : WuMem hp h0 hL vsL F R m) :
    storeOk m i32 (h0.flags + BitVec.ofNat 64 (i32.bytes * i)) ∧
    WuMem hp h0 hL (vsL.set .flags (vsL.flags.set i v)) F R
      (storeMem m i32 (h0.flags + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  wu_st_rr hm fun h2 => wu_st_l h2 fun h3 => wu_st_l h3 (wu_st_arr32 v hi)

private theorem wu_ld_wv {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat}
    (hi : i < vsL.watch_vec.length) (hm : WuMem hp h0 hL vsL F R m) :
    loadVal m i32 (h0.watch_vec + BitVec.ofNat 64 (i32.bytes * i)) = some (vsL.watch_vec[i]'hi) :=
  wu_ld_rr hm fun h2 => wu_ld_l h2 fun h3 => wu_ld_r h3 fun h4 =>
    wu_ld_l h4 fun h5 => wu_ld_l h5 (wu_ld_arr32 hi)

private theorem wu_ld_ws2 {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat}
    (hi : i < vsL.work_stk2.length) (hm : WuMem hp h0 hL vsL F R m) :
    loadVal m i32 (h0.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) = some (vsL.work_stk2[i]'hi) :=
  wu_ld_rr hm fun h2 => wu_ld_l h2 fun h3 => wu_ld_rr h3 fun h5 => wu_ld_r h5 (wu_ld_arr32 hi)

private theorem wu_st_ws2 {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (v : BitVec 32)
    (hi : i < vsL.work_stk2.length) (hm : WuMem hp h0 hL vsL F R m) :
    storeOk m i32 (h0.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) ∧
    WuMem hp h0 hL (vsL.set .work_stk2 (vsL.work_stk2.set i v)) F R
      (storeMem m i32 (h0.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  wu_st_rr hm fun h2 => wu_st_l h2 fun h3 => wu_st_rr h3 fun h5 => wu_st_r h5 (wu_st_arr32 v hi)

private theorem wu_ld_val {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < vsL.values.length)
    (hm : WuMem hp h0 hL vsL F R m) :
    loadVal m i8 (h0.values + BitVec.ofNat 64 (i8.bytes * i)) = some (vsL.values[i]'hi) :=
  wu_ld_rr hm fun h2 => wu_ld_r h2 fun h3 => wu_ld_l h3 fun h4 =>
    wu_ld_l h4 fun h5 => wu_ld_l h5 (wu_ld_arr8 hi)

private theorem wu_ld_ar {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < vsL.arena.length)
    (hm : WuMem hp h0 hL vsL F R m) :
    loadVal m i32 (h0.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (vsL.arena[i]'hi) :=
  wu_ld_rr hm fun h2 => wu_ld_r h2 fun h3 => wu_ld_l h3 fun h4 =>
    wu_ld_l h4 fun h5 => wu_ld_r h5 (wu_ld_arr32 hi)

private theorem wu_st_ar {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (v : BitVec 32)
    (hi : i < vsL.arena.length) (hm : WuMem hp h0 hL vsL F R m) :
    storeOk m i32 (h0.arena + BitVec.ofNat 64 (i32.bytes * i)) ∧
    WuMem hp h0 hL (vsL.set .arena (vsL.arena.set i v)) F R
      (storeMem m i32 (h0.arena + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  wu_st_rr hm fun h2 => wu_st_r h2 fun h3 => wu_st_l h3 fun h4 =>
    wu_st_l h4 fun h5 => wu_st_r h5 (wu_st_arr32 v hi)

private theorem wu_st_ext {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (v : BitVec 32)
    (hi : i < vsL.extend_stk.length) (hm : WuMem hp h0 hL vsL F R m) :
    storeOk m i32 (h0.extend_stk + BitVec.ofNat 64 (i32.bytes * i)) ∧
    WuMem hp h0 hL (vsL.set .extend_stk (vsL.extend_stk.set i v)) F R
      (storeMem m i32 (h0.extend_stk + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  wu_st_rr hm fun h2 => wu_st_r h2 fun h3 => wu_st_l h3 fun h4 =>
    wu_st_r h4 fun h5 => wu_st_l h5 (wu_st_arr32 v hi)

private theorem wu_ld_scr {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat}
    (hi : i < vsL.scratch_buf.length) (hm : WuMem hp h0 hL vsL F R m) :
    loadVal m i32 (h0.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) =
      some (vsL.scratch_buf[i]'hi) :=
  wu_ld_rr hm fun h2 => wu_ld_r h2 fun h3 => wu_ld_l h3 fun h4 =>
    wu_ld_r h4 fun h5 => wu_ld_r h5 (wu_ld_arr32 hi)

private theorem wu_st_scr {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {F : ElimExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (v : BitVec 32)
    (hi : i < vsL.scratch_buf.length) (hm : WuMem hp h0 hL vsL F R m) :
    storeOk m i32 (h0.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) ∧
    WuMem hp h0 hL (vsL.set .scratch_buf (vsL.scratch_buf.set i v)) F R
      (storeMem m i32 (h0.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  wu_st_rr hm fun h2 => wu_st_r h2 fun h3 => wu_st_l h3 fun h4 =>
    wu_st_r h4 fun h5 => wu_st_r h5 (wu_st_arr32 v hi)

private def WuQPost (F : ElimExtraFrame) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    BveWeakenFrame h0 h' → ArrLensOk h' bveWeakenUnitArrs vs' →
    vs'.values = vs0.values → vs'.q_stamp = vs0.q_stamp → vs'.score = vs0.score →
    ScrFrame vs0.scratch_buf vs'.scratch_buf (bveHeapIdx h0) (bveHeapIdx h0 + 1) →
    (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
    ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena →
    Arena.arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena →
    ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
      vs'.arena vs'.watch_vec vs'.watch_stk →
    arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
    (Eq (h'.At hp) ⋆ ArrSet h' bveWeakenUnitArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m'

private def WuHdr (h0 hL : FullHdr) (vsL : ArrVals) : Prop :=
  BveWeakenFrame h0 hL ∧ hL.extend_len = h0.extend_len ∧ ArrLensOk hL bveWeakenUnitArrs vsL

private def WuFix (h0 : FullHdr) (vs0 : ArrVals) (hL : FullHdr) (vsL : ArrVals) : Prop :=
  vsL.values = vs0.values ∧ vsL.q_stamp = vs0.q_stamp ∧ vsL.score = vs0.score ∧
  ScrFrame vs0.scratch_buf vsL.scratch_buf (bveHeapIdx h0) (bveHeapIdx h0 + 1) ∧
  (vsL.scratch_buf[bveHeapIdx hL]?.getD 0#32).toNat ≤ hL.cur_vars.toNat

private def WuAr (F_cur : List (List Nat)) (h0 : FullHdr) (vs0 : ArrVals)
    (hL : FullHdr) (vsL : ArrVals) : Prop :=
  ArenaClausesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena ∧
  Arena.arenaLargeSrchOk (arenaClauseRefs vsL.arena hL.arena_len.toNat) vsL.arena ∧
  ArenaVarsNodup hL.arena_len.toNat vsL.arena ∧
  ModeWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat hL.wlen.toNat hL.dense_mode
    vsL.arena vsL.watch_vec vsL.watch_stk ∧
  arenaClauseRefs vsL.arena hL.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat

private def WuInv (F : ElimExtraFrame) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (hL : FullHdr) (vsL : ArrVals) (mL : Mem 64) : Prop :=
  WuHdr h0 hL vsL ∧ WuFix h0 vs0 hL vsL ∧ WuAr F_cur h0 vs0 hL vsL ∧ WuMem hp h0 hL vsL F R mL

/-! ## 3. Callee & Invariant Transition Bridges on `WuInv` -/

private theorem wu_inv_ws2 {F : ElimExtraFrame} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h h2 : FullHdr} {vs vs2 : ArrVals} {R : Mem 64 → Prop} {m2 m' : Mem 64}
    {ws2' : List (BitVec 32)} (hi : WuInv F F_cur hp h vs R h2 vs2 m2)
    (hlen : ws2'.length = vs2.work_stk2.length)
    (hm' : WuMem hp h h2 (vs2.set .work_stk2 ws2') F R m') :
    WuInv F F_cur hp h vs R h2 (vs2.set .work_stk2 ws2') m' :=
  ⟨⟨hi.1.1, hi.1.2.1, elim_arrLensOk_set hi.1.2.2 .work_stk2 ws2'
      (hlen.trans (hi.1.2.2 .work_stk2 (by decide)))⟩,
   hi.2.1, hi.2.2.1, hm'⟩

private theorem wu_delBin_call {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {hp : BitVec 64} {blk_lit ot : BitVec 32} {h hL : FullHdr}
    {vs vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post τ} {X : XPost} {mL : Mem 64}
    {k : Tup Val [] → Expr Val Cont τ}
    (hb : BveWeakenBounds h) (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F))
    (hi : WuInv F F_cur hp h vs R hL vsL mL)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat) (hot : ot.toNat < 2 * h.cur_vars.toNat)
    (hk : ∀ h2 vs2 m2, WuInv F F_cur hp h vs R h2 vs2 m2 → wp Γ Q X (k ()) m2) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := []) "kissat_delete_binary"
      (.var hp, .var blk_lit, .var ot, ()) k) mL := by
  have hfr := hi.1.1; have hl := hi.1.2.2; have hwat := hi.2.2.1.2.2.2.1
  have hmv : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hwc : hL.wcap = h.wcap := congrArg FullHdrCfg.wcap hfr.cfg
  have hpf : hL.flags = h.flags := congrArg FullHdrCfg.flags hfr.cfg
  have hpwv : hL.watch_vec = h.watch_vec := congrArg FullHdrCfg.watch_vec hfr.cfg
  have hpws : hL.watch_stk = h.watch_stk := congrArg FullHdrCfg.watch_stk hfr.cfg
  refine wp_call_of_spec _ _ (hDb _ mL _ X ?_)
  dsimp only [deleteBinarySpecWith, vals, Arg.val]
  refine ⟨hL, vsL.flags, vsL.watch_vec, vsL.watch_stk, WuHp h vsL ⋆ (WuRo h vsL ⋆ R),
    hmv.symm ▸ hb.max_vars_lt, hwc.symm ▸ hb.wcap_lt,
    by rw [hfr.cur_vars, hmv]; exact hb.cur_vars_le, by rw [hfr.wlen, hwc]; exact hb.wlen_le,
    hl .flags (by decide), hl .watch_vec (by decide), hl .watch_stk (by decide),
    modeWatchesInv_layout hwat,
    hmv.symm ▸ Nat.lt_of_lt_of_le hblk (Nat.mul_le_mul_left 2 hb.cur_vars_le),
    hmv.symm ▸ Nat.lt_of_lt_of_le hot (Nat.mul_le_mul_left 2 hb.cur_vars_le),
    hpf.symm ▸ hpwv.symm ▸ hpws.symm ▸ wu_db_mem_eq ▸ hi.2.2.2,
    fun wu' nb' fl' wvec' wstk' m2 hfl' hwv' hws' _ hmw_pres hm2 => ?_⟩
  let h2 := (hL.set_wusable wu').set_num_binary nb'
  let vs2 := ((vsL.set .flags fl').set .watch_vec wvec').set .watch_stk wstk'
  exact hk h2 vs2 m2
    ⟨⟨hfr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hfr.extend_len_le, rfl⟩,
      hi.1.2.1,
      arrLensOk_congr_hdr (rfl : hL.CfgEq h2) (elim_arrLensOk_set
        (elim_arrLensOk_set (elim_arrLensOk_set hl .flags fl' hfl') .watch_vec wvec' hwv')
        .watch_stk wstk' hws')⟩,
     hi.2.1,
     ⟨hi.2.2.1.1, hi.2.2.1.2.1, hi.2.2.1.2.2.1,
      hmw_pres F_cur hL.arena_len.toNat vsL.arena hwat, hi.2.2.1.2.2.2.2⟩,
     wu_db_from (hpf ▸ hpwv ▸ hpws ▸ hm2)⟩

private theorem wu_dec_call {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {hp : BitVec 64} {hdrW : BitVec 32} {h hL : FullHdr}
    {vs vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post τ} {X : XPost} {mL : Mem 64}
    {k : Tup Val [] → Expr Val Cont τ}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hi : WuInv F F_cur hp h vs R hL vsL mL)
    (hk : ∀ m2, WuMem hp h (decClauseCountHdr hL hdrW) vsL F R m2 → wp Γ Q X (k ()) m2) :
    wp Γ Q X (.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
      (.var hp, .var hdrW, ()) k) mL :=
  wp_call_of_spec _ _ (hDec _ mL _ X
    ⟨hL, WuAct h vsL ⋆ (WuRo h vsL ⋆ R), sep_assoc (Eq (hL.At hp)) (F hp hL) _ ▸ hi.2.2.2,
     fun m2 hm2 => hk m2 (show (Eq ((decClauseCountHdr hL hdrW).At hp) ⋆ (F hp _ ⋆ _)) m2 from
       (sep_assoc (Eq ((decClauseCountHdr hL hdrW).At hp)) (F hp _) _).symm ▸ hm2)⟩)

private theorem wu_push_call {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    {R : Mem 64 → Prop} {mL m1 : Mem 64} {hidx ov : BitVec 32} {fl1 : List (BitVec 32)}
    {k : Tup Val [i64] → Expr Val Cont τ} {Q : Post τ} {X : XPost}
    (hb : BveWeakenBounds h0) (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hi : WuInv F F_cur hp h0 vs0 R hL vsL mL) (hhidx : hidx.toNat = bveHeapIdx h0)
    (hsc_lt : hidx.toNat < vsL.scratch_buf.length)
    (hm1 : WuMem hp h0 hL (vsL.set .flags fl1) F R m1)
    (hK : ∀ hlen' ws1' ss' m2, hlen'.toNat ≤ hL.cur_vars.toNat →
      ws1'.length = 2 * hL.max_vars.toNat → ss'.length = hL.max_vars.toNat →
      WuMem hp h0 hL (((vsL.set .flags fl1).set .work_stk1 ws1').set .sim_sig ss') F R m2 →
      wp Γ Q X (k (hlen', ())) m2) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_elim_heap_push"
      (.var hp, .var ((vsL.scratch_buf[hidx.toNat]'hsc_lt).setWidth 64), .var ov, ()) k) m1 := by
  have hfr := hi.1.1; have hl := hi.1.2.2; have hwat := hi.2.2.1.2.2.2.1
  have hmv : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hwc : hL.wcap = h0.wcap := congrArg FullHdrCfg.wcap hfr.cfg
  have hpwv : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hfr.cfg
  have hpws : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hfr.cfg
  have hpqs : hL.q_stamp = h0.q_stamp := congrArg FullHdrCfg.q_stamp hfr.cfg
  have hpsc : hL.score = h0.score := congrArg FullHdrCfg.score hfr.cfg
  have hpw1 : hL.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hfr.cfg
  have hpw2 : hL.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hfr.cfg
  have hpss : hL.sim_sig = h0.sim_sig := congrArg FullHdrCfg.sim_sig hfr.cfg
  have hcur_le : ((vsL.scratch_buf[hidx.toNat]'hsc_lt).setWidth 64).toNat ≤ hL.cur_vars.toNat := by
    have hhi := hi.2.1.2.2.2.2
    rw [wu_bveHeapIdx_eq hfr.cfg, ← hhidx, List.getElem?_eq_getElem hsc_lt, Option.getD_some] at hhi
    rw [wu_z64]; exact hhi
  refine wp_call_of_spec _ _ (hPush _ m1 _ X ?_)
  dsimp only [elimHeapPushSpecWith, vals, Arg.val]
  exact ⟨hL, vsL.watch_vec, vsL.watch_stk, vsL.q_stamp, vsL.work_stk1, vsL.work_stk2,
    vsL.score, vsL.sim_sig, array (t := i32) h0.flags fl1 ⋆ (WuRo h0 vsL ⋆ R),
    ⟨⟨hmv.symm ▸ hb.max_vars_lt, hwc.symm ▸ hb.wcap_lt,
      by rw [hfr.cur_vars, hmv]; exact hb.cur_vars_le, by rw [hfr.wlen, hwc]; exact hb.wlen_le,
      hl .watch_vec (by decide), hl .watch_stk (by decide), hl .q_stamp (by decide),
      hl .score (by decide)⟩,
     ⟨hmv.symm ▸ hb.max_vars_lt, by rw [hfr.cur_vars, hmv]; exact hb.cur_vars_le,
      hl .work_stk1 (by decide), hl .sim_sig (by decide)⟩⟩,
    hl .work_stk2 (by decide), modeWatchesInv_layout hwat,
    hpwv.symm ▸ hpws.symm ▸ hpqs.symm ▸ hpsc.symm ▸ hpw1.symm ▸ hpss.symm ▸ hpw2.symm ▸
      wu_push_mem_eq ▸ hm1,
    fun hlen' ws1' ss' m2 hws1' hss' hbd hm2 =>
      hK hlen' ws1' ss' m2 (hbd hcur_le) hws1' hss'
        (wu_push_from (hpwv ▸ hpws ▸ hpqs ▸ hpsc ▸ hpw1 ▸ hpss ▸ hpw2 ▸ hm2))⟩

private theorem wu_inv_after_push {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop}
    {mL m2 : Mem 64} {hidx : BitVec 32} {hlen' : BitVec 64}
    {fl1 ws1' : List (BitVec 32)} {ss' : List (BitVec 64)}
    (hb : BveWeakenBounds h0) (hi : WuInv F F_cur hp h0 vs0 R hL vsL mL)
    (hhidx : hidx.toNat = bveHeapIdx h0) (hfl1_len : fl1.length = vsL.flags.length)
    (hws1' : ws1'.length = 2 * hL.max_vars.toNat) (hss' : ss'.length = hL.max_vars.toNat)
    (hbd : hlen'.toNat ≤ hL.cur_vars.toNat)
    (hm2 : WuMem hp h0 hL ((((vsL.set .flags fl1).set .work_stk1 ws1').set .sim_sig ss').set
      .scratch_buf (vsL.scratch_buf.set hidx.toNat (hlen'.setWidth 32))) F R m2) :
    WuInv F F_cur hp h0 vs0 R hL
      ((((vsL.set .flags fl1).set .work_stk1 ws1').set .sim_sig ss').set
        .scratch_buf (vsL.scratch_buf.set hidx.toNat (hlen'.setWidth 32))) m2 := by
  have hfr := hi.1.1; have hl := hi.1.2.2
  have hscr_len : vsL.scratch_buf.length = h0.scratch_cap.toNat :=
    (hl .scratch_buf (by decide)).trans
      (congrArg BitVec.toNat (congrArg FullHdrCfg.scratch_cap hfr.cfg))
  have hlt : bveHeapIdx h0 < vsL.scratch_buf.length := hscr_len.symm ▸ wu_bveHeapIdx_lt hb
  have hlen_lt32 : hlen'.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hbd (hfr.cur_vars.symm ▸
    Nat.lt_of_le_of_lt hb.cur_vars_le (Nat.lt_trans hb.max_vars_lt (by decide)))
  have hhi' : ((vsL.scratch_buf.set hidx.toNat (hlen'.setWidth 32))[bveHeapIdx hL]?.getD
      0#32).toNat ≤ hL.cur_vars.toNat := by
    rw [wu_bveHeapIdx_eq hfr.cfg, hhidx, List.getElem?_set_self hlt, Option.getD_some,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlen_lt32]
    exact hbd
  exact ⟨⟨hfr, hi.1.2.1, elim_arrLensOk_set (elim_arrLensOk_set (elim_arrLensOk_set
      (elim_arrLensOk_set hl .flags fl1 (hfl1_len.trans (hl .flags (by decide))))
      .work_stk1 ws1' hws1') .sim_sig ss' hss')
      .scratch_buf _ (List.length_set.trans (hl .scratch_buf (by decide)))⟩,
    ⟨hi.2.1.1, hi.2.1.2.1, hi.2.1.2.2.1,
     by rw [hhidx]; exact wu_scrFrame_set hi.2.1.2.2.2.1, hhi'⟩,
    hi.2.2.1, hm2⟩

private theorem wu_inv_after_mark_garb {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h hL : FullHdr} {vs vsL : ArrVals} {R : Mem 64 → Prop} {mL m3 : Mem 64}
    {w : BitVec 32} (hb : BveWeakenBounds h) (hF : ElimFrameOk F)
    (hiL : WuInv F F_cur hp h vs R hL vsL mL)
    (hrefL : w.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hw_ar : w.toNat < vsL.arena.length) (hw2_ar : w.toNat + 2 < vsL.arena.length)
    (har_l : vsL.arena.length = h.arena_cap.toNat)
    (hm3 : (Eq (((decClauseCountHdr hL (vsL.arena[w.toNat]'hw_ar)).set_arena_garbage
      ((decClauseCountHdr hL (vsL.arena[w.toNat]'hw_ar)).arena_garbage + 3#64 +
        (vsL.arena[w.toNat + 2]'hw2_ar).setWidth 64)).At hp) ⋆
      (F hp (decClauseCountHdr hL (vsL.arena[w.toNat]'hw_ar)) ⋆
        (WuAct h (vsL.set .arena (vsL.arena.set w.toNat ((vsL.arena[w.toNat]'hw_ar) |||
          0x00080000#32))) ⋆
          (WuRo h (vsL.set .arena (vsL.arena.set w.toNat ((vsL.arena[w.toNat]'hw_ar) |||
            0x00080000#32))) ⋆ R)))) m3) :
    let hdrW := vsL.arena[w.toNat]'hw_ar
    let h2 := decClauseCountHdr hL hdrW
    let h3 := h2.set_arena_garbage
      (h2.arena_garbage + 3#64 + (vsL.arena[w.toNat + 2]'hw2_ar).setWidth 64)
    WuInv F F_cur hp h vs R h3 (vsL.set .arena (vsL.arena.set w.toNat (hdrW ||| 0x00080000#32)))
      m3 := by
  dsimp only
  let hdrW := vsL.arena[w.toNat]'hw_ar
  let h2 := decClauseCountHdr hL hdrW
  let h3 := h2.set_arena_garbage
    (h2.arena_garbage + 3#64 + (vsL.arena[w.toNat + 2]'hw2_ar).setWidth 64)
  let ar1 := vsL.arena.set w.toNat (hdrW ||| 0x00080000#32)
  obtain ⟨hcfg2, hel2, hfr2⟩ := wu_dec_props (hdr := hdrW) hiL.1.1
  have hfr3 : BveWeakenFrame h h3 := hfr2.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, hfr2.extend_len_le, rfl⟩
  have hal_bd : hL.arena_len.toNat ≤ vsL.arena.length :=
    har_l.symm ▸ hiL.1.1.arena_len ▸ hb.arena_len_le
  have hmg := arenaClausesInv_markGarb hal_bd hiL.2.2.1.1 hrefL
  have har1_eq : ar1 = vsL.arena.set w.toNat (arenaHdr vsL.arena w.toNat ||| 0x00080000#32) := by
    dsimp only [ar1]; unfold arenaHdr; rw [List.getElem?_eq_getElem hw_ar, Option.getD_some]
  have hcv3 : h3.cur_vars = hL.cur_vars := hfr3.cur_vars.trans hiL.1.1.cur_vars.symm
  have hal3 : h3.arena_len = hL.arena_len := hfr3.arena_len.trans hiL.1.1.arena_len.symm
  have hwl3 : h3.wlen = hL.wlen := hfr3.wlen.trans hiL.1.1.wlen.symm
  have hdm3 : h3.dense_mode = hL.dense_mode := hfr3.dense_mode.trans hiL.1.1.dense_mode.symm
  have hl2 := arrLensOk_congr_hdr hcfg2 hiL.1.2.2
  exact ⟨⟨hfr3, hel2.trans hiL.1.2.1, arrLensOk_congr_hdr (rfl : h2.CfgEq h3)
      (elim_arrLensOk_set hl2 .arena ar1 (List.length_set.trans (hl2 .arena (by decide))))⟩,
    ⟨hiL.2.1.1, hiL.2.1.2.1, hiL.2.1.2.2.1, hiL.2.1.2.2.2.1,
     by rw [wu_bveHeapIdx_eq hfr3.cfg, ← wu_bveHeapIdx_eq hiL.1.1.cfg, hcv3]
        exact hiL.2.1.2.2.2.2⟩,
    ⟨by show ArenaClausesInv F_cur h3.cur_vars.toNat h3.arena_len.toNat ar1
        rw [hcv3, hal3, har1_eq]; exact hmg.2.1,
     by show Arena.arenaLargeSrchOk (arenaClauseRefs ar1 h3.arena_len.toNat) ar1
        rw [hal3, har1_eq]; exact arenaLargeSrchOk_markGarb hal_bd hiL.2.2.1.1 hrefL hiL.2.2.1.2.1,
     by show ArenaVarsNodup h3.arena_len.toNat ar1
        rw [hal3, har1_eq]; exact hmg.2.2.1 hiL.2.2.1.2.2.1,
     by show ModeWatchesInv F_cur h3.cur_vars.toNat h3.arena_len.toNat h3.wlen.toNat h3.dense_mode
          ar1 vsL.watch_vec vsL.watch_stk
        rw [hcv3, hal3, hwl3, hdm3]
        exact modeWatchesInv_with_refs hiL.2.2.1.2.2.2.1
          (fun r hr => by rw [har1_eq, hmg.1]; exact hr),
     by show arenaClauseRefs ar1 h3.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat
        rw [hal3, har1_eq, hmg.1]; exact hiL.2.2.1.2.2.2.2⟩,
    wu_mem_F_eq (hF hp h2 h3 rfl) hm3⟩

/-! ## 4. Compact C0 Sub-Expression ASTs -/

private def wuLd64 {τ : List Ty} (hp : Val i64) (off : BitVec 64)
    (k : Val i64 → Expr Val Cont τ) : Expr Val Cont τ :=
  .let_ ⟨.add i64, (.var hp, .imm off, ())⟩ fun p => .load i64 (.var p.1) k

private def wuPtr {τ : List Ty} (b : Val i64) (i : Val i32)
    (k : Val i64 → Expr Val Cont τ) : Expr Val Cont τ :=
  .let_ ⟨.zext 32 64, (.var i, ())⟩ fun z =>
  .let_ ⟨.mul i64, (.var z.1, .imm 4#64, ())⟩ fun o =>
  .let_ ⟨.add i64, (.var b, .var o.1, ())⟩ fun a => k a.1

private def wuWvLd {τ : List Ty} (wvec : Val i64) (l : Val i32)
    (k : Val i32 → Expr Val Cont τ) : Expr Val Cont τ :=
  .let_ ⟨.zext 32 64, (.var l, ())⟩ fun p0 =>
  .let_ ⟨.sext 32 64, (.imm 1#32, ())⟩ fun p1 =>
  .let_ ⟨.shl i64, (.var p0.1, .var p1.1, ())⟩ fun p2 =>
  .let_ ⟨.add i64, (.var p2.1, .imm 1#64, ())⟩ fun p3 =>
  .let_ ⟨.mul i64, (.var p3.1, .imm 4#64, ())⟩ fun p4 =>
  .let_ ⟨.add i64, (.var wvec, .var p4.1, ())⟩ fun p5 => .load i32 (.var p5.1) k

private def wuOccDecSubExpr {τ : List Ty} (occ_p : BitVec 64)
    (lit old_l new_l : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  .let_ ⟨.cmp .ult i32 .bool rfl, (.var new_l, .var old_l, ())⟩ fun p =>
  .jnz (.var p.1)
    (.let_ ⟨.sub i32, (.var old_l, .var new_l, ())⟩ fun pd =>
     wuPtr occ_p lit fun p3 =>
     .group (sig := [[i32]]) (fun _ => Blocks.cons (fun pv =>
       .store (.var pv.1) (.var p3) (.jump J ())) Blocks.nil) fun Js =>
     wuPtr occ_p lit fun p6 => .load i32 (.var p6) fun ld0 =>
     .let_ ⟨.cmp .ugt i32 .bool rfl, (.var ld0, .var pd.1, ())⟩ fun p7 =>
     .jnz (.var p7.1)
       (wuPtr occ_p lit fun p10 => .load i32 (.var p10) fun ld1 =>
        .let_ ⟨.sub i32, (.var ld1, .var pd.1, ())⟩ fun p11 => .jump Js.1 (.var p11.1, ()))
       (.jump Js.1 (.imm 0#32, ())))
    (.jump J ())

private def wuOccDecBinExpr {τ : List Ty} (hp wvec_p : BitVec 64)
    (blk_lit ot old_b old_o : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  wuLd64 hp 1136#64 fun ld =>
  .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld, .imm 1#64, ())⟩ fun p1 =>
  .jnz (.var p1.1)
    (wuLd64 hp 856#64 fun occ_p =>
     wuWvLd wvec_p blk_lit fun new_b =>
     .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
       .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump J ()) Blocks.nil) fun Jo =>
       .let_ ⟨.cmp .ne i32 .bool rfl, (.var ot, .var blk_lit, ())⟩ fun p9 =>
       .jnz (.var p9.1)
         (wuWvLd wvec_p ot fun new_o =>
          .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Jo.1 ()) Blocks.nil)
            fun Jo2 => wuOccDecSubExpr occ_p ot old_o new_o Jo2.1)
         (.jump Jo.1 ())) Blocks.nil) fun Jb =>
     wuOccDecSubExpr occ_p blk_lit old_b new_b Jb.1)
    (.jump J ())

private def wuPushCandExpr {τ : List Ty} (hp fl_p vals_p scr_p cv : BitVec 64)
    (v bv hidx : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  .let_ ⟨.zext 32 64, (.var v, ())⟩ fun p0 =>
  .let_ ⟨.cmp .ult i64 .bool rfl, (.var p0.1, .var cv, ())⟩ fun p1 =>
  .jnz (.var p1.1)
    (.let_ ⟨.cmp .ne i32 .bool rfl, (.var v, .var bv, ())⟩ fun p2 =>
     .jnz (.var p2.1)
       (wuPtr fl_p v fun p5 => .load i32 (.var p5) fun ld0 =>
        .let_ ⟨.and i32, (.var ld0, .imm 1#32, ())⟩ fun p6 =>
        .let_ ⟨.cmp .ne i32 .bool rfl, (.var p6.1, .imm 0#32, ())⟩ fun p7 =>
        .jnz (.var p7.1)
          (wuPtr fl_p v fun p10 => .load i32 (.var p10) fun ld1 =>
           .let_ ⟨.and i32, (.var ld1, .imm 2#32, ())⟩ fun p11 =>
           .let_ ⟨.cmp .eq i32 .bool rfl, (.var p11.1, .imm 0#32, ())⟩ fun p12 =>
           .jnz (.var p12.1)
             (.let_ ⟨.zext 32 64, (.var v, ())⟩ fun p13 =>
              .let_ ⟨.sext 32 64, (.imm 1#32, ())⟩ fun p14 =>
              .let_ ⟨.shl i64, (.var p13.1, .var p14.1, ())⟩ fun p15 =>
              .let_ ⟨.add i64, (.var vals_p, .var p15.1, ())⟩ fun p16 =>
              .load i8 (.var p16.1) fun ld2 =>
              .let_ ⟨.trunc 32 8, (.imm 0#32, ())⟩ fun p17 =>
              .let_ ⟨.sext 8 32, (.var ld2, ())⟩ fun p18 =>
              .let_ ⟨.sext 8 32, (.var p17.1, ())⟩ fun p19 =>
              .let_ ⟨.cmp .eq i32 .bool rfl, (.var p18.1, .var p19.1, ())⟩ fun p20 =>
              .jnz (.var p20.1)
                (wuPtr fl_p v fun p23 => wuPtr fl_p v fun p26 => .load i32 (.var p26) fun ld3 =>
                 .let_ ⟨.or i32, (.var ld3, .imm 16#32, ())⟩ fun p27 =>
                 .store (.var p27.1) (.var p23)
                   (wuPtr scr_p hidx fun p30 => wuPtr scr_p hidx fun p33 =>
                    .load i32 (.var p33) fun ld4 =>
                    .let_ ⟨.zext 32 64, (.var ld4, ())⟩ fun p34 =>
                    .call (as := [i64, i64, i32]) (bs := [i64]) "kissat_elim_heap_push"
                      (.var hp, .var p34.1, .var v, ()) fun p35 =>
                    .let_ ⟨.trunc 64 32, (.var p35.1, ())⟩ fun p36 =>
                    .store (.var p36.1) (.var p30) (.jump J ())))
                (.jump J ()))
             (.jump J ()))
          (.jump J ()))
       (.jump J ()))
    (.jump J ())

private def wuLargeLoopExpr {τ : List Ty} (hp ar_p fl_p vals_p scr_p cv : BitVec 64)
    (crW sz bv hidx : BitVec 32) (J : Cont []) : Expr Val Cont τ :=
  .group (sig := [[i32]]) (fun Js => Blocks.cons (fun j =>
    .let_ ⟨.cmp .ult i32 .bool rfl, (.var j.1, .var sz, ())⟩ fun p0 =>
    .jnz (.var p0.1)
      (.let_ ⟨.zext 32 64, (.var crW, ())⟩ fun p1 =>
       .let_ ⟨.add i64, (.var p1.1, .imm 3#64, ())⟩ fun p2 =>
       .let_ ⟨.zext 32 64, (.var j.1, ())⟩ fun p3 =>
       .let_ ⟨.add i64, (.var p2.1, .var p3.1, ())⟩ fun p4 =>
       .let_ ⟨.mul i64, (.var p4.1, .imm 4#64, ())⟩ fun p5 =>
       .let_ ⟨.add i64, (.var ar_p, .var p5.1, ())⟩ fun p6 => .load i32 (.var p6.1) fun ld =>
       .let_ ⟨.lshr i32, (.var ld, .imm 1#32, ())⟩ fun p7 =>
       .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
         .let_ ⟨.add i32, (.var j.1, .imm 1#32, ())⟩ fun p8 => .jump Js.1 (.var p8.1, ()))
         Blocks.nil) fun Js2 => wuPushCandExpr hp fl_p vals_p scr_p cv p7.1 bv hidx Js2.1)
      (.jump J ())) Blocks.nil) fun Js => .jump Js.1 (.imm 0#32, ())

private def wuBinBranchExpr {τ : List Ty} (hp fl vals scr cv : BitVec 64)
    (blk_lit w bv hidx : BitVec 32) (Jn : Cont []) : Expr Val Cont τ :=
  .let_ ⟨.and i32, (.var w, .imm 0x7FFFFFFF#32, ())⟩ fun ot =>
  wuLd64 hp 104#64 fun wvec =>
  wuWvLd wvec blk_lit fun old_b => wuWvLd wvec ot.1 fun old_o =>
  .call (as := [i64, i32, i32]) (bs := []) "kissat_delete_binary"
    (.var hp, .var blk_lit, .var ot.1, ()) fun _ =>
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    .let_ ⟨.lshr i32, (.var ot.1, .imm 1#32, ())⟩ fun ov =>
    .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Jn ()) Blocks.nil) fun Js =>
      wuPushCandExpr hp fl vals scr cv ov.1 bv hidx Js.1) Blocks.nil) fun Jb =>
    wuOccDecBinExpr hp wvec blk_lit ot.1 old_b old_o Jb.1

private def wuLargeBranchExpr {τ : List Ty} (hp ar fl vals scr cv : BitVec 64)
    (w bv hidx : BitVec 32) (Jn : Cont []) : Expr Val Cont τ :=
  wuPtr ar w fun pw => .load i32 (.var pw) fun whdr =>
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Jn ()) Blocks.nil) fun Jl =>
  .let_ ⟨.and i32, (.var whdr, .imm 0x00080000#32, ())⟩ fun wg =>
  .let_ ⟨.cmp .eq i32 .bool rfl, (.var wg.1, .imm 0#32, ())⟩ fun cg =>
  .jnz (.var cg.1)
    (.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
      (.var hp, .var whdr, ()) fun _ =>
     .let_ ⟨.zext 32 64, (.var w, ())⟩ fun zw2 =>
     .let_ ⟨.add i64, (.var zw2.1, .imm 2#64, ())⟩ fun w2 =>
     .let_ ⟨.mul i64, (.var w2.1, .imm 4#64, ())⟩ fun ow2 =>
     .let_ ⟨.add i64, (.var ar, .var ow2.1, ())⟩ fun pw2 => .load i32 (.var pw2.1) fun sz =>
     wuPtr ar w fun pw3 =>
     .let_ ⟨.or i32, (.var whdr, .imm 0x00080000#32, ())⟩ fun gh =>
     .store (.var gh.1) (.var pw3)
       (wuLd64 hp 472#64 fun ag =>
        .let_ ⟨.add i64, (.var ag, .imm 3#64, ())⟩ fun ag3 =>
        .let_ ⟨.zext 32 64, (.var sz, ())⟩ fun zsz =>
        .let_ ⟨.add i64, (.var ag3.1, .var zsz.1, ())⟩ fun agn =>
        .let_ ⟨.add i64, (.var hp, .imm 472#64, ())⟩ fun pag =>
        .store (.var agn.1) (.var pag.1)
          (wuLargeLoopExpr hp ar fl vals scr cv w sz bv hidx Jl.1)))
    (.jump Jl.1 ())

private def wuExitExpr (hp : BitVec 64) (blk_lit : BitVec 32) : Expr Val Cont [.bool] :=
  wuLd64 hp 896#64 fun ext => wuLd64 hp 912#64 fun p =>
  .let_ ⟨.mul i64, (.var p, .imm 4#64, ())⟩ fun o =>
  .let_ ⟨.add i64, (.var ext, .var o.1, ())⟩ fun pe =>
  .let_ ⟨.and i32, (.var blk_lit, .imm 0x7FFFFFFF#32, ())⟩ fun bl =>
  .let_ ⟨.or i32, (.var bl.1, .imm 0x80000000#32, ())⟩ fun ew =>
  .store (.var ew.1) (.var pe.1)
    (.let_ ⟨.add i64, (.var p, .imm 1#64, ())⟩ fun p1 =>
     .let_ ⟨.add i64, (.var hp, .imm 912#64, ())⟩ fun pel =>
     .store (.var p1.1) (.var pel.1) (.ret (.imm true, ())))

private def wuLoopExpr (hp : BitVec 64) (blk_lit off cnt : BitVec 32)
    (scr ar fl vals cv : BitVec 64) (hidx bv : BitVec 32) : Expr Val Cont [.bool] :=
  .group (sig := [[i32]]) (fun Jlp => Blocks.cons (fun pi =>
    .let_ ⟨.cmp .ult i32 .bool rfl, (.var pi.1, .var cnt, ())⟩ fun ci =>
    .jnz (.var ci.1)
      (.let_ ⟨.add i32, (.var off, .var pi.1, ())⟩ fun oi =>
       wuPtr scr oi.1 fun poi => .load i32 (.var poi) fun w =>
       .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
         .let_ ⟨.add i32, (.var pi.1, .imm 1#32, ())⟩ fun ni => .jump Jlp.1 (.var ni.1, ()))
         Blocks.nil) fun Jn =>
       .let_ ⟨.and i32, (.var w, .imm 0x80000000#32, ())⟩ fun wb =>
       .let_ ⟨.cmp .ne i32 .bool rfl, (.var wb.1, .imm 0#32, ())⟩ fun cb =>
       .jnz (.var cb.1)
         (wuBinBranchExpr hp fl vals scr cv blk_lit w bv hidx Jn.1)
         (wuLargeBranchExpr hp ar fl vals scr cv w bv hidx Jn.1))
      (wuExitExpr hp blk_lit)) Blocks.nil) fun Jlp => .jump Jlp.1 (.imm 0#32, ())

private def wuEntryExpr (hp : BitVec 64) (blk_lit cnt : BitVec 32)
    (K : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 →
      Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ ⟨.cmp .eq i32 .bool rfl, (.var cnt, .imm 0#32, ())⟩ fun c0 =>
  .jnz (.var c0.1) (.ret (.imm true, ()))
    (wuLd64 hp 912#64 fun el => wuLd64 hp 904#64 fun ec =>
     .let_ ⟨.cmp .uge i64 .bool rfl, (.var el, .var ec, ())⟩ fun cf =>
     .jnz (.var cf.1) (.ret (.imm false, ()))
       (wuLd64 hp 920#64 fun scr => wuLd64 hp 112#64 fun ar =>
        wuLd64 hp 800#64 fun fl => wuLd64 hp 64#64 fun vals => wuLd64 hp 776#64 fun cv =>
        .group (sig := [[i32]]) (fun _ => Blocks.cons (fun ph =>
          .let_ ⟨.lshr i32, (.var blk_lit, .imm 1#32, ())⟩ fun bv =>
            K scr ar fl vals cv ph.1 bv.1) Blocks.nil) fun Jh =>
        wuLd64 hp 928#64 fun sc =>
          .let_ ⟨.cmp .uge i64 .bool rfl, (.var sc, .imm 16384#64, ())⟩ fun c16 =>
          .jnz (.var c16.1) (.jump Jh.1 (.imm 4133#32, ())) (.jump Jh.1 (.imm 1059#32, ()))))

/-! ## 5. Modular Phase WP Proofs -/

private theorem wu_occ_dec_sub_wp {τ : List Ty} {Γ : Env} {Q : Post τ} {X : XPost}
    {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals} {F : ElimExtraFrame} {R : Mem 64 → Prop}
    {lit old_l new_l : BitVec 32} {m : Mem 64} {J : Cont []}
    (hlit : lit.toNat < vsL.work_stk2.length) (hm : WuMem hp h0 hL vsL F R m)
    (hJ : ∀ ws2' m', ws2'.length = vsL.work_stk2.length →
      WuMem hp h0 hL (vsL.set .work_stk2 ws2') F R m' → J () m') :
    wp Γ Q X (wuOccDecSubExpr h0.work_stk2 lit old_l new_l J) m := by
  dsimp only [wuOccDecSubExpr, wuPtr]
  refine wu_jnz_ult rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJ _ m rfl hm))
  refine head_wp_sub rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| wp_join_state1 (t := i32) (fun x : BitVec 32 => x)
      (fun _ m' => m' = m) ?_ ?_
  · intro _ nv _ h; subst h; rw [Blocks.get_here]
    have hst := wu_st_ws2 nv hlit hm
    exact ⟨wu_addr4 h0.work_stk2 _ (wu_z64 lit) ▸ hst.1,
      head_wp_jump rfl rfl (hJ _ _ List.length_set
        (wu_addr4 h0.work_stk2 _ (wu_z64 lit) ▸ hst.2))⟩
  · intro _ hJs
    exact wu_ld32_u32 rfl (wu_ld_ws2 hlit hm) <|
      wu_jnz_ugt rfl rfl
        (fun _ => wu_ld32_u32 rfl (wu_ld_ws2 hlit hm) <|
          head_wp_sub rfl rfl <| head_wp_jump rfl rfl (hJs _ m rfl))
        (fun _ => head_wp_jump rfl rfl (hJs 0#32 m rfl))

private theorem wu_occ_dec_bin_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost} {hp : BitVec 64}
    {blk_lit ot old_b old_o : BitVec 32} {h h2 : FullHdr} {vs vs2 : ArrVals}
    {R : Mem 64 → Prop} {m2 : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h) (hi : WuInv F F_cur hp h vs R h2 vs2 m2)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat) (hot : ot.toNat < 2 * h.cur_vars.toNat)
    (hJ : ∀ ws2' m', WuInv F F_cur hp h vs R h2 (vs2.set .work_stk2 ws2') m' → J () m') :
    wp Γ Q X (wuOccDecBinExpr hp h.watch_vec blk_lit ot old_b old_o J) m2 := by
  dsimp only [wuOccDecBinExpr, wuLd64, wuWvLd]
  have hfr := hi.1.1; have hl := hi.1.2.2; have hm := hi.2.2.2
  have hmv2 : h2.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hpw2 : h2.work_stk2 = h.work_stk2 := congrArg FullHdrCfg.work_stk2 hfr.cfg
  have hwv_l : vs2.watch_vec.length = 4 * h.max_vars.toNat := hmv2 ▸ hl .watch_vec (by decide)
  have hws2_l : vs2.work_stk2.length = 2 * h.max_vars.toNat := hmv2 ▸ hl .work_stk2 (by decide)
  have hblk_w : blk_lit.toNat < vs2.work_stk2.length :=
    hws2_l.symm ▸ Nat.lt_of_lt_of_le hblk (Nat.mul_le_mul_left 2 hb.cur_vars_le)
  have hot_w : ot.toNat < vs2.work_stk2.length :=
    hws2_l.symm ▸ Nat.lt_of_lt_of_le hot (Nat.mul_le_mul_left 2 hb.cur_vars_le)
  have hblk_v : 2 * blk_lit.toNat + 1 < vs2.watch_vec.length :=
    hwv_l.symm ▸ wu_2x_add1_lt (Nat.lt_of_lt_of_le hblk (Nat.mul_le_mul_left 2 hb.cur_vars_le))
  have hot_v : 2 * ot.toNat + 1 < vs2.watch_vec.length :=
    hwv_l.symm ▸ wu_2x_add1_lt (Nat.lt_of_lt_of_le hot (Nat.mul_le_mul_left 2 hb.cur_vars_le))
  refine wu_ld_hdr (by decide) h2.slice_ant_sz hm <|
    wu_jnz_eq rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJ vs2.work_stk2 m2 hi))
  refine wu_ld_hdr (by decide) h2.slice_work_stk2 hm <| wu_ld32_wv2 (wu_ld_wv hblk_v hm) <|
    wp_join_state0 (α := List (BitVec 32))
      (fun ws2a mA => ws2a.length = vs2.work_stk2.length ∧
        WuMem hp h h2 (vs2.set .work_stk2 ws2a) F R mA) ?_ ?_
  · intro _ ws2a mA hA; rw [Blocks.get_here]
    refine wp_join_state0 (α := List (BitVec 32))
      (fun ws2b mB => WuInv F F_cur hp h vs R h2 (vs2.set .work_stk2 ws2b) mB)
      (fun _ ws2b mB hiB => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ ws2b mB hiB)) ?_
    intro _ hJo
    refine wu_jnz_ne rfl rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl (hJo ws2a mA (wu_inv_ws2 hi hA.1 hA.2)))
    exact wu_ld32_wv2 (wu_ld_wv (vsL := vs2.set .work_stk2 ws2a) hot_v hA.2) <|
      wp_join_state0 (α := List (BitVec 32))
        (fun ws2b mB => WuInv F F_cur hp h vs R h2 (vs2.set .work_stk2 ws2b) mB)
        (fun _ ws2b mB hiB => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJo ws2b mB hiB))
        fun _ hJo2 => hpw2.symm ▸ wu_occ_dec_sub_wp (hA.1.symm ▸ hot_w) hA.2
          fun ws2b mB hlB hmB => hJo2 ws2b mB (wu_inv_ws2 hi (hlB.trans hA.1) hmB)
  · intro _ hJb
    exact hpw2.symm ▸ wu_occ_dec_sub_wp hblk_w hm fun ws2a mA hlA hmA => hJb ws2a mA ⟨hlA, hmA⟩

private theorem wu_push_cand_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost} {hp : BitVec 64} {v bv hidx : BitVec 32}
    {h hC : FullHdr} {vs vsC : ArrVals} {R : Mem 64 → Prop} {mC : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h) (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hi : WuInv F F_cur hp h vs R hC vsC mC) (hhidx : hidx.toNat = bveHeapIdx h)
    (hJ : ∀ vsC' mC', vsC'.arena = vsC.arena →
      WuInv F F_cur hp h vs R hC vsC' mC' → J () mC') :
    wp Γ Q X (wuPushCandExpr hp h.flags h.values h.scratch_buf h.cur_vars v bv hidx J) mC := by
  dsimp only [wuPushCandExpr, wuPtr]
  have hfr := hi.1.1; have hl := hi.1.2.2; have hmC := hi.2.2.2
  have hmv : hC.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hsc : hC.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr.cfg
  have hva_l : vsC.values.length = 2 * h.max_vars.toNat := hmv ▸ hl .values (by decide)
  have hfl_l : vsC.flags.length = h.max_vars.toNat := hmv ▸ hl .flags (by decide)
  have hscr_l : vsC.scratch_buf.length = h.scratch_cap.toNat := hsc ▸ hl .scratch_buf (by decide)
  have hhidx_lt : hidx.toNat < vsC.scratch_buf.length :=
    hscr_l.symm ▸ hhidx.symm ▸ wu_bveHeapIdx_lt hb
  have hskip : wp Γ Q X (.jump J ()) mC := head_wp_jump rfl rfl (hJ vsC mC rfl hi)
  refine head_wp_zext (va := v) rfl (by decide) <|
    wu_jnz_ult (va := v.setWidth 64) (vb := h.cur_vars) rfl rfl (fun hv_lt_z => ?_)
      (fun _ => hskip)
  have hv_lt : v.toNat < h.cur_vars.toNat := by rwa [wu_z64] at hv_lt_z
  have hv_fl : v.toNat < vsC.flags.length := hfl_l.symm ▸ Nat.lt_of_lt_of_le hv_lt hb.cur_vars_le
  have h2v_val : 2 * v.toNat < vsC.values.length :=
    hva_l.symm ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hv_lt hb.cur_vars_le) (by decide)
  refine wu_jnz_ne rfl rfl (fun _ => ?_) (fun _ => hskip)
  refine wu_ld32_u32 rfl (wu_ld_fl hv_fl hmC) <| wu_and_jnz_ne (fun _ => ?_) (fun _ => hskip)
  refine wu_ld32_u32 rfl (wu_ld_fl hv_fl hmC) <| wu_and_jnz_eq (fun _ => ?_) (fun _ => hskip)
  refine wu_val_shl1_jnz0 (wu_ld_val h2v_val hmC) ?_ hskip
  let fl1 := vsC.flags.set v.toNat ((vsC.flags[v.toNat]'hv_fl) ||| 16#32)
  refine wu_st32_u32_or_self (wu_ld_fl hv_fl hmC) (wu_st_fl _ hv_fl hmC) fun m1 hm1 => ?_
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wu_ld32_u32 rfl (wu_ld_scr (vsL := vsC.set .flags fl1) hhidx_lt hm1) <|
    head_wp_zext (va := vsC.scratch_buf[hidx.toNat]'hhidx_lt) rfl (by decide) <|
    wu_push_call hb hPush hi hhidx hhidx_lt hm1 fun hlen' ws1' ss' m2 hbd hws1' hss' hm2 => ?_
  have hst_sc := wu_st_scr (vsL := ((vsC.set .flags fl1).set .work_stk1 ws1').set .sim_sig ss')
    (hlen'.setWidth 32) hhidx_lt hm2
  exact head_wp_trunc (va := hlen') rfl (by decide) <|
    ⟨wu_addr4 h.scratch_buf _ (wu_z64 hidx) ▸ hst_sc.1,
     head_wp_jump rfl rfl <|
      hJ ((((vsC.set .flags fl1).set .work_stk1 ws1').set .sim_sig ss').set .scratch_buf _) _ rfl <|
       wu_inv_after_push (fl1 := fl1) hb hi hhidx List.length_set hws1' hss' hbd
         (wu_addr4 h.scratch_buf _ (wu_z64 hidx) ▸ hst_sc.2)⟩
private theorem wu_large_loop_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost} {hp : BitVec 64} {crW sz bv hidx : BitVec 32}
    {h h3 : FullHdr} {vs vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64} {J : Cont []}
    (hb : BveWeakenBounds h) (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hi3 : WuInv F F_cur hp h vs R h3 vs3 m3)
    (hcr_sz : crW.toNat + 3 + sz.toNat ≤ h.arena_cap.toNat) (hhidx : hidx.toNat = bveHeapIdx h)
    (hK : ∀ vsJ mJ, WuInv F F_cur hp h vs R h3 vsJ mJ → J () mJ) :
    wp Γ Q X (wuLargeLoopExpr hp h.arena h.flags h.values h.scratch_buf h.cur_vars
      crW sz bv hidx J) m3 := by
  dsimp only [wuLargeLoopExpr]
  refine wp_while_state1 (t := i32) (α := BitVec 32 × ArrVals) (fun s => s.1)
    (fun s => sz.toNat - s.1.toNat)
    (fun s mJ => s.1.toNat ≤ sz.toNat ∧ s.2.arena = vs3.arena ∧ WuInv F F_cur hp h vs R h3 s.2 mJ)
    (fun _ hL => head_wp_jump rfl rfl (hL (0#32, vs3) m3 ⟨Nat.zero_le _, rfl, hi3⟩)) ?_
  intro _ sJ mJ hS hJLoop; rw [Blocks.get_here]
  have hiJ := hS.2.2; have hmJ := hiJ.2.2.2
  have hac : h3.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hiJ.1.1.cfg
  have har_l : sJ.2.arena.length = h.arena_cap.toNat := hac ▸ hiJ.1.2.2 .arena (by decide)
  refine wu_jnz_ult (va := sJ.1) (vb := sz) rfl rfl (fun hj_lt => ?_)
    (fun _ => head_wp_jump rfl rfl (hK sJ.2 mJ hiJ))
  have hj1_n : (sJ.1 + 1#32).toNat = sJ.1.toNat + 1 :=
    wu_add32 (Nat.lt_of_le_of_lt hj_lt sz.isLt)
  have hcrj : crW.toNat + 3 + sJ.1.toNat < sJ.2.arena.length :=
    har_l.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) hcr_sz
  exact wu_ld32_ar3j (wu_ld_ar hcrj hmJ) <| head_wp_lshr_imm (c := 1) rfl (by decide) <|
    wp_join_state0 (α := ArrVals)
      (fun vsN mN => vsN.arena = vs3.arena ∧ WuInv F F_cur hp h vs R h3 vsN mN)
      (fun _ vsN mN hN => by
        rw [Blocks.get_here]
        exact head_wp_add (va := sJ.1) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl <|
          hJLoop (sJ.1 + 1#32, vsN) mN (hj1_n.symm ▸ Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _))
            ⟨hj1_n.symm ▸ hj_lt, hN.1, hN.2⟩)
      fun _ hN => wu_push_cand_wp hb hPush hiJ hhidx
        fun vsN mN hEq hiN => hN vsN mN ⟨hEq.trans hS.2.1, hiN⟩

private theorem wu_bin_branch_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost} {hp : BitVec 64}
    {blk_lit w bv hidx : BitVec 32} {h hL : FullHdr} {vs vsL : ArrVals}
    {R : Mem 64 → Prop} {mL : Mem 64} {Jn : Cont []}
    (hb : BveWeakenBounds h)
    (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hiL : WuInv F F_cur hp h vs R hL vsL mL)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat)
    (hot_lt : (w &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hJn : ∀ hK vsK mK, WuInv F F_cur hp h vs R hK vsK mK → Jn () mK) :
    wp Γ Q X (wuBinBranchExpr hp h.flags h.values h.scratch_buf h.cur_vars
      blk_lit w bv hidx Jn) mL := by
  dsimp only [wuBinBranchExpr, wuLd64, wuWvLd]
  have hmvL : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hiL.1.1.cfg
  have hpwvL : hL.watch_vec = h.watch_vec := congrArg FullHdrCfg.watch_vec hiL.1.1.cfg
  have hwv_l : vsL.watch_vec.length = 4 * h.max_vars.toNat :=
    hmvL ▸ hiL.1.2.2 .watch_vec (by decide)
  have hblk_v := hwv_l.symm ▸
    wu_2x_add1_lt (Nat.lt_of_lt_of_le hblk (Nat.mul_le_mul_left 2 hb.cur_vars_le))
  have hot_v := hwv_l.symm ▸
    wu_2x_add1_lt (Nat.lt_of_lt_of_le hot_lt (Nat.mul_le_mul_left 2 hb.cur_vars_le))
  have hmL := hiL.2.2.2
  exact head_wp_and (va := w) (vb := 0x7FFFFFFF#32) rfl rfl <|
    wu_ld_hdr (by decide) hL.slice_watch_vec hmL <|
    wu_ld32_wv2 (hpwvL.symm ▸ wu_ld_wv hblk_v hmL) <|
    wu_ld32_wv2 (hpwvL.symm ▸ wu_ld_wv hot_v hmL) <|
    wu_delBin_call hb hDb hiL hblk hot_lt fun h2 vs2 m2 hi2 =>
    wp_join_state0 (α := List (BitVec 32))
      (fun ws2' m' => WuInv F F_cur hp h vs R h2 (vs2.set .work_stk2 ws2') m')
      (fun _ ws2' m2' hi2' => by
        rw [Blocks.get_here]
        exact head_wp_lshr_imm (c := 1) rfl (by decide) <|
          wp_join_state0 (α := FullHdr × ArrVals)
            (fun s mK => WuInv F F_cur hp h vs R s.1 s.2 mK)
            (fun _ sK mK hiK => by
              rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJn sK.1 sK.2 mK hiK))
            fun _ hK => wu_push_cand_wp hb hPush hi2' hhidx
              fun vsK mK _ hiK => hK (h2, vsK) mK hiK)
      fun _ hJocc => hpwvL.symm ▸ wu_occ_dec_bin_wp hb hi2 hblk hot_lt hJocc

private theorem wu_large_branch_wp {τ : List Ty} {Γ : Env} {F : ElimExtraFrame}
    {F_cur : List (List Nat)} {Q : Post τ} {X : XPost} {hp : BitVec 64}
    {w bv hidx : BitVec 32} {h hL : FullHdr} {vs vsL : ArrVals}
    {R : Mem 64 → Prop} {mL : Mem 64} {Jn : Cont []}
    (hb : BveWeakenBounds h) (hF : ElimFrameOk F)
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hiL : WuInv F F_cur hp h vs R hL vsL mL)
    (hrefL : w.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hJn : ∀ hK vsK mK, WuInv F F_cur hp h vs R hK vsK mK → Jn () mK) :
    wp Γ Q X (wuLargeBranchExpr hp h.arena h.flags h.values h.scratch_buf h.cur_vars
      w bv hidx Jn) mL := by
  dsimp only [wuLargeBranchExpr, wuLd64, wuPtr]
  have hacL : hL.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hiL.1.1.cfg
  have har_l : vsL.arena.length = h.arena_cap.toNat := hacL ▸ hiL.1.2.2 .arena (by decide)
  have hwf := hiL.2.2.1.1.refs_wf _ hrefL
  have hw_ar : w.toNat < vsL.arena.length := har_l.symm ▸
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hwf.1)
      (hiL.1.1.arena_len ▸ hb.arena_len_le)
  have hw2_ar : w.toNat + 2 < vsL.arena.length := har_l.symm ▸
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hwf.1)
      (hiL.1.1.arena_len ▸ hb.arena_len_le)
  have hsz_eq : (vsL.arena[w.toNat + 2]'hw2_ar).toNat = arenaClauseSize vsL.arena w.toNat := by
    unfold arenaClauseSize; rw [List.getElem?_eq_getElem hw2_ar, Option.getD_some]
  have hcr_sz : w.toNat + 3 + (vsL.arena[w.toNat + 2]'hw2_ar).toNat ≤ h.arena_cap.toNat :=
    Nat.le_trans (hsz_eq.symm ▸ hwf.2.2.1)
      (Nat.le_trans hwf.2.2.2.1 (hiL.1.1.arena_len ▸ hb.arena_len_le))
  refine wu_ld32_u32 rfl (wu_ld_ar hw_ar hiL.2.2.2) <|
    wp_join_state0 (α := FullHdr × ArrVals) (fun s mK => WuInv F F_cur hp h vs R s.1 s.2 mK)
      (fun _ sK mK hiK => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJn _ _ _ hiK))
      fun _ hJl => wu_and_jnz_eq (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJl (_, _) mL hiL))
  exact wu_dec_call hDec hiL fun m2 hm2 =>
    wu_ld32_ar2 (wu_ld_ar hw2_ar hm2) <|
    wu_st32_u32_or (wu_st_ar (vsL.arena[w.toNat]'hw_ar ||| 0x00080000#32) hw_ar hm2) fun _ hm2' =>
    wu_add_garb_hdr hm2' fun m3 hm3 =>
    wu_large_loop_wp hb hPush (wu_inv_after_mark_garb hb hF hiL hrefL hw_ar hw2_ar har_l hm3)
      hcr_sz hhidx fun vsJ mJ hiJ => hJl (_, vsJ) mJ hiJ

private theorem wu_exit_wp {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {Q : Post [.bool]} {X : XPost} {hp : BitVec 64} {blk_lit : BitVec 32}
    {h hL : FullHdr} {vs vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64}
    (hb : BveWeakenBounds h) (hF : ElimFrameOk F)
    (hel_lt : h.extend_len.toNat < h.extend_cap.toNat)
    (hiL : WuInv F F_cur hp h vs R hL vsL mL) (hQ : WuQPost F F_cur hp h vs R Q) :
    wp Γ Q X (wuExitExpr hp blk_lit) mL := by
  dsimp only [wuExitExpr, wuLd64]
  have hfr := hiL.1.1; have hl := hiL.1.2.2
  have hec : hL.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr.cfg
  have hpe : hL.extend_stk = h.extend_stk := congrArg FullHdrCfg.extend_stk hfr.cfg
  have hext_l : vsL.extend_stk.length = h.extend_cap.toNat := hec ▸ hl .extend_stk (by decide)
  have hel_ltL : hL.extend_len.toNat < vsL.extend_stk.length :=
    hext_l.symm ▸ hiL.1.2.1.symm ▸ hel_lt
  have hel1_n : (hL.extend_len + 1#64).toNat = h.extend_len.toNat + 1 := by
    rw [hiL.1.2.1]
    exact wu_add64 (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hel_lt)
      hb.extend_cap_lt) (by decide : dimacsBound < 2 ^ 64))
  refine wu_exit_seq hiL.2.2.2 (hpe.symm ▸ wu_st_ext _ hel_ltL hiL.2.2.2) fun m2 hm2 => ?_
  let hFin := hL.set_extend_len (hL.extend_len + 1#64)
  let vsFin := vsL.set .extend_stk
    (vsL.extend_stk.set hL.extend_len.toNat ((blk_lit &&& 0x7FFFFFFF#32) ||| 0x80000000#32))
  have hcfgFin : h.CfgEq hFin := hfr.cfg
  exact hQ true hFin vsFin m2
    (hfr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hec.symm ▸ hel1_n.symm ▸ hel_lt, rfl⟩)
    (arrLensOk_congr_hdr (rfl : hL.CfgEq hFin)
      (elim_arrLensOk_set hl .extend_stk _ (List.length_set.trans (hl .extend_stk (by decide)))))
    hiL.2.1.1 hiL.2.1.2.1 hiL.2.1.2.2.1 hiL.2.1.2.2.2.1 hiL.2.1.2.2.2.2
    hiL.2.2.1.1 hiL.2.2.1.2.1 hiL.2.2.1.2.2.1 hiL.2.2.1.2.2.2.1 hiL.2.2.1.2.2.2.2
    ((wu_mem_iff (hL := hFin) (vsL := vsFin) hcfgFin).mpr (wu_mem_F_eq (hF hp hL hFin rfl) hm2))

private theorem wu_loop_wp {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {Q : Post [.bool]} {X : XPost} {hp : BitVec 64} {blk_lit off cnt hidx : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : BveWeakenBounds h) (hF : ElimFrameOk F)
    (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hel_lt : h.extend_len.toNat < h.extend_cap.toNat)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat)
    (hcap_bd : off.toNat + cnt.toNat ≤ h.scratch_cap.toNat)
    (hdisj : off.toNat + cnt.toNat ≤ bveHeapIdx h)
    (hit : ∀ k < cnt.toNat,
      BveWeakItemOk h.cur_vars.toNat h.arena_len.toNat vs.arena
        (vs.scratch_buf[off.toNat + k]?.getD 0#32))
    (hscr_len0 : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hi0 : WuInv F F_cur hp h vs R h vs m) (hQ : WuQPost F F_cur hp h vs R Q) :
    wp Γ Q X (wuLoopExpr hp blk_lit off cnt h.scratch_buf h.arena h.flags h.values h.cur_vars
      hidx (blk_lit >>> 1#32)) m := by
  dsimp only [wuLoopExpr, wuPtr]
  refine wp_while_state1 (t := i32) (α := BitVec 32 × FullHdr × ArrVals) (fun s => s.1)
    (fun s => cnt.toNat - s.1.toNat)
    (fun s mL => s.1.toNat ≤ cnt.toNat ∧ WuInv F F_cur hp h vs R s.2.1 s.2.2 mL)
    (fun _ hL => head_wp_jump rfl rfl <| hL (0#32, h, vs) m ⟨Nat.zero_le _, hi0⟩) ?_
  intro _ sL mL hLp hLoop; rw [Blocks.get_here]
  let i := sL.1; let hL := sL.2.1; let vsL := sL.2.2; have hiL := hLp.2
  refine wu_jnz_ult (va := i) (vb := cnt) rfl rfl (fun hi_lt => ?_)
    (fun _ => wu_exit_wp hb hF hel_lt hiL hQ)
  have hscL : hL.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hiL.1.1.cfg
  have hscr_l : vsL.scratch_buf.length = h.scratch_cap.toNat :=
    hscL ▸ hiL.1.2.2 .scratch_buf (by decide)
  have hidx_lt : off.toNat + i.toNat < vsL.scratch_buf.length :=
    hscr_l.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hcap_bd
  have hoffi_n : (off + i).toNat = off.toNat + i.toNat := wu_add32
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _)
      (Nat.le_trans hcap_bd (Nat.le_of_lt (Nat.lt_trans hb.scratch_cap_lt
        (by decide : dimacsBound < 2 ^ 32)))))
  have hi1_n : (i + 1#32).toNat = i.toNat + 1 := wu_add32 (Nat.lt_of_le_of_lt hi_lt cnt.isLt)
  let w := vsL.scratch_buf[off.toNat + i.toNat]'hidx_lt
  have hscr_i := hiL.2.1.2.2.2.1.2 (off.toNat + i.toNat)
    (hscr_len0.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hcap_bd)
    (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hdisj))
  have hitem : BveWeakItemOk h.cur_vars.toNat h.arena_len.toNat vs.arena w := by
    have h0 := hit i.toNat hi_lt
    rwa [← hscr_i, List.getElem?_eq_getElem hidx_lt, Option.getD_some] at h0
  refine head_wp_add (va := off) (vb := i) rfl rfl <|
    wu_ld32_u32 hoffi_n (wu_ld_scr hidx_lt hiL.2.2.2) <|
    wp_join_state0 (α := FullHdr × ArrVals) (fun s mJ => WuInv F F_cur hp h vs R s.1 s.2 mJ)
      (fun _ sJ mJ hiJ => by
        rw [Blocks.get_here]
        exact head_wp_add (va := i) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl <|
          hLoop (i + 1#32, sJ.1, sJ.2) mJ
            (hi1_n.symm ▸ Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
            ⟨hi1_n.symm ▸ hi_lt, hiJ⟩) fun _ hJn =>
    wu_and_jnz_ne (v := w) (mask := 0x80000000#32)
      (fun hbin => by
        unfold BveWeakItemOk at hitem; rw [ite_eq_left hbin] at hitem
        exact wu_bin_branch_wp hb hDb hPush hiL hblk hitem hhidx
          fun hK vsK mK hiK => hJn (hK, vsK) mK hiK)
      (fun hnb => by
        unfold BveWeakItemOk at hitem; rw [ite_eq_right (fun hne => hne hnb)] at hitem
        exact wu_large_branch_wp hb hF hDec hPush hiL
          (hiL.2.2.1.2.2.2.2.symm ▸ hitem) hhidx fun hK vsK mK hiK => hJn (hK, vsK) mK hiK)

private theorem wu_entry_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {blk_lit cnt : BitVec 32} {h : FullHdr} {R_hdr : Mem 64 → Prop} {m : Mem 64}
    {K : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 →
      Expr Val Cont [.bool]}
    (hm : (Eq (h.At hp) ⋆ R_hdr) m) (hZero : Q (true, ()) m) (hFull : Q (false, ()) m)
    (hGo : h.extend_len.toNat < h.extend_cap.toNat → ∀ hidx : BitVec 32,
      hidx.toNat = bveHeapIdx h →
      wp Γ Q X (K h.scratch_buf h.arena h.flags h.values h.cur_vars hidx (blk_lit >>> 1#32)) m) :
    wp Γ Q X (wuEntryExpr hp blk_lit cnt K) m := by
  dsimp only [wuEntryExpr, wuLd64]
  refine wu_jnz_eq rfl rfl (fun _ => head_wp_ret rfl hZero) fun _ =>
    wu_ld_hdr (by decide) h.slice_extend_len hm <|
    wu_ld_hdr (by decide) h.slice_extend_cap hm <|
    wu_jnz_uge rfl rfl (fun _ => head_wp_ret rfl hFull) fun hel_lt =>
    wu_ld5_hdr hm <|
    wp_join_state1 (t := i32) (fun x : BitVec 32 => x)
      (fun hidx mJ => hidx.toNat = bveHeapIdx h ∧ mJ = m)
      (fun _ hidx mJ ⟨hhidx, hmeq⟩ => by
        subst mJ; rw [Blocks.get_here]
        exact head_wp_lshr_imm (c := 1) rfl (by decide) (hGo hel_lt hidx hhidx))
      fun _ hJh => wu_ld_hdr (by decide) h.slice_scratch_cap hm <|
        wu_jnz_uge (va := h.scratch_cap) (vb := 16384#64) rfl rfl
          (fun hge => head_wp_jump rfl rfl <| hJh 4133#32 m
            ⟨by change 16384 ≤ h.scratch_cap.toNat at hge
                unfold bveHeapIdx; rw [ite_eq_left hge]; rfl, rfl⟩)
          (fun hlt => head_wp_jump rfl rfl <| hJh 1059#32 m
            ⟨by change h.scratch_cap.toNat < 16384 at hlt
                unfold bveHeapIdx; rw [ite_eq_right (Nat.not_le.mpr hlt)]; rfl, rfl⟩)

/-! ## 6. Main Framed & Canonical WP Proofs -/

private theorem wu_framed_core {Γ : Env} {F : ElimExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {blk_lit off cnt : BitVec 32} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hF : ElimFrameOk F)
    (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hb : BveWeakenBounds h) (hlens : ArrLensOk h bveWeakenUnitArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hsrch : Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hblk : blk_lit.toNat < 2 * h.cur_vars.toNat)
    (hcap_bd : off.toNat + cnt.toNat ≤ h.scratch_cap.toNat)
    (hdisj : off.toNat + cnt.toNat ≤ bveHeapIdx h)
    (hhi : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hit : ∀ k < cnt.toNat,
      BveWeakItemOk h.cur_vars.toNat h.arena_len.toNat vs.arena
        (vs.scratch_buf[off.toNat + k]?.getD 0#32))
    (hm : (Eq (h.At hp) ⋆ ArrSet h bveWeakenUnitArrs vs ⋆ F hp h ⋆ R) m)
    (hQ : WuQPost F F_cur hp h vs R Q) :
    Func.wp Γ kissat_bve_weaken_unit_body (hp, blk_lit, off, cnt, ()) m Q X := by
  have hm0 : WuMem hp h h vs F R m := (wu_mem_iff rfl).mp hm
  have hnoop : ∀ ok, Q (ok, ()) m := fun ok =>
    hQ ok h vs m (BveWeakenFrame.refl hb.extend_len_le) hlens rfl rfl rfl
      ⟨rfl, fun _ _ _ => rfl⟩ hhi ha hsrch hnd hw rfl hm
  let K : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 →
      Expr Val Cont [.bool] :=
    fun scr ar fl vals cv hidx bv => wuLoopExpr hp blk_lit off cnt scr ar fl vals cv hidx bv
  exact wu_func_wp (e := wuEntryExpr hp blk_lit cnt K) rfl <|
    wu_entry_wp (K := K) hm0 (hnoop true) (hnoop false) fun hel_lt hidx hhidx =>
      wu_loop_wp hb hF hDb hDec hPush hel_lt hblk hcap_bd hdisj hit
        (hlens .scratch_buf (by decide)) hhidx
        ⟨⟨BveWeakenFrame.refl hb.extend_len_le, rfl, hlens⟩,
         ⟨rfl, rfl, rfl, ⟨rfl, fun _ _ _ => rfl⟩, hhi⟩, ⟨ha, hsrch, hnd, hw, rfl⟩, hm0⟩ hQ

/-- Canonical FrameCalc WP soundness proof for `kissat_bve_weaken_unit`. -/
public theorem kissat_bve_weaken_unit_wp (Γ : Env)
    (hDb : Γ.Has "kissat_delete_binary" deleteBinarySpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) :
    ∀ a m Q X, bveWeakenUnitSpec a m Q X →
      Func.wp Γ kissat_bve_weaken_unit_body a m Q X := by
  rintro ⟨hp, blk_lit, off, cnt, ⟨⟩⟩ m Q X ⟨h, F_cur, vs, R, hsp⟩
  exact wu_framed_core (F := elimEmpFrame) elimEmpFrame_ok hDb
    (decClauseCountSpecWith_emp_of_spec hDec) (elimHeapPushSpecWith_emp_of_spec hPush)
    hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1
    hsp.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2.2.2.1
    (wu_emp_frame.symm ▸ hsp.2.2.2.2.2.2.2.2.2.2.2.1)
    fun ok h' vs' m' hfr hl' hva hqs hsc hscr hhi' ha' hsrch' hnd' hw' hrefs hm' =>
      hsp.2.2.2.2.2.2.2.2.2.2.2.2 ok h' vs' m' hfr hl' hva hqs hsc hscr hhi' ha' hsrch' hnd' hw'
        hrefs (wu_emp_frame ▸ hm')

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
