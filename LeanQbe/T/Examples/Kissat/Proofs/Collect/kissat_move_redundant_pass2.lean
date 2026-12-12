/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_pass2
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_move_redundant_pass2`
(`Proofs.Collect.kissat_move_redundant_pass2`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

private def Pass2HdrFrame (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ R

private def Pass2CopyFrame (h : FullHdr) (hp : BitVec 64) (rsnsL : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.reason rsnsL ⋆ Pass2HdrFrame h hp R

private theorem pass2_box_hdr {h : FullHdr} {hp bufPtr : BitVec 64}
    {arL rsnsL buf : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena arL ⋆
      array (t := i32) h.reason rsnsL ⋆ array (t := i32) bufPtr buf ⋆ R) m) :
    (array (t := i32) h.arena arL ⋆ array (t := i32) h.reason rsnsL ⋆
      array (t := i32) bufPtr buf ⋆ Pass2HdrFrame h hp R) m := by
  unfold Pass2HdrFrame; framecalc using hm

private theorem pass2_unbox_hdr {h : FullHdr} {hp bufPtr : BitVec 64}
    {arL rsnsL buf : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.arena arL ⋆ array (t := i32) h.reason rsnsL ⋆
      array (t := i32) bufPtr buf ⋆ Pass2HdrFrame h hp R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena arL ⋆
      array (t := i32) h.reason rsnsL ⋆ array (t := i32) bufPtr buf ⋆ R) m := by
  unfold Pass2HdrFrame at hm; framecalc using hm

private theorem pass2_box_copy {h : FullHdr} {hp bufPtr : BitVec 64}
    {arL rsnsL buf : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.arena arL ⋆ array (t := i32) h.reason rsnsL ⋆
      array (t := i32) bufPtr buf ⋆ Pass2HdrFrame h hp R) m) :
    (array (t := i32) h.arena arL ⋆ array (t := i32) bufPtr buf ⋆
      Pass2CopyFrame h hp rsnsL R) m := by
  unfold Pass2CopyFrame; framecalc using hm

private theorem pass2_unbox_copy {h : FullHdr} {hp bufPtr : BitVec 64}
    {arK rsnsL buf : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.arena arK ⋆ array (t := i32) bufPtr buf ⋆
      Pass2CopyFrame h hp rsnsL R) m) :
    (array (t := i32) h.arena arK ⋆ array (t := i32) h.reason rsnsL ⋆
      array (t := i32) bufPtr buf ⋆ Pass2HdrFrame h hp R) m := by
  unfold Pass2CopyFrame at hm; framecalc using hm

private c0_subexpr_slice! pass2CopyLoopSlice from kissat_move_redundant_pass2_body at
  [to_group, body 0, to_jnz, jnzT, to_group]
  cut [K at [body 0, to_jnz, jnzF]]

private theorem pass2_ofNat64 {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem pass2_m4_ofNat {n : Nat} (h : n < 2 ^ 29) :
    (BitVec.ofNat 64 n * 4#64).toNat / 4 = n := by
  have hn : (BitVec.ofNat 64 n).toNat = n := pass2_ofNat64 (Nat.lt_trans h (by decide))
  rw [bv64_mul4_div4 (by
    rw [hn]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)), hn]

private theorem pass2_add_ofNat {a b : Nat} :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add (n := 64) a b).symm

private theorem pass2_add_m4 {a b : Nat} (h : a + b < 2 ^ 29) :
    ((BitVec.ofNat 64 a + BitVec.ofNat 64 b) * 4#64).toNat / 4 = a + b := by
  rw [pass2_add_ofNat, pass2_m4_ofNat h]

private theorem pass2_bv_add_ofNat {x : BitVec 64} {b : Nat} (h : x.toNat + b < 2 ^ 29) :
    x + BitVec.ofNat 64 b = BitVec.ofNat 64 (x.toNat + b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : (BitVec.ofNat 64 b).toNat = b :=
    pass2_ofNat64 (Nat.lt_of_le_of_lt (Nat.le_add_left b x.toNat) (Nat.lt_trans h (by decide)))
  rw [bv64_add_toNat (by rw [hb]; exact Nat.lt_trans h (by decide)), hb,
    pass2_ofNat64 (Nat.lt_trans h (by decide))]

private theorem pass2_step_lemma {h : FullHdr} {arIn buf rsnsIn arL rsnsL rsns' arC :
    List (BitVec 32)} {mid rlen dst rpos : Nat} {hdr sz : BitVec 32}
    (hmv_buf : MoveRangeChain buf 0 rlen rlen)
    (hrc : RefInChain buf 0 rlen rpos)
    (hhdr : buf[rpos]? = some hdr)
    (hsz : buf[rpos + 2]? = some sz)
    (hrpos_clen : rpos + (3 + sz.toNat) ≤ rlen)
    (hmid_rlen : mid + rlen = dst)
    (hpre : ∀ i < mid, arL[i]? = arIn[i]?)
    (hmv : MoveRangeChain arL mid (mid + rpos) rpos)
    (hblk : ∀ r, RefInChain arL mid (mid + rpos) r →
      let sz0 := (arL[r + 2]?.getD 0#32).toNat
      (arL[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧ arL[r + 1]? = some 2#32 ∧
      ∃ rp, RefInChain buf 0 rlen rp ∧ r = mid + rp ∧
        arL[r]? = some (buf[rp]?.getD 0#32 &&& ~~~0x00200000#32) ∧
        (buf[rp + 2]?.getD 0#32).toNat = sz0 ∧
        ∀ j < sz0, arL[r + 3 + j]? = buf[rp + 3 + j]?)
    (hrsn : ∀ v < h.cur_vars.toNat,
      ((∀ rp, rp < rpos → RefInChain buf 0 rlen rp →
          (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          buf[rp + 1]?.getD 0#32 ≠ BitVec.ofNat 32 v) →
        rsnsL[v]? = rsnsIn[v]?) ∧
      (∀ rp, rp < rpos → RefInChain buf 0 rlen rp →
        (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
        buf[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v →
        (∀ rp2, rp2 < rpos → RefInChain buf 0 rlen rp2 →
          (buf[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          buf[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp) →
        rsnsL[v]? = some (BitVec.ofNat 32 (mid + rp))))
    (harC_len : arC.length = dst)
    (harC_pre : ∀ i < mid + rpos, arC[i]? = arL[i]?)
    (harC_cp : ∀ j < 3 + sz.toNat, arC[mid + rpos + j]? = buf[rpos + j]?)
    (hcv_rsn : h.cur_vars.toNat ≤ rsnsIn.length)
    (hrsn_bd : rsnsIn.length < 2 * dimacsBound)
    (hrsnsL_len : rsnsL.length = rsnsIn.length)
    (hrsns'_len : rsns'.length = rsnsIn.length)
    (hrsns'_ok :
      ((hdr &&& 0x00200000#32) ≠ 0#32 →
        let v := buf[rpos + 1]?.getD 0#32
        (v.toNat < h.cur_vars.toNat →
          rsns' = rsnsL.set v.toNat (BitVec.ofNat 32 (mid + rpos))) ∧
        (¬ v.toNat < h.cur_vars.toNat → rsns' = rsnsL)) ∧
      ((hdr &&& 0x00200000#32) = 0#32 → rsns' = rsnsL)) :
    let ar' := (arC.set (mid + rpos) (hdr &&& ~~~0x00200000#32)).set (mid + rpos + 1) 2#32
    ar'.length = dst ∧
    (∀ i < mid, ar'[i]? = arIn[i]?) ∧
    MoveRangeChain ar' mid (mid + (rpos + (3 + sz.toNat))) (rpos + (3 + sz.toNat)) ∧
    (∀ r, RefInChain ar' mid (mid + (rpos + (3 + sz.toNat))) r →
      let sz0 := (ar'[r + 2]?.getD 0#32).toNat
      (ar'[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧ ar'[r + 1]? = some 2#32 ∧
      ∃ rp, RefInChain buf 0 rlen rp ∧ r = mid + rp ∧
        ar'[r]? = some (buf[rp]?.getD 0#32 &&& ~~~0x00200000#32) ∧
        (buf[rp + 2]?.getD 0#32).toNat = sz0 ∧
        ∀ j < sz0, ar'[r + 3 + j]? = buf[rp + 3 + j]?) ∧
    (∀ v < h.cur_vars.toNat,
      ((∀ rp, rp < rpos + (3 + sz.toNat) → RefInChain buf 0 rlen rp →
          (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          buf[rp + 1]?.getD 0#32 ≠ BitVec.ofNat 32 v) →
        rsns'[v]? = rsnsIn[v]?) ∧
      (∀ rp, rp < rpos + (3 + sz.toNat) → RefInChain buf 0 rlen rp →
        (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
        buf[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v →
        (∀ rp2, rp2 < rpos + (3 + sz.toNat) → RefInChain buf 0 rlen rp2 →
          (buf[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          buf[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp) →
        rsns'[v]? = some (BitVec.ofNat 32 (mid + rp)))) := by
  intro ar'
  have hinfo := refInChain_of_moveRangeChain hmv_buf hrc
  have hred := moveRangeChain_full_all_red (Nat.sub_zero rlen ▸ hmv_buf) hrc
  have hclean : (hdr &&& 0x00880000#32) = 0#32 := by
    simpa [hhdr, Option.getD_some] using hinfo.2.1
  have hred_hdr : (hdr &&& 0x00400000#32) ≠ 0#32 := by
    simpa [hhdr, Option.getD_some] using hred
  have hsz3 : 3 ≤ sz.toNat := by
    simpa [hsz, Option.getD_some] using hinfo.2.2.1
  have hcl := bv32_clear_0020_props hclean
  have hod0 : mid + rpos < arC.length := by rw [harC_len]; omega
  have hod1 : mid + rpos + 1 < (arC.set (mid + rpos) (hdr &&& ~~~0x00200000#32)).length := by
    simp [harC_len]; omega
  have har'_eq_pre : ∀ i, i < mid + rpos → ar'[i]? = arL[i]? := fun i hi => by
    dsimp only [ar']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact harC_pre i hi
  have har'_0 : ar'[mid + rpos]? = some (hdr &&& ~~~0x00200000#32) := by
    dsimp only [ar']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hod0]
  have har'_1 : ar'[mid + rpos + 1]? = some 2#32 := by
    dsimp only [ar']; rw [List.getElem?_set_self hod1]
  have har'_tail : ∀ j, 2 ≤ j → j < 3 + sz.toNat → ar'[mid + rpos + j]? = buf[rpos + j]? := by
    intro j _ hj2
    dsimp only [ar']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact harC_cp j hj2
  have har'_2 : ar'[mid + rpos + 2]? = some sz := by
    simpa [hsz] using har'_tail 2 (by omega) (by omega)
  have hmv_pre' : MoveRangeChain ar' mid (mid + rpos) rpos :=
    moveRangeChain_congr hmv (fun i _ hi2 => har'_eq_pre i hi2)
  have hmv_step :
      MoveRangeChain ar' mid (mid + (rpos + (3 + sz.toNat))) (rpos + (3 + sz.toNat)) := by
    have hp_eq : mid + rpos + 3 + (ar'[mid + rpos + 2]?.getD 0#32).toNat =
        mid + (rpos + (3 + sz.toNat)) := by
      rw [har'_2, Option.getD_some]; omega
    have hfl' : (ar'[mid + rpos]?.getD 0#32 &&& 0x00880000#32) = 0#32 := by
      rw [har'_0, Option.getD_some]; exact hcl.1
    have hsz' : 3 ≤ (ar'[mid + rpos + 2]?.getD 0#32).toNat := by
      rw [har'_2, Option.getD_some]; exact hsz3
    have hred' : (ar'[mid + rpos]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 := by
      rw [har'_0, Option.getD_some, hcl.2.1]; exact hred_hdr
    have hsn := moveRangeChain_snoc hmv_pre' (by omega) hfl' hsz' hp_eq
    rw [ite_eq_left hred', har'_2, Option.getD_some] at hsn
    simpa [Nat.add_assoc] using hsn
  refine ⟨by simp [ar', harC_len], fun i hi => by rw [har'_eq_pre i (by omega), hpre i hi],
    hmv_step, fun r hr => ?_, fun v hv => ?_⟩
  · rcases refInChain_split hmv_pre' hr with hr_pre | hr_cur
    · have hb := refInChain_bounds hr_pre
      have hfit_old := (refInChain_of_moveRangeChain hmv
        (refInChain_congr hr_pre (fun i _ hi2 => (har'_eq_pre i hi2).symm))).2.2.2
      have hb_old := hblk r (refInChain_congr hr_pre (fun i _ hi2 => (har'_eq_pre i hi2).symm))
      have heq_r : ar'[r]? = arL[r]? := har'_eq_pre r (by omega)
      have heq_r1 : ar'[r + 1]? = arL[r + 1]? := har'_eq_pre (r + 1) (by omega)
      have heq_r2 : ar'[r + 2]? = arL[r + 2]? := har'_eq_pre (r + 2) (by omega)
      dsimp only at hb_old ⊢
      rw [heq_r2]
      refine ⟨by rw [heq_r]; exact hb_old.1, by rw [heq_r1]; exact hb_old.2.1, ?_⟩
      obtain ⟨rp, hrp1, hrp2, hrp3, hrp4, hrp5⟩ := hb_old.2.2
      exact ⟨rp, hrp1, hrp2, by rw [heq_r]; exact hrp3, hrp4, fun j hj => by
        rw [har'_eq_pre (r + 3 + j) (by omega)]; exact hrp5 j hj⟩
    · have hr_eq : r = mid + rpos := by
        refine refInChain_single ?_ hr_cur
        rw [har'_2, Option.getD_some]; omega
      subst r; dsimp only; rw [har'_2, Option.getD_some]
      refine ⟨by rw [har'_0, Option.getD_some]; exact hcl.2.2, har'_1, rpos, hrc, rfl,
        by rw [hhdr, Option.getD_some]; exact har'_0, by rw [hsz, Option.getD_some],
        fun j hj => by
          rw [Nat.add_assoc, har'_tail (3 + j) (by omega) (by omega), ← Nat.add_assoc]⟩
  · have hr_prev := hrsn v hv
    have hrp_split : ∀ rp, rp < rpos + (3 + sz.toNat) → RefInChain buf 0 rlen rp →
        rp < rpos ∨ rp = rpos := fun rp hlt hrc_rp => by
      by_cases hlt' : rp < rpos
      · exact Or.inl hlt'
      · have hge : rpos ≤ rp := Nat.le_of_not_lt hlt'
        rcases Nat.eq_or_lt_of_le hge with rfl | hgt
        · exact Or.inr rfl
        · have hdj := refInChain_disjoint hrc hrc_rp hgt
          rw [hsz, Option.getD_some] at hdj; omega
    have hv_mod : (BitVec.ofNat 32 v).toNat = v := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold dimacsBound at hrsn_bd; omega)]
    constructor
    · intro hno
      by_cases hfl : (hdr &&& 0x00200000#32) = 0#32
      · rw [hrsns'_ok.2 hfl]
        exact hr_prev.1 fun rp hrp hrc_rp => hno rp (by omega) hrc_rp
      · have hne_rpos : buf[rpos + 1]?.getD 0#32 ≠ BitVec.ofNat 32 v :=
          hno rpos (by omega) hrc (by rw [hhdr, Option.getD_some]; exact hfl)
        rcases hrsns'_ok.1 hfl with ⟨hset, hnoop⟩
        by_cases hvc : (buf[rpos + 1]?.getD 0#32).toNat < h.cur_vars.toNat
        · rw [hset hvc]
          have hne_idx : (buf[rpos + 1]?.getD 0#32).toNat ≠ v := fun heq =>
            hne_rpos (BitVec.eq_of_toNat_eq (by rw [heq, hv_mod]))
          rw [List.getElem?_set_ne hne_idx]
          exact hr_prev.1 fun rp hrp hrc_rp => hno rp (by omega) hrc_rp
        · rw [hnoop hvc]
          exact hr_prev.1 fun rp hrp hrc_rp => hno rp (by omega) hrc_rp
    · intro rp hrp hrc_rp hfl_rp hv_rp huniq
      rcases hrp_split rp hrp hrc_rp with hrp_lt | rfl
      · have hprev_val : rsnsL[v]? = some (BitVec.ofNat 32 (mid + rp)) :=
          hr_prev.2 rp hrp_lt hrc_rp hfl_rp hv_rp (fun rp2 hrp2 => huniq rp2 (by omega))
        by_cases hfl : (hdr &&& 0x00200000#32) = 0#32
        · rw [hrsns'_ok.2 hfl]; exact hprev_val
        · rcases hrsns'_ok.1 hfl with ⟨hset, hnoop⟩
          by_cases hvc : (buf[rpos + 1]?.getD 0#32).toNat < h.cur_vars.toNat
          · rw [hset hvc]
            have hne_idx : (buf[rpos + 1]?.getD 0#32).toNat ≠ v := fun heq => by
              have hveq : buf[rpos + 1]?.getD 0#32 = BitVec.ofNat 32 v :=
                BitVec.eq_of_toNat_eq (by rw [heq, hv_mod])
              have hr_eq := huniq rpos (by omega) hrc
                (by rw [hhdr, Option.getD_some]; exact hfl) hveq
              omega
            rw [List.getElem?_set_ne hne_idx]; exact hprev_val
          · rw [hnoop hvc]; exact hprev_val
      · have hfl : (hdr &&& 0x00200000#32) ≠ 0#32 := by
          simpa [hhdr, Option.getD_some] using hfl_rp
        have hv_nat : (buf[rp + 1]?.getD 0#32).toNat = v := by rw [hv_rp, hv_mod]
        have hvc : (buf[rp + 1]?.getD 0#32).toNat < h.cur_vars.toNat := by omega
        rw [(hrsns'_ok.1 hfl).1 hvc, hv_nat,
          List.getElem?_set_self (by omega : v < rsnsL.length)]

private def pass2Inv (h : FullHdr) (arIn buf rsnsIn : List (BitVec 32))
    (hp bufPtr : BitVec 64) (mid rlen dst : Nat) (R : Mem 64 → Prop)
    (rpos : Nat) (mL : Mem 64) : Prop :=
  ∃ arL rsnsL : List (BitVec 32),
    rpos ≤ rlen ∧ arL.length = dst ∧ rsnsL.length = rsnsIn.length ∧
    (rpos = rlen ∨ RefInChain buf 0 rlen rpos) ∧
    (∀ i < mid, arL[i]? = arIn[i]?) ∧
    MoveRangeChain arL mid (mid + rpos) rpos ∧
    (∀ r, RefInChain arL mid (mid + rpos) r →
      let sz0 := (arL[r + 2]?.getD 0#32).toNat
      (arL[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧ arL[r + 1]? = some 2#32 ∧
      ∃ rp, RefInChain buf 0 rlen rp ∧ r = mid + rp ∧
        arL[r]? = some (buf[rp]?.getD 0#32 &&& ~~~0x00200000#32) ∧
        (buf[rp + 2]?.getD 0#32).toNat = sz0 ∧
        ∀ j < sz0, arL[r + 3 + j]? = buf[rp + 3 + j]?) ∧
    (∀ v < h.cur_vars.toNat,
      ((∀ rp, rp < rpos → RefInChain buf 0 rlen rp →
          (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          buf[rp + 1]?.getD 0#32 ≠ BitVec.ofNat 32 v) →
        rsnsL[v]? = rsnsIn[v]?) ∧
      (∀ rp, rp < rpos → RefInChain buf 0 rlen rp →
        (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
        buf[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v →
        (∀ rp2, rp2 < rpos → RefInChain buf 0 rlen rp2 →
          (buf[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          buf[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp) →
        rsnsL[v]? = some (BitVec.ofNat 32 (mid + rp)))) ∧
    (array (t := i32) h.arena arL ⋆ array (t := i32) h.reason rsnsL ⋆
      array (t := i32) bufPtr buf ⋆ Pass2HdrFrame h hp R) mL

private theorem pass2_exit_post {h : FullHdr} {arIn buf rsnsIn arL rsnsL : List (BitVec 32)}
    {mid rlen dst : Nat} (hmid : mid + rlen = dst)
    (harL_len : arL.length = dst) (hrsnsL_len : rsnsL.length = rsnsIn.length)
    (hpre : ∀ i < mid, arL[i]? = arIn[i]?)
    (hmv_buf : MoveRangeChain buf 0 rlen rlen)
    (hmv : MoveRangeChain arL mid (mid + rlen) rlen)
    (hblk : ∀ r, RefInChain arL mid (mid + rlen) r →
      let sz0 := (arL[r + 2]?.getD 0#32).toNat
      (arL[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧ arL[r + 1]? = some 2#32 ∧
      ∃ rp, RefInChain buf 0 rlen rp ∧ r = mid + rp ∧
        arL[r]? = some (buf[rp]?.getD 0#32 &&& ~~~0x00200000#32) ∧
        (buf[rp + 2]?.getD 0#32).toNat = sz0 ∧
        ∀ j < sz0, arL[r + 3 + j]? = buf[rp + 3 + j]?)
    (hrsn : ∀ v < h.cur_vars.toNat,
      ((∀ rp, rp < rlen → RefInChain buf 0 rlen rp →
          (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          buf[rp + 1]?.getD 0#32 ≠ BitVec.ofNat 32 v) →
        rsnsL[v]? = rsnsIn[v]?) ∧
      (∀ rp, rp < rlen → RefInChain buf 0 rlen rp →
        (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
        buf[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v →
        (∀ rp2, rp2 < rlen → RefInChain buf 0 rlen rp2 →
          (buf[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          buf[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp) →
        rsnsL[v]? = some (BitVec.ofNat 32 (mid + rp)))) :
    MovePass2Post h arIn buf rsnsIn arL rsnsL mid rlen dst := by
  refine ⟨harL_len, hrsnsL_len, hpre, by rwa [hmid] at hmv, by rwa [hmid] at hblk, ?_⟩
  intro v hv
  obtain ⟨h1, h2⟩ := hrsn v hv
  refine ⟨fun hno => h1 fun rp _ hrc => hno rp hrc, fun rp hrc hfl hv_eq huniq =>
    h2 rp (refInChain_of_moveRangeChain hmv_buf hrc).1 hrc hfl hv_eq
      fun rp2 _ hrc2 => huniq rp2 hrc2⟩

private theorem pass2_hcl_next {h : FullHdr}
    {arIn buf rsnsIn arL rsnsL arK ar' rsns' : List (BitVec 32)}
    {hp bufPtr : BitVec 64} {mid rlen dst rpos : Nat} {hdr sz : BitVec 32} {R : Mem 64 → Prop}
    {m' : Mem 64}
    (hmid_rlen : mid + rlen = dst) (hcv_rsn : h.cur_vars.toNat ≤ rsnsIn.length)
    (hrsn_bd : rsnsIn.length < 2 * dimacsBound)
    (hmv_buf : MoveRangeChain buf 0 rlen rlen) (hrc : RefInChain buf 0 rlen rpos)
    (hhdr : buf[rpos]? = some hdr) (hsz : buf[rpos + 2]? = some sz)
    (hrpos_clen : rpos + (3 + sz.toNat) ≤ rlen)
    (hnext_chain : rpos + (3 + sz.toNat) = rlen ∨ RefInChain buf 0 rlen (rpos + (3 + sz.toNat)))
    (hpre_ar : ∀ i < mid, arL[i]? = arIn[i]?)
    (hmvL : MoveRangeChain arL mid (mid + rpos) rpos)
    (hblkL : ∀ r, RefInChain arL mid (mid + rpos) r →
      let sz0 := (arL[r + 2]?.getD 0#32).toNat
      (arL[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧ arL[r + 1]? = some 2#32 ∧
      ∃ rp, RefInChain buf 0 rlen rp ∧ r = mid + rp ∧
        arL[r]? = some (buf[rp]?.getD 0#32 &&& ~~~0x00200000#32) ∧
        (buf[rp + 2]?.getD 0#32).toNat = sz0 ∧
        ∀ j < sz0, arL[r + 3 + j]? = buf[rp + 3 + j]?)
    (hrsnL : ∀ v < h.cur_vars.toNat,
      ((∀ rp, rp < rpos → RefInChain buf 0 rlen rp →
          (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          buf[rp + 1]?.getD 0#32 ≠ BitVec.ofNat 32 v) →
        rsnsL[v]? = rsnsIn[v]?) ∧
      (∀ rp, rp < rpos → RefInChain buf 0 rlen rp →
        (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
        buf[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v →
        (∀ rp2, rp2 < rpos → RefInChain buf 0 rlen rp2 →
          (buf[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          buf[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp) →
        rsnsL[v]? = some (BitVec.ofNat 32 (mid + rp))))
    (harK_len : arK.length = dst)
    (hK_pre : ∀ i < mid + rpos, arK[i]? = arL[i]?)
    (hK_cp : ∀ j < 3 + sz.toNat, arK[mid + rpos + j]? = buf[rpos + j]?)
    (hrsnsL_len : rsnsL.length = rsnsIn.length)
    (har' : ar' = (arK.set (mid + rpos) (hdr &&& ~~~0x00200000#32)).set (mid + rpos + 1) 2#32)
    (hrsns'_len : rsns'.length = rsnsIn.length)
    (hrsns'_ok :
      ((hdr &&& 0x00200000#32) ≠ 0#32 →
        let v := buf[rpos + 1]?.getD 0#32
        (v.toNat < h.cur_vars.toNat → rsns' = rsnsL.set v.toNat (BitVec.ofNat 32 (mid + rpos))) ∧
        (¬ v.toNat < h.cur_vars.toNat → rsns' = rsnsL)) ∧
      ((hdr &&& 0x00200000#32) = 0#32 → rsns' = rsnsL))
    (hm' : (array (t := i32) h.arena ar' ⋆ array (t := i32) h.reason rsns' ⋆
      array (t := i32) bufPtr buf ⋆ Pass2HdrFrame h hp R) m') :
    pass2Inv h arIn buf rsnsIn hp bufPtr mid rlen dst R (rpos + (3 + sz.toNat)) m' := by
  have hstp := pass2_step_lemma hmv_buf hrc hhdr hsz hrpos_clen hmid_rlen hpre_ar hmvL hblkL
    hrsnL harK_len hK_pre hK_cp hcv_rsn hrsn_bd hrsnsL_len hrsns'_len hrsns'_ok
  refine ⟨ar', rsns', hrpos_clen, ?_, hrsns'_len, hnext_chain, ?_, ?_, ?_, ?_, hm'⟩
  · rw [har']; exact hstp.1
  · rw [har']; exact hstp.2.1
  · rw [har']; exact hstp.2.2.1
  · rw [har']; exact hstp.2.2.2.1
  · exact hstp.2.2.2.2

private theorem mk_buf1_lt {buf : List (BitVec 32)} {cv rpos idx : Nat} {hlt : idx < buf.length}
    (h1 : (buf[idx]'hlt).toNat % 2 ^ 64 < cv) (hidx : idx = rpos + 1) :
    (buf[rpos + 1]?.getD 0#32).toNat < cv := by
  have hislt := (buf[idx]'hlt).isLt
  subst hidx
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  rwa [Nat.mod_eq_of_lt (Nat.lt_trans hislt (by decide))] at h1

private theorem mk_buf1_nlt {buf : List (BitVec 32)} {cv rpos idx : Nat} {hlt : idx < buf.length}
    (h1 : ¬ ((buf[idx]'hlt).toNat % 2 ^ 64 < cv)) (hidx : idx = rpos + 1) :
    ¬ ((buf[rpos + 1]?.getD 0#32).toNat < cv) := by
  have hislt := (buf[idx]'hlt).isLt
  subst hidx
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  rwa [Nat.mod_eq_of_lt (Nat.lt_trans hislt (by decide))] at h1

private theorem pass2_copy_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {ar_ptr bufPtr : BitVec 64} {rpos od dst : Nat} {clen_bv od_bv : BitVec 64}
    {sz : BitVec 32} {arL buf : List (BitVec 32)} {R_c : Mem 64 → Prop} {mL : Mem 64}
    {K : Expr Val Cont []}
    (harL_len : arL.length = dst) (hdst_lt29 : dst < 2 ^ 29)
    (hod_fit : od + (3 + sz.toNat) ≤ dst)
    (hbuf_fit : rpos + (3 + sz.toNat) ≤ buf.length) (hbuf_lt29 : buf.length < 2 ^ 29)
    (hclen_eq : clen_bv = BitVec.ofNat 64 (3 + sz.toNat))
    (hod_eq : od_bv = BitVec.ofNat 64 od)
    (hmC : (array (t := i32) ar_ptr arL ⋆ array (t := i32) bufPtr buf ⋆ R_c) mL)
    (hK : ∀ (arK : List (BitVec 32)) (mK : Mem 64),
      arK.length = dst →
      (∀ i < od, arK[i]? = arL[i]?) →
      (∀ j < 3 + sz.toNat, arK[od + j]? = buf[rpos + j]?) →
      (array (t := i32) ar_ptr arK ⋆ array (t := i32) bufPtr buf ⋆ R_c) mK →
      wp Γ Q X K mK) :
    wp Γ Q X (pass2CopyLoopSlice bufPtr ar_ptr (BitVec.ofNat 64 rpos) clen_bv od_bv K) mL := by
  subst hclen_eq hod_eq
  let CopyInv : Nat → Mem 64 → Prop := fun k mK =>
    ∃ arK : List (BitVec 32),
      k ≤ 3 + sz.toNat ∧ arK.length = dst ∧
      (∀ i < od, arK[i]? = arL[i]?) ∧
      (∀ j < k, arK[od + j]? = buf[rpos + j]?) ∧
      (array (t := i32) ar_ptr arK ⋆ array (t := i32) bufPtr buf ⋆ R_c) mK
  refine wp_while_state1 (fun k => BitVec.ofNat 64 k)
    (fun k => (3 + sz.toNat) - k) CopyInv ?_ ?_
  · intro Jc hJc
    exact hJc 0 mL ⟨arL, Nat.zero_le _, harL_len, fun _ _ => rfl,
      fun _ hj => absurd hj (Nat.not_lt_zero _), hmC⟩
  · intro Jc k mK ⟨arK, hk_le, harK_len, hK_pre, hK_cp, hmK⟩ ihC
    rw [Blocks.get_here]; dsimp only
    have hk64 : (BitVec.ofNat 64 k).toNat = k := pass2_ofNat64 (by pruned_omega)
    have hcl64 : (BitVec.ofNat 64 (3 + sz.toNat)).toNat = 3 + sz.toNat :=
      pass2_ofNat64 (by pruned_omega)
    sym =>
      fsteps_nogrp
      · ftactic => bv_arith
      · ftactic =>
          have hk_lt : k < 3 + sz.toNat := by bv_arith
          have hbuf_idx : rpos + k < buf.length := by pruned_omega
          have har_idx : od + k < arK.length := by pruned_omega
          let arK' := arK.set (od + k) (buf[rpos + k]'hbuf_idx)
          have hinc : (BitVec.ofNat 64 k).toNat + (1 : BitVec 64).toNat = k + 1 := by
            rw [hk64]; rfl
          rw [hinc]
          refine ⟨arK', by pruned_omega, by simp [arK', harK_len], ?_, ?_, ?_⟩
          · intro i hi; dsimp only [arK']
            rw [List.getElem?_set_ne (by pruned_omega)]; exact hK_pre i hi
          · intro j hj; dsimp only [arK']
            by_cases hjk : j = k
            · subst hjk
              rw [List.getElem?_set_self har_idx, List.getElem?_eq_getElem hbuf_idx]
            · rw [List.getElem?_set_ne (by pruned_omega)]; exact hK_cp j (by pruned_omega)
          · have h1 := pass2_add_m4 (a := od) (b := k) (by pruned_omega)
            have h2 := pass2_add_m4 (a := rpos) (b := k) (by pruned_omega)
            have hset_eq : arK.set (((BitVec.ofNat 64 od + BitVec.ofNat 64 k) * 4#64).toNat / 4)
                (buf[((BitVec.ofNat 64 rpos + BitVec.ofNat 64 k) * 4#64).toNat / 4]'(by
                  rw [h2]; exact hbuf_idx)) = arK' := by
              dsimp only [arK']; congr 1; congr 1
            rw [← hset_eq]; framecalc
      · ftactic =>
          have hk_ge : 3 + sz.toNat ≤ k := by bv_arith
          have hk_eq : k = 3 + sz.toNat := by pruned_omega
          subst hk_eq
          exact hK arK mK harK_len hK_pre hK_cp hmK

public theorem kissat_move_redundant_pass2_wp (Γ : Env) :
    ∀ xs m Q X, movePass2Spec xs m Q X →
      Func.wp Γ kissat_move_redundant_pass2_body xs m Q X := by
  rintro ⟨hp, mid, rlen, dst, bufPtr, ⟨⟩⟩ m Q X ⟨h, arIn, buf, rsnsIn, R, hpre, hm, hQ⟩
  obtain ⟨hmid_rlen, hdst_bd, har_len, hr_buf, hbuf_bd, hcv_rsn, hrsn_bd, hmv_buf⟩ := hpre
  have hm_bd : mid.toNat < 2 ^ 29 := by unfold dimacsBound at hdst_bd; omega
  have hr_bd : rlen.toNat < 2 ^ 29 := by unfold dimacsBound at hdst_bd; omega
  have hdst_lt29 : dst.toNat < 2 ^ 29 := by unfold dimacsBound at hdst_bd; omega
  have hbuf_lt29 : buf.length < 2 ^ 29 := by unfold dimacsBound at hbuf_bd; omega
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (fun rpos => BitVec.ofNat 64 rpos)
        (fun rpos => rlen.toNat - rpos)
        (pass2Inv h arIn buf rsnsIn hp bufPtr mid.toNat rlen.toNat dst.toNat R) ?_ ?_
      · intro J hJ
        refine hJ 0 m ⟨arIn, rsnsIn, Nat.zero_le _, har_len, rfl, ?_, fun _ _ => rfl, .empty,
          fun r hr => absurd (refInChain_bounds hr) (by omega), fun v _ => ⟨fun _ => rfl,
          fun _ hrp => absurd hrp (Nat.not_lt_zero _)⟩, pass2_box_hdr hm⟩
        by_cases hr0 : 0 = rlen.toNat
        · exact Or.inl hr0
        · exact Or.inr (moveRangeChain_head_of_lt hmv_buf (by omega))
      · intro J rpos mL ⟨arL, rsnsL, hrpos_le, harL_len, hrsnsL_len, hr_chain, hpre_ar,
            hmvL, hblkL, hrsnL, hmL⟩ ih
        dsimp only
        have hrp64 : (BitVec.ofNat 64 rpos).toNat = rpos := pass2_ofNat64 (by pruned_omega)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hrpos_lt : rpos < rlen.toNat := by bv_arith
              have hrc : RefInChain buf 0 rlen.toNat rpos := by
                rcases hr_chain with rfl | hrc
                · exact absurd hrpos_lt (Nat.lt_irrefl _)
                · exact hrc
              have hinfo := refInChain_of_moveRangeChain hmv_buf hrc
              have hrpos_2_lt : rpos + 2 < buf.length := by pruned_omega
              have hrpos_lt_buf : rpos < buf.length := by pruned_omega
              let hdr := buf[rpos]
              let sz := buf[rpos + 2]
              have hhdr : buf[rpos]? = some hdr := List.getElem?_eq_getElem hrpos_lt_buf
              have hsz : buf[rpos + 2]? = some sz := List.getElem?_eq_getElem hrpos_2_lt
              have hrpos_clen : rpos + (3 + sz.toNat) ≤ rlen.toNat := by
                have hfit := hinfo.2.2.2; rw [hsz, Option.getD_some] at hfit; pruned_omega
              have hnext_chain : rpos + (3 + sz.toNat) = rlen.toNat ∨
                  RefInChain buf 0 rlen.toNat (rpos + (3 + sz.toNat)) := by
                by_cases heq : rpos + (3 + sz.toNat) = rlen.toNat
                · exact Or.inl heq
                · exact Or.inr (by
                    have := refInChain_next_of_range hmv_buf hrc (by
                      rw [hsz, Option.getD_some]; pruned_omega)
                    simpa [hsz, Option.getD_some, Nat.add_assoc] using this)
              let od := mid.toNat + rpos
              have hod_64 : mid + BitVec.ofNat 64 rpos = BitVec.ofNat 64 od :=
                pass2_bv_add_ofNat (by pruned_omega)
              have hcl_sz : (3#64 + BitVec.setWidth 64 sz).toNat = 3 + sz.toNat :=
                bv64_add3_zext_toNat sz
              have hclen_64 : 3#64 + BitVec.setWidth 64 sz = BitVec.ofNat 64 (3 + sz.toNat) := by
                apply BitVec.eq_of_toNat_eq
                rw [hcl_sz, pass2_ofNat64 (by have := sz.isLt; pruned_omega)]
              have hrp2_m4 := pass2_add_m4 (a := rpos) (b := 2) (by pruned_omega)
              have hrp0_m4 := pass2_m4_ofNat (n := rpos) (by pruned_omega)
              have hb2 : buf[((BitVec.ofNat 64 rpos + 2#64) * 4#64).toNat / 4]'(by
                  rw [hrp2_m4]; exact hrpos_2_lt) = sz := by
                dsimp only [sz]; congr 1
              have hb0 : buf[(BitVec.ofNat 64 rpos * 4#64).toNat / 4]'(by
                  rw [hrp0_m4]; exact hrpos_lt_buf) = hdr := by
                dsimp only [hdr]; congr 1
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [hb2, hb0]
                  fsplit_wp (pass2_copy_loop_wp harL_len hdst_lt29 (by pruned_omega)
                    (by pruned_omega) hbuf_lt29 hclen_64 hod_64 (pass2_box_copy hmL))
                  intro arK mK harK_len hK_pre hK_cp hmK
                  have hmK_u := pass2_unbox_copy hmK; clear hmK
                  have hid_next : (BitVec.ofNat 64 rpos).toNat +
                      (3 + BitVec.setWidth 64 sz).toNat = rpos + (3 + sz.toNat) := by
                    rw [hrp64, show (3 : BitVec 64) = 3#64 from rfl, hcl_sz]
                  have hod0_m4 : ((mid + BitVec.ofNat 64 rpos) * 4#64).toNat / 4 =
                      mid.toNat + rpos := by
                    rw [hod_64]; exact pass2_m4_ofNat (by pruned_omega)
                  have hod1_m4 : ((mid + BitVec.ofNat 64 rpos + 1#64) * 4#64).toNat / 4 =
                      mid.toNat + rpos + 1 := by
                    rw [hod_64]; exact pass2_add_m4 (a := od) (b := 1) (by pruned_omega)
                  have har'_eq :
                      (arK.set (((mid + BitVec.ofNat 64 rpos) * 4#64).toNat / 4)
                        (hdr &&& ~~~2097152#32)).set
                        (((mid + BitVec.ofNat 64 rpos + 1#64) * 4#64).toNat / 4) 2#32 =
                      (arK.set (mid.toNat + rpos) (hdr &&& ~~~0x00200000#32)).set
                        (mid.toNat + rpos + 1) 2#32 := by
                    rw [hod0_m4, hod1_m4]
                  have hrpos1_lt : rpos + 1 < buf.length := by pruned_omega
                  have hrp1_m4 := pass2_add_m4 (a := rpos) (b := 1) (by pruned_omega)
                  have hrs'_eq :
                      rsnsL.set (buf[((BitVec.ofNat 64 rpos + 1#64) * 4#64).toNat / 4]'(by
                          rw [hrp1_m4]; exact hrpos1_lt)).toNat
                        (BitVec.setWidth 32 (mid + BitVec.ofNat 64 rpos)) =
                      rsnsL.set (buf[rpos + 1]?.getD 0#32).toNat
                        (BitVec.ofNat 32 (mid.toNat + rpos)) := by
                    rw [List.getElem?_eq_getElem hrpos1_lt, Option.getD_some]
                    congr 1
                    · congr 2
                    · rw [hod_64]; apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_setWidth, pass2_ofNat64 (by pruned_omega),
                        BitVec.toNat_ofNat]
                  have hrp1_mod : (rpos + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = rpos + 1 := by
                    pruned_omega
                  sym =>
                    fsteps
                    · ftactic => rw [hid_next]; pruned_omega
                    · ftactic =>
                        rw [hid_next]
                        have hvc : (buf[rpos + 1]?.getD 0#32).toNat < h.cur_vars.toNat :=
                          mk_buf1_lt (by assumption) hrp1_mod
                        have hfl : (hdr &&& 0x00200000#32) ≠ 0#32 := by assumption
                        refine pass2_hcl_next (hp := hp) (bufPtr := bufPtr) hmid_rlen
                          hcv_rsn hrsn_bd hmv_buf hrc hhdr hsz hrpos_clen hnext_chain
                          hpre_ar hmvL hblkL hrsnL harK_len hK_pre hK_cp hrsnsL_len rfl
                          (by simp [hrsnsL_len])
                          ⟨fun _ => ⟨fun _ => rfl, fun hno => absurd hvc hno⟩,
                            fun h0 => absurd h0 hfl⟩ ?_
                        rw [← har'_eq, ← hrs'_eq]; framecalc
                    · ftactic => rw [hid_next]; pruned_omega
                    · ftactic =>
                        rw [hid_next]
                        have hnvc : ¬ ((buf[rpos + 1]?.getD 0#32).toNat < h.cur_vars.toNat) :=
                          mk_buf1_nlt (by assumption) hrp1_mod
                        have hfl : (hdr &&& 0x00200000#32) ≠ 0#32 := by assumption
                        refine pass2_hcl_next (hp := hp) (bufPtr := bufPtr) hmid_rlen
                          hcv_rsn hrsn_bd hmv_buf hrc hhdr hsz hrpos_clen hnext_chain
                          hpre_ar hmvL hblkL hrsnL harK_len hK_pre hK_cp hrsnsL_len rfl
                          hrsnsL_len
                          ⟨fun _ => ⟨fun hvc => absurd hvc hnvc, fun _ => rfl⟩,
                            fun h0 => absurd h0 hfl⟩ ?_
                        rw [← har'_eq]; framecalc
                    · ftactic => rw [hid_next]; pruned_omega
                    · ftactic =>
                        rw [hid_next]
                        have hfl0 : (hdr &&& 0x00200000#32) = 0#32 := by assumption
                        refine pass2_hcl_next (hp := hp) (bufPtr := bufPtr) hmid_rlen
                          hcv_rsn hrsn_bd hmv_buf hrc hhdr hsz hrpos_clen hnext_chain
                          hpre_ar hmvL hblkL hrsnL harK_len hK_pre hK_cp hrsnsL_len rfl
                          hrsnsL_len ⟨fun hne => absurd hfl0 hne, fun _ => rfl⟩ ?_
                        rw [← har'_eq]; framecalc
          · ftactic =>
              have hrpos_ge : rlen.toNat ≤ rpos := by bv_arith
              have hrpos_eq : rpos = rlen.toNat := by pruned_omega
              subst hrpos_eq
              have hpost := pass2_exit_post hmid_rlen harL_len hrsnsL_len hpre_ar hmv_buf hmvL
                hblkL hrsnL
              have hmL_u := pass2_unbox_hdr hmL; clear hmL
              sym =>
                fsteps
                · ftactic =>
                    have hm_lt : mid.toNat < dst.toNat := by assumption
                    exact hQ arL rsnsL _ hpost (by rw [ite_eq_left hm_lt]; framecalc)
                · ftactic =>
                    have hm_nlt : ¬ (mid.toNat < dst.toNat) := by assumption
                    exact hQ arL rsnsL _ hpost (by rw [ite_eq_right hm_nlt]; framecalc)

end LeanQbe.T.Examples.Kissat.Proofs.Collect
