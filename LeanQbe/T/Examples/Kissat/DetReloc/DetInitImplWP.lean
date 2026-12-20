/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.BoundaryHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_state_impl
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers

/-!
# Relocation-Aware `kissat_init_state_impl` Post-Arenas WP (`Kissat.DetReloc.DetInitImplWP`)

Adapts `init_arenas → init_header → zero_tables_part1 → zero_tables_part2` so
`kissat_zero_tables_part1`/`part2` receive `AllDataArrsInRData ρ₁ hd3`.
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Kissat.DetReloc
open Std.ExtHashMap LeanQbe.T LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dimacs LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Proofs.Internal

/-! ## 1. `detZeroTables1Spec` & `detZeroTables2Spec` -/

@[expose] public def detZeroTables1Spec (ρ₁ : Placement) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vals wvals lmrk : List (BitVec 8))
      (wvec repr tmk trc wstk mstk gu ll : List (BitVec 32)) (R : Mem 64 → Prop),
      AllDataArrsInRData ρ₁ h ∧
      let mx := h.max_vars.toNat
      let mdepth := h.min_depth.toNat
      let wcap := h.wcap.toNat
      mx < 2 * dimacsBound ∧ mdepth ≤ 1000 ∧ wcap < 2 * dimacsBound ∧
      vals.length = 2 * mx ∧ wvals.length = 2 * mx ∧ lmrk.length = 2 * mx ∧
      wvec.length = 4 * mx ∧ repr.length = 2 * mx ∧ tmk.length = 2 * mx ∧ trc.length = 2 * mx ∧
      wstk.length = wcap ∧ mstk.length = 2 * mdepth ∧ gu.length = 64 ∧ ll.length = 16 ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.walk_vals wvals ⋆
        array (t := i8) h.lit_mark lmrk ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.repr repr ⋆ array (t := i32) h.tarjan_mark tmk ⋆
        array (t := i32) h.tarjan_reach trc ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.min_stk mstk ⋆ array (t := i32) h.glue_used gu ⋆
        array (t := i32) h.last_learned ll ⋆ R) m ∧
      ∀ m',
        let wstk' := if 0 < wcap then wstk.set 0 0#32 else wstk
        (Eq (h.At hp) ⋆ array (t := i8) h.values (List.replicate (2 * mx) 0#8) ⋆
          array (t := i8) h.walk_vals (List.replicate (2 * mx) 0#8) ⋆
          array (t := i8) h.lit_mark (List.replicate (2 * mx) 0#8) ⋆
          array (t := i32) h.watch_vec (List.replicate (4 * mx) 0#32) ⋆
          array (t := i32) h.repr ((List.range (2 * mx)).map (BitVec.ofNat 32)) ⋆
          array (t := i32) h.tarjan_mark (List.replicate (2 * mx) 0#32) ⋆
          array (t := i32) h.tarjan_reach (List.replicate (2 * mx) 0#32) ⋆
          array (t := i32) h.watch_stk wstk' ⋆
          array (t := i32) h.min_stk (List.replicate (2 * mdepth) 0#32) ⋆
          array (t := i32) h.glue_used (List.replicate 64 0#32) ⋆
          array (t := i32) h.last_learned (List.replicate 16 0xFFFFFFFF#32) ⋆ R) m' →
        Q () m'

@[expose] public def detZeroTables2Spec (ρ₁ : Placement) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (mrk ph ptgt pbst wbst : List (BitVec 8))
      (fl lvl rsns hpa pos qp qn qs ftrl fdec : List (BitVec 32))
      (sc sig : List (BitVec 64)) (R : Mem 64 → Prop),
      AllDataArrsInRData ρ₁ h ∧
      let mx := h.max_vars.toNat
      mx < 2 * dimacsBound ∧
      mrk.length = mx ∧ ph.length = mx ∧ ptgt.length = mx ∧ pbst.length = mx ∧
      wbst.length = mx ∧ fl.length = mx ∧ lvl.length = mx ∧ rsns.length = mx ∧
      hpa.length = mx ∧ pos.length = mx ∧ qp.length = mx ∧ qn.length = mx ∧
      qs.length = mx ∧ ftrl.length = mx + 1 ∧ fdec.length = mx + 1 ∧
      sc.length = mx ∧ sig.length = mx ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.mark mrk ⋆ array (t := i8) h.phases ph ⋆
        array (t := i8) h.phases_target ptgt ⋆ array (t := i8) h.phases_best pbst ⋆
        array (t := i8) h.walk_best wbst ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
        array (t := i32) h.heap hpa ⋆ array (t := i32) h.pos pos ⋆
        array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
        array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.frame_trail ftrl ⋆
        array (t := i32) h.frame_dec fdec ⋆ array64 h.score sc ⋆
        array64 h.sim_sig sig ⋆ R) m ∧
      ∀ m',
        (Eq (h.At hp) ⋆ array (t := i8) h.mark (List.replicate mx 0#8) ⋆
          array (t := i8) h.phases (List.replicate mx 0#8) ⋆
          array (t := i8) h.phases_target (List.replicate mx 0#8) ⋆
          array (t := i8) h.phases_best (List.replicate mx 0#8) ⋆
          array (t := i8) h.walk_best (List.replicate mx 1#8) ⋆
          array (t := i32) h.flags (List.replicate mx 0#32) ⋆
          array (t := i32) h.level (List.replicate mx 0#32) ⋆
          array (t := i32) h.reason (List.replicate mx 0xFFFFFFFF#32) ⋆
          array (t := i32) h.heap (List.replicate mx 0#32) ⋆
          array (t := i32) h.pos (List.replicate mx 0xFFFFFFFF#32) ⋆
          array (t := i32) h.q_prev (List.replicate mx 0xFFFFFFFF#32) ⋆
          array (t := i32) h.q_next (List.replicate mx 0xFFFFFFFF#32) ⋆
          array (t := i32) h.q_stamp (List.replicate mx 0#32) ⋆
          array (t := i32) h.frame_trail (List.replicate (mx + 1) 0#32) ⋆
          array (t := i32) h.frame_dec (List.replicate (mx + 1) 0xFFFFFFFF#32) ⋆
          array64 h.score (List.replicate mx 0#64) ⋆
          array64 h.sim_sig (List.replicate mx 0#64) ⋆ R) m' → Q () m'

private theorem ex6_imp {α₁ α₂ α₃ α₄ α₅ α₆ : Type} {p q : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → Prop}
    (h : ∀ a₁ a₂ a₃ a₄ a₅ a₆, p a₁ a₂ a₃ a₄ a₅ a₆ → q a₁ a₂ a₃ a₄ a₅ a₆) :
    (∃ a₁ a₂ a₃ a₄ a₅ a₆, p a₁ a₂ a₃ a₄ a₅ a₆) → ∃ a₁ a₂ a₃ a₄ a₅ a₆, q a₁ a₂ a₃ a₄ a₅ a₆ := by
  rintro ⟨a₁, a₂, a₃, a₄, a₅, a₆, hp⟩; exact ⟨a₁, a₂, a₃, a₄, a₅, a₆, h a₁ a₂ a₃ a₄ a₅ a₆ hp⟩

public theorem detZeroTables1Spec_le (ρ₁ : Placement) :
    (detZeroTables1Spec ρ₁).Le kissatZeroTables1Spec := by
  rintro ⟨_, ⟨⟩⟩ _ _ _
  exact ex6_imp fun _ _ _ _ _ _ => ex6_imp fun _ _ _ _ _ _ => Exists.imp fun _ => And.right

public theorem detZeroTables2Spec_le (ρ₁ : Placement) :
    (detZeroTables2Spec ρ₁).Le kissatZeroTables2Spec := by
  rintro ⟨_, ⟨⟩⟩ _ _ _
  exact ex6_imp fun _ _ _ _ _ _ => ex6_imp fun _ _ _ _ _ _ =>
    ex6_imp fun _ _ _ _ _ _ => Exists.imp fun _ => And.right

/-! ## 2. Private Arithmetic, Separation & `InitStateHdrOk` Helpers -/

private theorem ex6_intro {α₁ α₂ α₃ α₄ α₅ α₆ : Type} {p : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → Prop}
    (a₁ : α₁) (a₂ : α₂) (a₃ : α₃) (a₄ : α₄) (a₅ : α₅) (a₆ : α₆) (h : p a₁ a₂ a₃ a₄ a₅ a₆) :
    ∃ x₁ x₂ x₃ x₄ x₅ x₆, p x₁ x₂ x₃ x₄ x₅ x₆ := ⟨a₁, a₂, a₃, a₄, a₅, a₆, h⟩
private theorem ex7_elim {α₁ α₂ α₃ α₄ α₅ α₆ α₇ : Type}
    {p : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → Prop} {q : Prop}
    (h : ∃ x₁ x₂ x₃ x₄ x₅ x₆ x₇, p x₁ x₂ x₃ x₄ x₅ x₆ x₇)
    (k : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇, p a₁ a₂ a₃ a₄ a₅ a₆ a₇ → q) : q := by
  rcases h with ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, hp⟩; exact k a₁ a₂ a₃ a₄ a₅ a₆ a₇ hp
private theorem and10_elim {P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ P₁₀ Q G : Prop}
    (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ P₁₀ ∧ Q)
    (k : P₈ → P₉ → P₁₀ → Q → (∀ Q', Q' → P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ Q') → G) : G :=
  let t4 := h.2.2.2.2; let t7 := t4.2.2.2
  k t7.1 t7.2.1 t7.2.2.1 t7.2.2.2 fun _ hq =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, t4.1, t4.2.1, t4.2.2.1, hq⟩
private theorem and17_elim {P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ P₁₀ P₁₁ P₁₂ P₁₃ P₁₄ P₁₅ P₁₆ P₁₇ Q G : Prop}
    (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ P₁₀ ∧ P₁₁ ∧ P₁₂ ∧
      P₁₃ ∧ P₁₄ ∧ P₁₅ ∧ P₁₆ ∧ P₁₇ ∧ Q)
    (k : Q → (∀ Q', Q' → P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ P₁₀ ∧ P₁₁ ∧ P₁₂ ∧
      P₁₃ ∧ P₁₄ ∧ P₁₅ ∧ P₁₆ ∧ P₁₇ ∧ Q') → G) : G :=
  let t4 := h.2.2.2.2; let t8 := t4.2.2.2.2; let t12 := t8.2.2.2.2; let t16 := t12.2.2.2.2
  k t16.2 fun _ hq => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, t4.1, t4.2.1, t4.2.2.1, t4.2.2.2.1,
    t8.1, t8.2.1, t8.2.2.1, t8.2.2.2.1, t12.1, t12.2.1, t12.2.2.1, t12.2.2.2.1, t16.1, hq⟩
private theorem bv64_ofNat_lt {x : Nat} (hx : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
private theorem bv64_sub_ofNat_toNat {a : BitVec 64} {b : Nat} (hb : b ≤ a.toNat) :
    (a - BitVec.ofNat 64 b).toNat = a.toNat - b := by
  have hbv := bv64_ofNat_lt (Nat.lt_of_le_of_lt hb a.isLt)
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hbv]; exact hb)), hbv]

private theorem wcap_pos_of_avail_dyn {adyn : Nat} (had : 40 ≤ adyn) : 1 ≤ fullInitWp adyn := by
  let q := adyn / 8; let ap := fullInitAp adyn; let rp := fullInitRp adyn
  have hq : 5 ≤ q := (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr had
  have hap5 : 5 * ap ≤ 3 * q := Nat.le_trans (Nat.mul_le_mul_left 5 (Nat.min_le_left _ _))
    (by rw [Nat.mul_comm 3]; exact Nat.mul_div_le _ 5)
  have h1 : 30 * (ap + rp) ≤ 35 * ap + 25 := by
    rw [Nat.mul_add, Nat.mul_assoc 5 6 rp, show 35 * ap + 25 = 30 * ap + 5 * (ap + 5) by
      rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.add_mul]]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 5 (Nat.mul_div_le _ 6)) _
  have h2 : 35 * ap + 25 ≤ 21 * q + 25 := by
    rw [Nat.mul_assoc 7 5, Nat.mul_assoc 7 3]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 7 hap5) 25
  have h3 : 21 * q + 25 < 30 * q := by
    rw [show 30 * q = 21 * q + 9 * q by rw [← Nat.add_mul]]
    exact Nat.add_lt_add_left
      (Nat.lt_of_lt_of_le (by decide : 25 < 9 * 5) (Nat.mul_le_mul_left 9 hq)) _
  have hlt := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) h3)
  exact Nat.le_min.mpr ⟨by rw [Nat.sub_sub]; exact Nat.sub_pos_of_lt hlt, by decide⟩
private theorem init_hsize_le {fx dc ec sc adyn avail : Nat}
    (hsz : fx + 12 * dc + 4 * ec + 4 * sc + adyn ≤ avail) :
    fx + 4 * (2 * fullInitAp adyn) + 4 * (2 * fullInitWp adyn) + 12 * dc +
      4 * (2 * fullInitRp adyn) + 4 * ec + 4 * sc ≤ avail := by
  have h1 := Nat.add_le_add_right
    (show fullInitWp adyn ≤ adyn / 8 - (fullInitAp adyn + fullInitRp adyn) by
      rw [← Nat.sub_sub]; exact Nat.min_le_left _ _) (fullInitAp adyn + fullInitRp adyn)
  rw [Nat.sub_add_cancel (fullInitAp_add_rp_le adyn), Nat.add_comm, Nat.add_right_comm] at h1
  have hmul := Nat.mul_le_mul_left 8 h1; rw [Nat.mul_add, Nat.mul_add] at hmul
  have h8 : ∀ x : Nat, 4 * (2 * x) = 8 * x := fun x => by rw [← Nat.mul_assoc]
  rw [h8, h8, h8, Nat.add_right_comm (fx + _) _ (12 * dc), Nat.add_right_comm fx _ (12 * dc),
    Nat.add_assoc (fx + 12 * dc), Nat.add_assoc (fx + 12 * dc),
    Nat.add_right_comm (fx + 12 * dc) _ (4 * ec),
    Nat.add_right_comm (fx + 12 * dc + 4 * ec) _ (4 * sc)]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hmul (Nat.mul_div_le adyn 8)) _) hsz
private theorem adyn_bounds {avail dn : BitVec 64} {fx dc ec sc nc : Nat}
    (hsz_max : fx + nc * 40 + 136 ≤ avail.toNat) (hdn_eq : dn.toNat = 12 * dc + 4 * ec + 4 * sc)
    (hdn_le : dn.toNat + 40 ≤ avail.toNat - fx) :
    40 ≤ (avail - BitVec.ofNat 64 fx - dn).toNat ∧
    fx + 12 * dc + 4 * ec + 4 * sc + (avail - BitVec.ofNat 64 fx - dn).toNat ≤ avail.toNat := by
  have hfx := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hsz_max)
  have hdn' := Nat.le_trans (Nat.le_add_right _ _) hdn_le
  have h1 := bv64_sub_ofNat_toNat (a := avail) hfx
  have hto : (avail - BitVec.ofNat 64 fx - dn).toNat = avail.toNat - fx - dn.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1]; exact hdn')), h1]
  exact ⟨by rw [hto]; exact Nat.le_sub_of_add_le' hdn_le, by
    rw [hto, Nat.add_assoc fx, Nat.add_assoc fx, ← hdn_eq, Nat.add_assoc,
      Nat.add_sub_of_le hdn', Nat.add_sub_of_le hfx]; exact Nat.le_refl _⟩

private theorem initArenas_initHeader_hdrOk_det
    {hd0 : FullHdr} {hdr_addr cnf_ptr fuel max_v del_cap ext_cap scr_cap : BitVec 64}
    {avail avail_dyn mv nc j : Nat} {cnfBytes rest : List UInt8}
    (hd_eq : hd0.d = { mv := BitVec.ofNat 64 mv, nc := BitVec.ofNat 64 nc
                     , cur := cnf_ptr + BitVec.ofNat 64 j, val := BitVec.ofNat 64 nc })
    (hmv_lt : mv < dimacsBound) (hnc_lt : nc < dimacsBound)
    (hparse : parseHeader cnfBytes = some (mv, nc, rest)) (hj : j ≤ cnfBytes.length)
    (hdrop : cnfBytes.drop j = rest) (havail_ge : fullHdrBytes ≤ avail)
    (hhp_fit : hdr_addr.toNat + avail < 2 ^ 64) (hmax_ge : mv ≤ max_v.toNat)
    (hmax_lt : max_v.toNat < 2 * dimacsBound) (hdel_lt : del_cap.toNat < dimacsBound)
    (hext_lt : ext_cap.toNat < dimacsBound) (hscr_lt : scr_cap.toNat < dimacsBound)
    (hadyn_ge : 40 ≤ avail_dyn) (hsize : Spec.Internal.fullFixedBytes max_v.toNat +
      12 * del_cap.toNat + 4 * ext_cap.toNat + 4 * scr_cap.toNat + avail_dyn ≤ avail) :
    let hd1 := ((hd0.set_delayed_cap del_cap).set_extend_cap ext_cap).set_scratch_cap scr_cap
    InitStateHdrOk (initHeaderUpd (initArenasUpd hd1 hdr_addr max_v.toNat avail_dyn)
      (BitVec.ofNat 64 mv) max_v fuel) hdr_addr avail cnf_ptr cnfBytes j rest fuel := by
  intro hd1; let hd2 := initArenasUpd hd1 hdr_addr max_v.toNat avail_dyn
  let hd3 := initHeaderUpd hd2 (BitVec.ofNat 64 mv) max_v fuel
  have hto : ∀ {n}, n < 2 * dimacsBound → (BitVec.ofNat 64 n).toNat = n :=
    fun hn => bv64_ofNat_lt (Nat.lt_trans hn (by unfold dimacsBound; decide))
  have hlt2 : dimacsBound < 2 * dimacsBound := by unfold dimacsBound; decide
  have h2b : 2 * 134217727 < 2 * dimacsBound := by unfold dimacsBound; decide
  have hap2 : 2 * fullInitAp avail_dyn < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.min_le_right _ _)) h2b
  have hwp2 : 2 * fullInitWp avail_dyn < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.min_le_right _ _)) h2b
  have hrp2 : 2 * fullInitRp avail_dyn < 2 * dimacsBound := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 2 (Nat.div_le_div_right (Nat.add_le_add_right (Nat.min_le_right _ _) 5)))
    (by unfold dimacsBound; decide)
  have h1s : hd1.delayed_cap = del_cap ∧ hd1.extend_cap = ext_cap ∧
      hd1.scratch_cap = scr_cap ∧ hd1.d = hd0.d := by
    dsimp only [hd1, FullHdr.set_scratch_cap, FullHdr.set_extend_cap, FullHdr.set_delayed_cap]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have h3d : hd3.delayed_cap = del_cap := h1s.1; have h3e : hd3.extend_cap = ext_cap := h1s.2.1
  have h3s : hd3.scratch_cap = scr_cap := h1s.2.2.1
  have h2d : hd2.d = hd1.d := by dsimp only [hd2, initArenasUpd, initPtrsUpd]
  have hd3_d' := ((show hd3.d = hd2.d from rfl).trans (h2d.trans h1s.2.2.2)).trans hd_eq
  have hd3_mv := congrArg KissatDimacs.mv hd3_d'; have hd3_nc := congrArg KissatDimacs.nc hd3_d'
  have hmv_to := hto (Nat.lt_trans hmv_lt hlt2); have hnc_to := hto (Nat.lt_trans hnc_lt hlt2)
  have hac_to : hd3.arena_cap.toNat = 2 * fullInitAp avail_dyn := hto hap2
  have hwc_to : hd3.wcap.toNat = 2 * fullInitWp avail_dyn := hto hwp2
  have hrc_to : hd3.red_cap.toNat = 2 * fullInitRp avail_dyn := hto hrp2
  have hbva_to : hd3.bva_cap.toNat = max_v.toNat - mv := bv64_sub_ofNat_toNat hmax_ge
  have hec_shl : ext_cap <<< (2 : Nat) = BitVec.ofNat 64 (4 * ext_cap.toNat) :=
    BitVec.eq_of_toNat_eq <| by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm _ 4, BitVec.toNat_ofNat]
  have hdel_mul : del_cap * 12#64 = BitVec.ofNat 64 (12 * del_cap.toNat) :=
    BitVec.eq_of_toNat_eq <| by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
      change (del_cap.toNat * 12) % 2 ^ 64 = (12 * del_cap.toNat) % 2 ^ 64; rw [Nat.mul_comm]
  exact ⟨by rw [hd3_mv, hmv_to]; exact hmv_lt,
    by rw [hd3_mv, hmv_to, hbva_to]; exact (Nat.add_sub_of_le hmax_ge).symm,
    hmax_lt, by rw [hd3_nc, hnc_to]; exact hnc_lt, by rw [hac_to]; exact hap2,
    by rw [hwc_to]; exact Nat.mul_pos (by decide) (wcap_pos_of_avail_dyn hadyn_ge),
    by rw [hwc_to]; exact hwp2, by rw [h3d]; exact hdel_lt, by rw [hrc_to]; exact hrp2,
    by rw [h3e]; exact hext_lt, by rw [h3s]; exact hscr_lt, havail_ge, hhp_fit,
    by rw [hac_to, hwc_to, hrc_to, h3d, h3e, h3s]; exact init_hsize_le hsize, rfl,
    by rw [hac_to, ← Nat.mul_assoc]; rfl, by rw [hwc_to, ← Nat.mul_assoc]; rfl,
    by change hd2.red_refs = hd3.delayed + BitVec.ofNat 64 (12 * hd1.delayed_cap.toNat)
       dsimp only [hd2, initArenasUpd]; rw [h1s.1, hdel_mul]; rfl,
    by rw [hrc_to, ← Nat.mul_assoc]; rfl,
    by change hd2.scratch_buf = hd3.extend_stk + BitVec.ofNat 64 (4 * hd1.extend_cap.toNat)
       dsimp only [hd2, initArenasUpd]; rw [h1s.2.1, hec_shl]; rfl,
    by rw [hd3_mv]; rfl, by rw [hd3_mv, hd3_nc, hmv_to, hnc_to]; exact hparse, hj, hdrop,
    congrArg KissatDimacs.cur hd3_d', (congrArg KissatDimacs.val hd3_d').trans hd3_nc.symm⟩

private theorem sep_assoc6 (H A B C D E F : Mem 64 → Prop) :
    H ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) = H ⋆ A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F := by repeat rw [← sep_assoc]
private theorem sep_l_mp {P P' R : Mem 64 → Prop} {m : Mem 64} (h : P = P') (hm : (P ⋆ R) m) :
    (P' ⋆ R) m := h ▸ hm
private theorem sep_focus_reg {H B Reg R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (B ⋆ (Reg ⋆ R))) m) : (Reg ⋆ (B ⋆ H ⋆ R)) m := by
  rwa [sep_comm_l H B, sep_comm_l H Reg, sep_comm_l B Reg, ← sep_assoc B H R] at h
private theorem sep_to_zt1 {P1 P2 D Pad B H R : Mem 64 → Prop} {m : Mem 64}
    (h : ((P1 ⋆ P2 ⋆ D ⋆ Pad) ⋆ (B ⋆ H ⋆ R)) m) : (H ⋆ P1 ⋆ (P2 ⋆ (B ⋆ (D ⋆ (Pad ⋆ R))))) m := by
  rwa [sep_assoc (P1 ⋆ P2) D Pad, sep_assoc P1 P2, sep_assoc B H R, sep_assoc P1, sep_assoc P2,
    sep_assoc D, sep_comm_l Pad B, sep_comm_l D B, sep_comm_l Pad H, sep_comm_l D H,
    sep_comm_l B H, sep_comm_l P2 H, sep_comm_l P1 H, ← sep_assoc H P1] at h
private theorem sep_zt1_to_zt2 {H P1 P2 X : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ P1 ⋆ (P2 ⋆ X)) m) : (H ⋆ P2 ⋆ (P1 ⋆ X)) m := by
  rwa [sep_assoc H P1, sep_comm_l P1 P2, ← sep_assoc H P2] at h
private theorem sep_zt2_final {H P1 P2 B D Pad R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ P2 ⋆ (P1 ⋆ (B ⋆ (D ⋆ (Pad ⋆ R))))) m) : (B ⋆ H ⋆ (P1 ⋆ P2 ⋆ D ⋆ Pad) ⋆ R) m := by
  rwa [sep_assoc H P2, sep_comm_l P2 P1, sep_comm_l P2 B, sep_comm_l P1 B, sep_comm_l H B,
    ← sep_assoc B H, ← sep_assoc P1 P2, ← sep_assoc (P1 ⋆ P2) D, ← sep_assoc (P1 ⋆ P2 ⋆ D) Pad,
    ← sep_assoc (B ⋆ H)] at h
private theorem mk_wstk_ok {mx ac wc dc rc ec sc : Nat} (a : InitDynArrs mx ac wc dc rc ec sc)
    {w : List (BitVec 32)} (hw : w.length = wc) :
    a.trl.length = mx ∧ a.tpos.length = mx ∧ a.tmp.length = mx ∧ a.mclr.length = mx ∧
    a.shrk.length = mx ∧ a.wsort.length = 2 * mx ∧ a.ws1.length = 2 * mx ∧ a.ws2.length = 2 * mx ∧
    a.arena.length = ac ∧ w.length = wc ∧ a.del.length = 3 * dc ∧ a.red.length = rc ∧
    a.ext.length = ec ∧ a.sbuf.length = sc :=
  let t4 := a.ok.2.2.2.2; let t8 := t4.2.2.2.2; let t10 := t8.2.2
  ⟨a.ok.1, a.ok.2.1, a.ok.2.2.1, a.ok.2.2.2.1, t4.1, t4.2.1, t4.2.2.1, t4.2.2.2.1,
   t8.1, hw, t10.1, t10.2.1, t10.2.2.1, t10.2.2.2⟩
private theorem dynArr_wstk_len {mx ac wc dc rc ec sc : Nat}
    (a : InitDynArrs mx ac wc dc rc ec sc) : a.wstk.length = wc := a.ok.2.2.2.2.2.2.2.2.2.1
private theorem wp_call_has {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {f : Sym}
    {as bs : List Ty} {S : Spec as bs} (h : Γ.Has f S) (args : Tup (Arg Val) as)
    (k : Tup Val bs → Expr Val Cont rs) {m : Mem 64}
    (hs : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) : wp Γ Q X (.call f args k) m :=
  ⟨_, _, h _ _ _ _ hs, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
private def ztTail (hdr_addr : Val i64) : Expr Val Cont [Ty.bool] :=
  Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part1" (Arg.var hdr_addr, PUnit.unit)
    fun _ => Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part2"
      (Arg.var hdr_addr, PUnit.unit) fun _ => Expr.ret (Arg.imm true, PUnit.unit)

private theorem init_state_zero_tables_det (Γ : Env) (ρ₁ : Placement)
    (hZt1 : Γ.Has "kissat_zero_tables_part1" (detZeroTables1Spec ρ₁))
    (hZt2 : Γ.Has "kissat_zero_tables_part2" (detZeroTables2Spec ρ₁))
    {cnf_ptr hdr_addr avail fuel : Val i64} {cnfBytes rest : List UInt8}
    {R : Mem 64 → Prop} {j : Nat} {hd3 : FullHdr} {Q : Post [Ty.bool]} {X : XPost} {m3 : Mem 64}
    (hcarve : ρ₁.base 2 = hdr_addr + fullHdrBytes64) (hav : avail.toNat ≤ fullHdrBytes + ρ₁.size 2)
    (hsOk : InitStateHdrOk hd3 hdr_addr avail.toNat cnf_ptr cnfBytes j rest fuel)
    (hm3 : (Eq (hd3.At hdr_addr) ⋆ (bytes cnf_ptr cnfBytes ⋆
      (region (hdr_addr + fullHdrBytes64) (avail.toNat - fullHdrBytes) ⋆ R))) m3)
    (hOk : ∀ (a : InitDynArrs hd3.max_vars.toNat hd3.arena_cap.toNat hd3.wcap.toNat
        hd3.delayed_cap.toNat hd3.red_cap.toNat hd3.extend_cap.toNat hd3.scratch_cap.toNat)
      (m' : Mem 64), (bytes cnf_ptr cnfBytes ⋆ Eq (hd3.At hdr_addr) ⋆
        initStateArrsMem hd3 avail.toNat a ⋆ R) m' → Q (true, ()) m') :
    wp Γ Q X (ztTail hdr_addr) m3 := by
  have hAll := AllDataArrsInRData_of_initStateHdrOk hcarve hav hsOk
  obtain ⟨m_reg, m_rest, hu, hdj, hreg, hrest⟩ := sep_iff.mp (sep_focus_reg hm3)
  refine ex7_elim (full_avail_to_pre_arrays (initGeom_of_hdrOk hsOk) hreg)
    fun vals wvals lmrk mrk ph ptgt pbst h1 => ex7_elim h1 fun wbst wvec repr tmk trc mstk gu h2 =>
    ex7_elim h2 fun ll fl lvl rsns hpa pos qp h3 =>
    ex7_elim h3 fun qn qs ftrl fdec sc_arr sig_arr dynArr hp =>
    and10_elim hp fun hms hgu hll hp2 hmk1 => and17_elim hp2 fun hm_arrs hmk2 => ?_
  have hmdepth_eq : hd3.min_depth.toNat = Spec.Internal.fullMinDepthOf hd3.max_vars.toNat := by
    rw [congrArg FullHdr.min_depth hsOk.ptrs_eq.symm]
    exact bv64_ofNat_lt
      (Nat.lt_of_le_of_lt (Proofs.Internal.fullMinDepthOf_le _) (by decide : 1000 < 2 ^ 64))
  have hm_zt1 := sep_l_mp (by rw [prePart1Arrs_eq, sep_assoc6, sep_assoc6])
    (sep_to_zt1 (sep_iff.mpr ⟨m_reg, m_rest, hu, hdj, hm_arrs, hrest⟩))
  refine wp_call_has hZt1 _ _
    (ex6_intro hd3 vals wvals lmrk wvec repr (ex6_intro tmk trc dynArr.wstk mstk gu ll
      ⟨_, hAll, hsOk.max_vars_lt, by rw [hmdepth_eq]; exact Proofs.Internal.fullMinDepthOf_le _,
        hsOk.wcap_lt, hmk1 _ ⟨dynArr_wstk_len dynArr, by rw [hmdepth_eq]; exact hms,
          hgu, hll, hm_zt1, ?_⟩⟩))
  intro m4 wstk' hm4
  have hm4' : (Eq (hd3.At hdr_addr) ⋆ initZeroedPart1Arrs hd3 wstk' ⋆ _) m4 :=
    sep_l_mp (by rw [hmdepth_eq, ← sep_assoc6 (Eq _), ← sep_assoc6 (Eq _)]; rfl) hm4
  have hm_zt2 := sep_l_mp (by rw [prePart2Arrs_eq, sep_assoc6, sep_assoc6, sep_assoc6, ← sep_assoc])
    (sep_zt1_to_zt2 hm4')
  refine wp_call_has hZt2 _ _
    (ex6_intro hd3 mrk ph ptgt pbst wbst (ex6_intro fl lvl rsns hpa pos qp
      (ex6_intro qn qs ftrl fdec sc_arr sig_arr ⟨_, hAll, hsOk.max_vars_lt, hmk2 _ ⟨hm_zt2, ?_⟩⟩)))
  intro m5 hm5
  have hm5' : (Eq (hd3.At hdr_addr) ⋆ initZeroedPart2Arrs hd3 ⋆ _) m5 :=
    sep_l_mp (by
      rw [← sep_assoc6 (Eq _), ← sep_assoc6 (Eq _), ← sep_assoc6 (Eq _), sep_assoc (Eq _)]; rfl) hm5
  have hwl' : wstk'.length = hd3.wcap.toNat := by
    have hwpos : 0 < hd3.wcap.toNat := hsOk.wcap_pos
    dsimp only [wstk']; rw [ite_eq_left hwpos, List.length_set]; exact dynArr_wstk_len dynArr
  exact hOk { dynArr with wstk := wstk', ok := mk_wstk_ok dynArr hwl' } m5 (sep_zt2_final hm5')

/-! ## 3. Public Post-Arenas Tail for `detEnv ρ₁` -/

public theorem init_state_post_arenas_det (Γ : Env) (ρ₁ : Placement)
    (hArenas : Γ.Has "kissat_init_arenas" kissatInitArenasSpec)
    (hInitHdr : Γ.Has "kissat_init_header" kissatInitHeaderSpec)
    (hZt1 : Γ.Has "kissat_zero_tables_part1" (detZeroTables1Spec ρ₁))
    (hZt2 : Γ.Has "kissat_zero_tables_part2" (detZeroTables2Spec ρ₁))
    {cnf_ptr hdr_addr avail fuel max_v dc ec sc dn : Val i64}
    {cnfBytes rest : List UInt8} {R : Mem 64 → Prop} {mv nc j : Nat}
    {hd0 : FullHdr} {Q : Post [Ty.bool]} {X : XPost} {m2 : Mem 64}
    (hcarve : ρ₁.base 2 = hdr_addr + fullHdrBytes64)
    (hav_rdata : avail.toNat ≤ fullHdrBytes + ρ₁.size 2)
    (hd_eq : hd0.d =
      { mv := BitVec.ofNat 64 mv, nc := BitVec.ofNat 64 nc
      , cur := cnf_ptr + BitVec.ofNat 64 j, val := BitVec.ofNat 64 nc })
    (hmv_lt : mv < dimacsBound) (hnc_lt : nc < dimacsBound)
    (hparse : parseHeader cnfBytes = some (mv, nc, rest))
    (hj : j ≤ cnfBytes.length) (hdrop : List.drop j cnfBytes = rest)
    (h1152 : fullHdrBytes ≤ avail.toNat) (hfit : hdr_addr.toNat + avail.toNat < 2 ^ 64)
    (hmax_ge : mv ≤ max_v.toNat) (hmax_lt : max_v.toNat < 2 * dimacsBound)
    (hdc_lt : dc.toNat < dimacsBound) (hec_lt : ec.toNat < dimacsBound)
    (hsc_lt : sc.toNat < dimacsBound)
    (hsz_max : Spec.Internal.fullFixedBytes max_v.toNat + nc * 40 + 136 ≤ avail.toNat)
    (hdn_eq : dn.toNat = 12 * dc.toNat + 4 * ec.toNat + 4 * sc.toNat)
    (hdn_le : dn.toNat + 40 ≤ avail.toNat - Spec.Internal.fullFixedBytes max_v.toNat)
    (hm : (Eq ((((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc).toBytes.At
        hdr_addr) ⋆
      (bytes cnf_ptr cnfBytes ⋆
        (region (hdr_addr + fullHdrBytes64) (avail.toNat - fullHdrBytes) ⋆ R))) m2)
    (hOk : ∀ (hd : FullHdr)
        (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
          hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
        (j : Nat) (rest : List UInt8) (m' : Mem 64),
        InitStateHdrOk hd hdr_addr avail.toNat cnf_ptr cnfBytes j rest fuel →
        (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At hdr_addr) ⋆
          initStateArrsMem hd avail.toNat a ⋆ R) m' →
        Q (true, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_init_arenas"
        (Arg.var hdr_addr, Arg.var hdr_addr, Arg.var max_v,
          Arg.var (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat) - dn),
          PUnit.unit)
        fun _ =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_init_header"
          (Arg.var hdr_addr, Arg.var (BitVec.ofNat 64 mv), Arg.var max_v, Arg.var fuel, PUnit.unit)
          fun _ =>
          Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part1"
            (Arg.var hdr_addr, PUnit.unit)
            fun _ =>
            Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part2"
              (Arg.var hdr_addr, PUnit.unit)
              fun _ =>
              Expr.ret (Arg.imm true, PUnit.unit)) m2 := by
  have hab := adyn_bounds hsz_max hdn_eq hdn_le
  refine wp_call_has hArenas _ _ ⟨_, _, hmax_lt, hdc_lt, hec_lt, hm, fun m1 hm1 =>
    wp_call_has hInitHdr _ _ ⟨_, _, hm1, fun m3 hm3 => ?_⟩⟩
  have hsOk := initArenas_initHeader_hdrOk_det (fuel := fuel) hd_eq hmv_lt hnc_lt
    hparse hj hdrop h1152 hfit hmax_ge hmax_lt hdc_lt hec_lt hsc_lt hab.1 hab.2
  exact init_state_zero_tables_det Γ ρ₁ hZt1 hZt2 hcarve hav_rdata hsOk hm3
    (fun a m' hm' => hOk _ a j rest m' hsOk hm')

end LeanQbe.T.Examples.Kissat.DetReloc
