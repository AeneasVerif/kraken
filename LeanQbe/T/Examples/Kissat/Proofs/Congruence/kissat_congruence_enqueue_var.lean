/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Soundness Proof for `kissat_congruence_enqueue_var`
(`Proofs.Congruence.kissat_congruence_enqueue_var`)

Certifies `Src.Congruence.kissat_congruence_enqueue_var` against canonical
`Spec.Congruence.congEnqVarSpec` via direct `O(1)` `FC.Head` steps.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Congruence LeanQbe.T.Examples.Kissat.Src.Congruence

/-! ## 1. Pure Arithmetic, Separation & `FC.Head` Micro-Kit -/

private theorem ev_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h congEnqVarArrs vs = array (t := i32) h.scratch_buf vs.scratch_buf := sep_emp _
private theorem ev_ctrl_some {scr : List (BitVec 32)} {idx : Nat} {val : BitVec 32}
    (hlt : idx < scr.length) (heq : scr[idx]?.getD 0#32 = val) : scr[idx]? = some val := by
  rw [List.getElem?_eq_getElem hlt] at heq ⊢; exact congrArg some heq
private theorem ev_ctrl_val {scr : List (BitVec 32)} {idx : Nat} {val : BitVec 32}
    (hlt : idx < scr.length) (heq : scr[idx]?.getD 0#32 = val) : scr[idx]'hlt = val := by
  rw [List.getElem?_eq_getElem hlt] at heq; exact heq
private theorem ev_ctrl_lt {c sc k : Nat} (hc12 : c + 12 ≤ sc) (hk : k < 12) : c + k < sc :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk c) hc12
private theorem ev_bv64_add_off {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  have hk : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left k a.toNat) h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]
private theorem ev_zext32 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem ev_zext_add {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a.setWidth 64 + b.setWidth 64).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, ev_zext32, ev_zext32, Nat.mod_eq_of_lt h]
private theorem ev_addr4 (b idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])
private theorem ev_lit_lt {lit : BitVec 32} {cv : Nat}
    (h : (lit >>> (1 : Nat)).toNat < cv) : lit.toNat < 2 * cv := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one] at h
  have h1 : 2 * (lit.toNat / 2) + 2 ≤ 2 * cv := by
    rw [show 2 * (lit.toNat / 2) + 2 = 2 * (lit.toNat / 2 + 1) by rw [Nat.mul_add, Nat.mul_one]]
    exact Nat.mul_le_mul_left 2 h
  rw [← Nat.div_add_mod lit.toNat 2]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by decide)) _) h1
private theorem ev_vw_lt {v : BitVec 32} {cv : Nat} (h : v.toNat < cv) :
    (v >>> (5 : Nat)).toNat < congInqWords cv := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; unfold congInqWords
  have h2 := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right h 31)
  rw [Nat.add_div_right _ (by decide : 0 < 32)] at h2
  exact Nat.lt_of_lt_of_le h2 (Nat.le_max_right 1 _)
private theorem ev_ring_ne {a k c m : Nat} (hkc : k < c) (hcm : c < m) :
    (a + k) % m ≠ (a + c) % m := by
  intro heq
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_trans hkc hcm)
  have hck_pos : 0 < c - k := Nat.sub_pos_of_lt hkc
  have hck_lt : c - k < m := Nat.lt_of_le_of_lt (Nat.sub_le c k) hcm
  have hr : (a + k) % m < m := Nat.mod_lt _ hm
  have h2 : ((a + k) % m + (c - k)) % m = (a + k) % m := by
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hkc), heq]
  by_cases hlt : (a + k) % m + (c - k) < m
  · rw [Nat.mod_eq_of_lt hlt] at h2
    exact Nat.ne_of_gt (Nat.lt_add_of_pos_right hck_pos) h2
  · have hge : m ≤ (a + k) % m + (c - k) := Nat.le_of_not_lt hlt
    have hsub : (a + k) % m + (c - k) = ((a + k) % m + (c - k) - m) + m :=
      (Nat.sub_add_cancel hge).symm
    have hsub_lt : (a + k) % m + (c - k) - m < m :=
      Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add hr hck_lt)
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt] at h2
    have h3 := congrArg (· + m) h2; rw [Nat.sub_add_cancel hge] at h3
    exact Nat.ne_of_lt hck_lt (Nat.add_left_cancel h3)
private theorem ev_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem ev_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩

section HeadKit
variable {Γ : Env} {Q : Post []} {X : XPost} {hp : BitVec 64} {h : FullHdr}
  {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem ev_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont []}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl
    (ev_ld_l hm fun h1 => ev_ld_l h1 fun hh => by
      have hbl := FullHdr.toBytes_length h
      have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
      rw [hs] at hsp; exact loadVal_cell64 (hsp ▸ (show bytes hp h.toBytes _ from hh))) hk

private theorem ev_ld_scr_at {idx : BitVec 64} {n : Nat}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hn : idx.toNat = n) (hi : n < scr.length) :
    loadVal m i32 (h.scratch_buf + idx * 4#64) = some (scr[n]'hi) :=
  ev_addr4 h.scratch_buf idx hn ▸ ev_ld_l hm fun h1 =>
    loadVal_array (t := i32) (by decide) hi (sep_comm (Eq (h.At hp)) _ ▸ h1)

private theorem ev_st_scr_ok {idx : BitVec 64} {n : Nat} {v : BitVec 32}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hn : idx.toNat = n) (hi : n < scr.length) :
    storeOk m i32 (h.scratch_buf + idx * 4#64) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (scr.set n v) ⋆ R)
      (storeMem m i32 (h.scratch_buf + idx * 4#64) v) :=
  let hs := ev_st_l hm fun h1 =>
    let hs1 := store_array (t := i32) v (by decide) hi (sep_comm (Eq (h.At hp)) _ ▸ h1)
    ⟨hs1.1, sep_comm _ (Eq (h.At hp)) ▸ hs1.2⟩
  ⟨ev_addr4 h.scratch_buf idx hn ▸ hs.1, ev_addr4 h.scratch_buf idx hn ▸ hs.2⟩

private theorem ev_ld_scr {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hn : idx.toNat = n) (hi : n < scr.length) (hk : wp Γ Q X (k (scr[n]'hi)) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4#64, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var h.scratch_buf, .var o.1, ())⟩ fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl (ev_ld_scr_at hm hn hi) hk

private theorem ev_ld_scr_add {a b : Arg Val i64} {va vb : BitVec 64} {n : Nat}
    {k : Val i32 → Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hn : (va + vb).toNat = n) (hi : n < scr.length) (hk : wp Γ Q X (k (scr[n]'hi)) m) :
    wp Γ Q X (.let_ ⟨.add i64, (a, b, ())⟩ fun idx =>
      .let_ ⟨.mul i64, (.var idx.1, .imm 4#64, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var h.scratch_buf, .var o.1, ())⟩ fun p => .load i32 (.var p.1) k) m :=
  head_wp_add ha hb <| ev_ld_scr hm hn hi hk

private theorem ev_ld_scr_add_z {a b : Arg Val i64} {va vb : BitVec 64} {n : Nat}
    {k : K1 [] i64} (ha : a.val = va) (hb : b.val = vb)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hn : (va + vb).toNat = n) (hi : n < scr.length)
    (hk : wp Γ Q X (k ((scr[n]'hi).setWidth 64, ())) m) :
    wp Γ Q X (.let_ ⟨.add i64, (a, b, ())⟩ fun idx =>
      .let_ ⟨.mul i64, (.var idx.1, .imm 4#64, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var h.scratch_buf, .var o.1, ())⟩ fun p =>
      .load i32 (.var p.1) fun v => .let_ ⟨.zext 32 64, (.var v, ())⟩ k) m :=
  ev_ld_scr_add ha hb hm hn hi <| head_wp_zext rfl (by decide) hk

private theorem ev_commit_stores {ctrl_off inq_off64 q_off64 vw : BitVec 64}
    {occ_bkt32 q_head q_len vbit lit : BitVec 32} {i1 i2 i3 : Nat} {J : Cont []}
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hi1 : (inq_off64 + vw).toNat = i1) (hl1 : i1 < scr.length)
    (hi2 : (q_off64 + ((q_head + q_len) &&& (occ_bkt32 - 1#32)).setWidth 64).toNat = i2)
    (hl2 : i2 < scr.length) (hi3 : (ctrl_off + 5#64).toNat = i3) (hl3 : i3 < scr.length)
    (hJ : ∀ m3, (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf
      (((scr.set i1 ((scr[i1]'hl1) ||| vbit)).set i2 lit).set i3 (q_len + 1#32)) ⋆ R) m3 →
      J () m3) :
    wp Γ Q X
      (.let_ ⟨.add i32, (.var q_head, .var q_len, ())⟩ fun p0 =>
       .let_ ⟨.sub i32, (.var occ_bkt32, .imm 1#32, ())⟩ fun p1 =>
       .let_ ⟨.and i32, (.var p0.1, .var p1.1, ())⟩ fun p2 =>
       .let_ ⟨.add i64, (.var inq_off64, .var vw, ())⟩ fun p3 =>
       .let_ ⟨.mul i64, (.var p3.1, .imm 4#64, ())⟩ fun p4 =>
       .let_ ⟨.add i64, (.var h.scratch_buf, .var p4.1, ())⟩ fun p5 =>
       .let_ ⟨.add i64, (.var inq_off64, .var vw, ())⟩ fun p6 =>
       .let_ ⟨.mul i64, (.var p6.1, .imm 4#64, ())⟩ fun p7 =>
       .let_ ⟨.add i64, (.var h.scratch_buf, .var p7.1, ())⟩ fun p8 =>
       .load i32 (.var p8.1) fun ld =>
       .let_ ⟨.or i32, (.var ld, .var vbit, ())⟩ fun p9 =>
       .store (.var p9.1) (.var p5.1)
         (.let_ ⟨.zext 32 64, (.var p2.1, ())⟩ fun p10 =>
          .let_ ⟨.add i64, (.var q_off64, .var p10.1, ())⟩ fun p11 =>
          .let_ ⟨.mul i64, (.var p11.1, .imm 4#64, ())⟩ fun p12 =>
          .let_ ⟨.add i64, (.var h.scratch_buf, .var p12.1, ())⟩ fun p13 =>
          .store (t := i32) (.var lit) (.var p13.1)
            (.let_ ⟨.add i64, (.var ctrl_off, .imm 5#64, ())⟩ fun p14 =>
             .let_ ⟨.mul i64, (.var p14.1, .imm 4#64, ())⟩ fun p15 =>
             .let_ ⟨.add i64, (.var h.scratch_buf, .var p15.1, ())⟩ fun p16 =>
             .let_ ⟨.add i32, (.var q_len, .imm 1#32, ())⟩ fun p17 =>
             .store (.var p17.1) (.var p16.1) (.jump J ())))) m := by
  have hs1 := ev_st_scr_ok (v := (scr[i1]'hl1) ||| vbit) hm0 hi1 hl1
  refine head_wp_add rfl rfl <| head_wp_sub rfl rfl <| head_wp_and rfl rfl <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ev_ld_scr_add rfl rfl hm0 hi1 hl1 <| head_wp_or rfl rfl <| ⟨hs1.1, ?_⟩
  have hs2 := ev_st_scr_ok (v := lit) hs1.2 hi2 (by rw [List.length_set]; exact hl2)
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| ⟨hs2.1, ?_⟩
  have hs3 := ev_st_scr_ok (v := q_len + 1#32) hs2.2 hi3
    (by rw [List.length_set, List.length_set]; exact hl3)
  exact head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_add rfl rfl <| ⟨hs3.1, head_wp_jump rfl rfl (hJ _ hs3.2)⟩

private theorem ev_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e1 e2 : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (h1 : va = vb → wp Γ Q X e1 m) (h2 : va ≠ vb → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun h => h1 (beq_iff_eq.mp h)) (fun h => h2 (beq_eq_false_iff_ne.mp h))

private theorem ev_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e1 e2 : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (h1 : vb.toNat ≤ va.toNat → wp Γ Q X e1 m) (h2 : va.toNat < vb.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .uge (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun h => h1 (of_decide_eq_true h)) (fun h => h2 (Nat.lt_of_not_le (of_decide_eq_false h)))

private theorem ev_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e1 e2 : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (h1 : va.toNat < vb.toNat → wp Γ Q X e1 m) (h2 : vb.toNat ≤ va.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun h => h1 (of_decide_eq_true h)) (fun h => h2 (Nat.le_of_not_lt (of_decide_eq_false h)))

end HeadKit

/-! ## 2. Join Postcondition & Update Preservation -/

private def EnqPres (h : FullHdr) (vs : ArrVals) (ctrl_off occ_bkt bkt_off tail_off inq_off
    q_off ht_off ht_sz : Nat) (scr' : List (BitVec 32)) : Prop :=
  scr'[ctrl_off]? = some (BitVec.ofNat 32 occ_bkt) ∧
  scr'[ctrl_off + 1]? = some (BitVec.ofNat 32 bkt_off) ∧
  scr'[ctrl_off + 2]? = some (BitVec.ofNat 32 inq_off) ∧
  scr'[ctrl_off + 3]? = some (BitVec.ofNat 32 q_off) ∧
  scr'[ctrl_off + 4]? = vs.scratch_buf[ctrl_off + 4]? ∧
  scr'[ctrl_off + 6]? = some (BitVec.ofNat 32 ht_off) ∧
  scr'[ctrl_off + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
  scr'[ctrl_off + 8]? = vs.scratch_buf[ctrl_off + 8]? ∧
  scr'[ctrl_off + 9]? = some (BitVec.ofNat 32 tail_off) ∧
  scr'[ctrl_off + 10]? = vs.scratch_buf[ctrl_off + 10]? ∧
  scr'[ctrl_off + 11]? = vs.scratch_buf[ctrl_off + 11]? ∧
  (∀ idx, idx ≠ ctrl_off + 5 → ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
    ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
    scr'[idx]? = vs.scratch_buf[idx]?)

private def EnqPostPred (h : FullHdr) (vs : ArrVals) (hp ctrl_off : BitVec 64)
    (g_len occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat) (R : Mem 64 → Prop) :
    Mem 64 → Prop := fun m' =>
  ∃ scr' : List (BitVec 32), scr'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr' g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz ∧
    EnqPres h vs ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz scr' ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m'

private theorem ev_pres_same {h : FullHdr} {vs : ArrVals} {ctrl_off g_len occ_bkt bkt_off tail_off
    inq_off q_off ht_off ht_sz : Nat} (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hlay : CongCtrlLayout h vs.scratch_buf g_len ctrl_off occ_bkt bkt_off tail_off inq_off
      q_off ht_off ht_sz) :
    EnqPres h vs ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz vs.scratch_buf := by
  have hc : ctrl_off + 12 ≤ vs.scratch_buf.length := hscr_len.symm ▸ hlay.2.2.1
  have hL := hlay.2.2.2.2.2
  exact ⟨ev_ctrl_some (hscr_len.symm ▸ hlay.2.1) hL.1,
    ev_ctrl_some (ev_ctrl_lt hc (by decide)) hL.2.1,
    ev_ctrl_some (ev_ctrl_lt hc (by decide)) hL.2.2.1,
    ev_ctrl_some (ev_ctrl_lt hc (by decide)) hL.2.2.2.1, rfl,
    ev_ctrl_some (ev_ctrl_lt hc (by decide)) hL.2.2.2.2.1,
    ev_ctrl_some (ev_ctrl_lt hc (by decide)) hL.2.2.2.2.2.1, rfl,
    ev_ctrl_some (ev_ctrl_lt hc (by decide)) hL.2.2.2.2.2.2.1, rfl, rfl, fun _ _ _ _ => rfl⟩

private theorem ev_inq_sc {h : FullHdr} {scr : List (BitVec 32)} {g_len ctrl_off occ_bkt bkt_off
    tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off
      q_off ht_off ht_sz) :
    inq_off + congInqWords h.cur_vars.toNat ≤ h.scratch_cap.toNat :=
  let t := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  Nat.le_trans t.1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans t.2.1
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans t.2.2.1
      (Nat.le_trans (Nat.le_add_right _ _) t.2.2.2.1)))))

private theorem ev_post_updated {h : FullHdr} {vs : ArrVals} {hp ctrl_off : BitVec 64}
    {g_len occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat} {R : Mem 64 → Prop}
    {m3 : Mem 64} {i1 : Nat} {new_w lit cnt32 head32 : BitVec 32}
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hlay0 : CongCtrlLayout h vs.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off
      q_off ht_off ht_sz)
    (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat) (hcnt_lt : cnt32.toNat < occ_bkt)
    (hi1_ge : inq_off ≤ i1) (hi1_lt : i1 < inq_off + congInqWords h.cur_vars.toNat)
    (hhead_eq : (vs.scratch_buf[ctrl_off.toNat + 4]?.getD 0#32).toNat = head32.toNat)
    (hcnt_eq : (vs.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat = cnt32.toNat)
    (hm3 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf
      (((vs.scratch_buf.set i1 new_w).set
        (q_off + (head32.toNat + cnt32.toNat) % occ_bkt) lit).set
        (ctrl_off.toNat + 5) (cnt32 + 1#32)) ⋆ R) m3) :
    EnqPostPred h vs hp ctrl_off g_len occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz R
      m3 := by
  let i2 := q_off + (head32.toNat + cnt32.toNat) % occ_bkt; let i3 := ctrl_off.toNat + 5
  let scr1 := vs.scratch_buf.set i1 new_w; let scr2 := scr1.set i2 lit
  let scr3 := scr2.set i3 (cnt32 + 1#32)
  have hlt := hlay0.2.1; have hc12 := hlay0.2.2.1
  have hL := hlay0.2.2.2.2.2; have hB := hL.2.2.2.2.2.2.2
  have hocc_pos := hB.1; have hocc_le : occ_bkt ≤ 4194304 := hB.2.1
  have hc_q := hB.2.2.2.2.1; have hq_inq := hB.2.2.2.2.2.1
  have hlen1 : scr1.length = vs.scratch_buf.length := List.length_set
  have hlen2 : scr2.length = vs.scratch_buf.length := by rw [List.length_set, hlen1]
  have hlen3 : scr3.length = vs.scratch_buf.length := by rw [List.length_set, hlen2]
  have hlen3_cap : scr3.length = h.scratch_cap.toNat := hlen3.trans hscr_len
  have hsc3 : ctrl_off.toNat + 12 ≤ scr3.length := hlen3_cap.symm ▸ hc12
  have hslot_lt := Nat.mod_lt (head32.toNat + cnt32.toNat) hocc_pos
  have hi2_len : i2 < scr1.length := hlen1.symm ▸ hscr_len.symm ▸ Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hslot_lt q_off) hq_inq)
    (Nat.le_trans (Nat.le_add_right _ _) (ev_inq_sc hlay0))
  have hi3_len : i3 < scr2.length := hlen2.symm ▸ hscr_len.symm ▸ ev_ctrl_lt hc12 (by decide)
  have hget_other : ∀ idx, idx ≠ i1 → idx ≠ i2 → idx ≠ i3 → scr3[idx]? = vs.scratch_buf[idx]? := by
    intro idx hn1 hn2 hn3; dsimp only [scr3, scr2, scr1]
    rw [List.getElem?_set_ne (Ne.symm hn3), List.getElem?_set_ne (Ne.symm hn2),
      List.getElem?_set_ne (Ne.symm hn1)]
  have hrest : ∀ idx, idx ≠ ctrl_off.toNat + 5 → ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
      ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
      scr3[idx]? = vs.scratch_buf[idx]? := fun idx hn5 hnq hninq =>
    hget_other idx (fun h => hninq (h ▸ ⟨hi1_ge, hi1_lt⟩))
      (fun h => hnq (h ▸ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hslot_lt q_off⟩)) hn5
  have hctrl_pres : ∀ i, i < 12 → i ≠ 5 →
      scr3[ctrl_off.toNat + i]? = vs.scratch_buf[ctrl_off.toNat + i]? := fun i hi hne5 =>
    hrest (ctrl_off.toNat + i) (fun he => hne5 (Nat.add_left_cancel he))
      (fun hq => Nat.not_lt.mpr (Nat.le_trans hc_q hq.1) (Nat.add_lt_add_left hi _))
      (fun hinq => Nat.not_lt.mpr (Nat.le_trans hc_q
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hq_inq hinq.1)))
        (Nat.add_lt_add_left hi _))
  have hcnt_nat : (scr3[ctrl_off.toNat + 5]?.getD 0#32).toNat = cnt32.toNat + 1 := by
    rw [show scr3[ctrl_off.toNat + 5]?.getD 0#32 = cnt32 + 1#32 from by
        dsimp only [scr3]; rw [List.getElem?_set_self hi3_len]; rfl,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hcnt_lt (Nat.lt_of_le_of_lt hocc_le (by decide)))
  have hhead_nat : (scr3[ctrl_off.toNat + 4]?.getD 0#32).toNat = head32.toNat := by
    rw [hctrl_pres 4 (by decide) (by decide)]; exact hhead_eq
  have hlay3 : CongCtrlLayout h scr3 g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz := by
    refine congCtrlLayout_same_tail hlay0 hlen3 (hcnt_nat.symm ▸ hcnt_lt) hctrl_pres ?_
    intro k hk; rw [hcnt_nat] at hk; rw [hhead_nat]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hklt | rfl
    · have hne2 : q_off + (head32.toNat + k) % occ_bkt ≠ i2 := fun he =>
        ev_ring_ne (a := head32.toNat) hklt hcnt_lt (Nat.add_left_cancel he)
      have hne1 : q_off + (head32.toNat + k) % occ_bkt ≠ i1 :=
        Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left (Nat.mod_lt _ hocc_pos) q_off) (Nat.le_trans hq_inq hi1_ge))
      have hne3 : q_off + (head32.toNat + k) % occ_bkt ≠ i3 :=
        Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 5 < 12) _)
          (Nat.le_trans hc_q (Nat.le_add_right _ _)))
      rw [hget_other _ hne1 hne2 hne3, ← hhead_eq]
      exact hB.2.2.2.2.2.2.2.2.2.2.2.2 k (hcnt_eq.symm ▸ hklt)
    · have hi3_ne_i2 : i3 ≠ i2 :=
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 5 < 12) _)
          (Nat.le_trans hc_q (Nat.le_add_right _ _)))
      change (scr3[i2]?.getD 0#32).toNat < 2 * h.cur_vars.toNat; dsimp only [scr3, scr2]
      rw [List.getElem?_set_ne hi3_ne_i2, List.getElem?_set_self hi2_len, Option.getD_some]
      exact hlit_lt
  have hcs : ∀ k (hk : k < 12) (_ : k ≠ 5) {v : BitVec 32},
      vs.scratch_buf[ctrl_off.toNat + k]?.getD 0#32 = v → scr3[ctrl_off.toNat + k]? = some v :=
    fun k hk h5 {_} hv => ev_ctrl_some (ev_ctrl_lt hsc3 hk) (by rw [hctrl_pres k hk h5]; exact hv)
  have hp0 := hctrl_pres 0 (by decide) (by decide); rw [Nat.add_zero] at hp0
  exact ⟨scr3, hlen3_cap, hlay3,
    ⟨ev_ctrl_some (hlen3_cap.symm ▸ hlt) (by rw [hp0]; exact hL.1),
     hcs 1 (by decide) (by decide) hL.2.1, hcs 2 (by decide) (by decide) hL.2.2.1,
     hcs 3 (by decide) (by decide) hL.2.2.2.1, hctrl_pres 4 (by decide) (by decide),
     hcs 6 (by decide) (by decide) hL.2.2.2.2.1, hcs 7 (by decide) (by decide) hL.2.2.2.2.2.1,
     hctrl_pres 8 (by decide) (by decide), hcs 9 (by decide) (by decide) hL.2.2.2.2.2.2.1,
     hctrl_pres 10 (by decide) (by decide), hctrl_pres 11 (by decide) (by decide), hrest⟩, hm3⟩

/-! ## 3. Main WP Proof (`kissat_congruence_enqueue_var_wp`) -/

/-- Canonical FrameCalc WP soundness proof for `kissat_congruence_enqueue_var`. -/
public theorem kissat_congruence_enqueue_var_wp (Γ : Env) :
    ∀ a m Q X, congEnqVarSpec a m Q X →
      Func.wp Γ kissat_congruence_enqueue_var_body a m Q X := by
  rintro ⟨hp, ctrl_off, lit, ⟨⟩⟩ m0 Q X ⟨h, vs, g_len, ht_off, ht_sz, R, hsp⟩
  have hsc_bd : h.scratch_cap.toNat < 2 ^ 28 := hsp.2.1
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hsp.2.2.1 .scratch_buf (by decide)
  have hctx := hsp.2.2.2.1; have hm0 := hsp.2.2.2.2.1; have hQ := hsp.2.2.2.2.2
  rw [ev_arrSet_eq] at hm0
  have hret_same : Q () m0 :=
    hQ vs.scratch_buf m0 hscr_len hctx (fun _ => rfl) (fun _ _ _ _ _ hl => ev_pres_same hscr_len hl)
      (by rw [ev_arrSet_eq]; exact hm0)
  dsimp only [Func.wp, kissat_congruence_enqueue_var_body]
  let v := lit >>> (1 : Nat)
  refine head_wp_lshr_imm rfl rfl <|
    ev_jnz_eq (va := ctrl_off) (vb := 0#64) rfl rfl (fun _ => head_wp_ret rfl hret_same) fun hne0 =>
    ev_ld_hdr (val := h.scratch_cap) (by decide) h.slice_scratch_cap hm0 <|
    ev_jnz_uge (va := ctrl_off) (vb := h.scratch_cap) rfl rfl
      (fun _ => head_wp_ret rfl hret_same) fun hlt_cap =>
    head_wp_zext (va := v) rfl (by decide) <|
    ev_ld_hdr (val := h.cur_vars) (by decide) h.slice_cur_vars hm0 <|
    ev_jnz_uge (va := v.setWidth 64) (vb := h.cur_vars) rfl rfl
      (fun _ => head_wp_ret rfl hret_same) fun hv_lt_z => ?_
  have hv_lt : v.toNat < h.cur_vars.toNat := by rwa [ev_zext32] at hv_lt_z
  have hlit_lt := ev_lit_lt hv_lt; have hvw_lt := ev_vw_lt hv_lt
  rcases hctx with h0c | hcap | ⟨occ_bkt, bkt_off, tail_off, inq_off, q_off, hlay0⟩
  · exact absurd (BitVec.eq_of_toNat_eq h0c) hne0
  · exact absurd hlt_cap (Nat.not_lt.mpr (Nat.le_of_eq hcap.symm))
  have hc12 := hlay0.2.2.1; have hL := hlay0.2.2.2.2.2; have hB := hL.2.2.2.2.2.2.2
  have hocc_pos := hB.1; have hocc_le : occ_bkt ≤ 4194304 := hB.2.1; have hp2 := hB.2.2.1
  have hc : ctrl_off.toNat + 12 ≤ vs.scratch_buf.length := hscr_len.symm ▸ hc12
  have hidx0 : ctrl_off.toNat < vs.scratch_buf.length := hscr_len.symm ▸ hlt_cap
  have hidx2 := ev_ctrl_lt hc (by decide : 2 < 12); have hidx3 := ev_ctrl_lt hc (by decide : 3 < 12)
  have hidx4 := ev_ctrl_lt hc (by decide : 4 < 12); have hidx5 := ev_ctrl_lt hc (by decide : 5 < 12)
  have hc64 : ∀ k < 12, ctrl_off.toNat + k < 2 ^ 64 := fun k hk =>
    Nat.lt_trans (ev_ctrl_lt hc12 hk) (Nat.lt_trans hsc_bd (by decide))
  have h0_val := ev_ctrl_val hidx0 hL.1; have h2_val := ev_ctrl_val hidx2 hL.2.2.1
  have h3_val := ev_ctrl_val hidx3 hL.2.2.2.1; have hinq_sc := ev_inq_sc hlay0
  have hq_sc : q_off + occ_bkt ≤ h.scratch_cap.toNat :=
    Nat.le_trans hB.2.2.2.2.2.1 (Nat.le_trans (Nat.le_add_right _ _) hinq_sc)
  have hinq_lt32 : inq_off < 2 ^ 32 := Nat.lt_trans
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt hinq_sc hsc_bd)) (by decide)
  have hq_lt32 : q_off < 2 ^ 32 := Nat.lt_trans
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt hq_sc hsc_bd)) (by decide)
  have hi1_lt_cap := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hvw_lt inq_off) hinq_sc
  have hi1_len : inq_off + (v >>> (5 : Nat)).toNat < vs.scratch_buf.length :=
    hscr_len.symm ▸ hi1_lt_cap
  have hi1_eq : ((vs.scratch_buf[ctrl_off.toNat + 2]'hidx2).setWidth 64 +
      (v >>> (5 : Nat)).setWidth 64).toNat = inq_off + (v >>> (5 : Nat)).toNat := by
    have h64 : (vs.scratch_buf[ctrl_off.toNat + 2]'hidx2).toNat + (v >>> (5 : Nat)).toNat <
        2 ^ 64 := by
      rw [h2_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinq_lt32]
      exact Nat.lt_trans hi1_lt_cap (Nat.lt_trans hsc_bd (by decide))
    rw [ev_zext_add h64, h2_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinq_lt32]
  have henq_same : EnqPostPred h vs hp ctrl_off g_len occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz R m0 := ⟨vs.scratch_buf, hscr_len, hlay0, ev_pres_same hscr_len hlay0, hm0⟩
  refine ev_ld_hdr (val := h.scratch_buf) (by decide) h.slice_scratch_buf hm0 <|
    ev_ld_scr hm0 rfl hidx0 <|
    ev_ld_scr_add_z rfl rfl hm0 (ev_bv64_add_off (hc64 2 (by decide))) hidx2 <|
    ev_ld_scr_add_z rfl rfl hm0 (ev_bv64_add_off (hc64 3 (by decide))) hidx3 <|
    head_wp_lshr_imm rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_and rfl rfl <| head_wp_shl rfl rfl <|
    wp_join0 (EnqPostPred h vs hp ctrl_off g_len occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz R) ?_ ?_
  · rintro _ m_r ⟨scr', hlen_r, hlay_r, hpres, hm_r⟩
    rw [Blocks.get_here]
    refine head_wp_ret rfl <| hQ scr' m_r hlen_r
      (Or.inr (Or.inr ⟨occ_bkt, bkt_off, tail_off, inq_off, q_off, hlay_r⟩))
      (fun hEq => False.elim <| hEq.elim (fun hz => hne0 (BitVec.eq_of_toNat_eq hz))
        (fun hge => Nat.not_lt.mpr hge hlt_cap)) ?_ (by rw [ev_arrSet_eq]; exact hm_r)
    intro o bo to io qo hlay'
    obtain ⟨ho, hbo, hto, hio, hqo, _, _⟩ := congCtrlLayout_unique hsc_bd hlay' hlay0
    subst ho; subst hbo; subst hto; subst hio; subst hqo; exact hpres
  · intro J_r hJr
    refine ev_ld_scr_add rfl rfl hm0 hi1_eq hi1_len <| head_wp_and rfl rfl <|
      ev_jnz_eq rfl rfl ?_ (fun _ => head_wp_jump rfl rfl (hJr m0 henq_same))
    intro _
    let head32 := vs.scratch_buf[ctrl_off.toNat + 4]'hidx4
    let cnt32 := vs.scratch_buf[ctrl_off.toNat + 5]'hidx5
    refine ev_ld_scr_add rfl rfl hm0 (ev_bv64_add_off (hc64 4 (by decide))) hidx4 <|
      ev_ld_scr_add rfl rfl hm0 (ev_bv64_add_off (hc64 5 (by decide))) hidx5 <|
      wp_join0 (EnqPostPred h vs hp ctrl_off g_len occ_bkt bkt_off tail_off inq_off q_off
        ht_off ht_sz R) ?_ ?_
    · intro _ m_2 hm_2; rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJr m_2 hm_2)
    · intro J_2 hJ2
      refine ev_jnz_ult (va := cnt32) (vb := vs.scratch_buf[ctrl_off.toNat]'hidx0) rfl rfl ?_
        (fun _ => head_wp_jump rfl rfl (hJ2 m0 henq_same))
      intro hcnt_lt_bv
      have hcnt_lt : cnt32.toNat < occ_bkt := by
        dsimp only [cnt32]
        rw [h0_val, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hocc_le (by decide))] at hcnt_lt_bv
        exact hcnt_lt_bv
      let slot := (head32 + cnt32) &&& ((vs.scratch_buf[ctrl_off.toNat]'hidx0) - 1#32)
      have hhead_lt : head32.toNat < occ_bkt := by
        have hh := hB.2.2.2.2.2.2.2.2.2.2.1
        rwa [List.getElem?_eq_getElem hidx4, Option.getD_some] at hh
      have hslot_eq : slot.toNat = (head32.toNat + cnt32.toNat) % occ_bkt := by
        dsimp only [slot]
        rw [h0_val, cong_and_sub1_u32_eq_mod hp2, BitVec.toNat_add,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add hhead_lt hcnt_lt)
            (Nat.le_trans (Nat.add_le_add hocc_le hocc_le) (by decide)))]
      have hslot_lt : slot.toNat < occ_bkt := hslot_eq.symm ▸ Nat.mod_lt _ hocc_pos
      have hi2_base : q_off + (head32.toNat + cnt32.toNat) % occ_bkt < vs.scratch_buf.length :=
        hscr_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ hocc_pos) q_off) hq_sc
      have hi2_eq : ((vs.scratch_buf[ctrl_off.toNat + 3]'hidx3).setWidth 64 +
          slot.setWidth 64).toNat = q_off + (head32.toNat + cnt32.toNat) % occ_bkt := by
        have h64 : (vs.scratch_buf[ctrl_off.toNat + 3]'hidx3).toNat + slot.toNat < 2 ^ 64 := by
          rw [h3_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt32]
          exact Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hslot_lt q_off) hq_sc)
            (Nat.lt_trans hsc_bd (by decide))
        rw [ev_zext_add h64, h3_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt32, hslot_eq]
      exact ev_commit_stores hm0 hi1_eq hi1_len hi2_eq hi2_base
        (ev_bv64_add_off (hc64 5 (by decide))) hidx5 fun m3 hm3 =>
        hJ2 m3 <| ev_post_updated hscr_len hlay0 hlit_lt hcnt_lt (Nat.le_add_right _ _)
          (Nat.add_lt_add_left hvw_lt _)
          (by rw [List.getElem?_eq_getElem hidx4, Option.getD_some])
          (by rw [List.getElem?_eq_getElem hidx5, Option.getD_some]) hm3

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
