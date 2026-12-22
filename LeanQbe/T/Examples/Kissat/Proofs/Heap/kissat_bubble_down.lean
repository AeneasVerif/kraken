/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Src.Heap
import LeanQbe.T.Examples.Kissat.Proofs.Heap.Basic
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
/-! # WP Soundness Proof for `kissat_bubble_down` (`Proofs.Heap.kissat_bubble_down`) -/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Kissat.Proofs.Heap
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Heap LeanQbe.T.Examples.Kissat.Src.Heap
private theorem bd_sw64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem bd_a32 (b : BitVec 64) (x : BitVec 32) (c : Nat) :
    b + x.setWidth 64 * BitVec.ofNat 64 c = b + BitVec.ofNat 64 (c * x.toNat) := by
  have h : BitVec.ofNat 64 x.toNat = x.setWidth 64 := BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, bd_sw64, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
  congr 1; rw [BitVec.ofNat_mul, h, BitVec.mul_comm]
private def bdA32 (b : BitVec 64) (x : BitVec 32) (c : BitVec 64) (k : Val i64 → Expr Val Cont [])
    : Expr Val Cont [] := .let_ (Op.mk (.zext 32 64) (.var x, ())) fun q0 => .let_ (Op.mk (.mul i64)
  (.var q0.1, .imm c, ())) fun q1 => .let_ (Op.mk (.add i64) (.var b, .var q1.1, ())) fun q => k q.1
section Comb
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64} {R : Mem 64 → Prop}
variable {p : BitVec 64} {h : FullHdr} {hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
private theorem bd_jnz {o n} {a b : Arg Val (.bits n)} {e₁ e₂}
    (h1 : o.evalBits a.val b.val = true → wp Γ Q X e₁ m) (h2 : o.evalBits a.val b.val = false →
    wp Γ Q X e₂ m) : wp Γ Q X (.let_ (Op.mk (.cmp o (.bits n) .bool rfl) (a, b, ())) fun c => .jnz
      (.var c.1) e₁ e₂) m := head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl h1 h2
private theorem bd_ld_hdr {val : BitVec 64} {off k} (hsl : (h.toBytes.drop off).take 8 = Int.toBytes
    8 val.toInt) (ho : off + 8 ≤ 1152) (hm : (HeapMem p h hp ps sc ⋆ R) m) (hk : wp Γ Q X (k val) m)
    : wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (BitVec.ofNat 64 off), ()))
      fun q => .load i64 (.var q.1) k) m := head_wp_add rfl rfl <| by
  have hl := FullHdr.toBytes_length h; have hsp := bytes_slice p h.toBytes off 8 (hl.symm ▸ ho)
    (hl.symm ▸ (by decide)); rw [hsl] at hsp; simp only [HeapMem, sep_assoc] at hm
  change (bytes p h.toBytes ⋆ _) m at hm; rw [hsp, sep_assoc] at hm; exact wp_load_cell64 hm hk
private theorem bd_ld_hp {x : BitVec 64} {k} (hlt : x.toNat < hp.length) (hm : (HeapMem p h hp ps sc
    ⋆ R) m) (hk : wp Γ Q X (k (hp[x.toNat]'hlt)) m) : wp Γ Q X (.let_ (Op.mk (.mul i64) (.var x,
    .imm 4, ())) fun q1 => .let_ (Op.mk (.add i64) (.var h.heap, .var q1.1, ())) fun q2 => .load i32
      (.var q2.1) k) m := head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_load_array (t := i32)
  (by decide) (by show h.heap + x * 4#64 = h.heap + BitVec.ofNat 64 (4 * x.toNat); congr 1
                  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm])
  hlt (by unfold HeapMem at hm; rw [sep_comm (Eq (h.At p))] at hm; simp only [sep_assoc] at hm
          exact hm) hk
private theorem bd_ld_sc {x : BitVec 32} {k} (hlt : x.toNat < sc.length)
    (hm : (HeapMem p h hp ps sc ⋆ R) m) (hk : wp Γ Q X (k (sc[x.toNat]'hlt)) m) : wp Γ Q X
    (bdA32 h.score x 8 fun q => .load i64 (.var q) k) m := head_wp_zext rfl (by decide) <|
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_load_array64 (bd_a32 h.score x 8) hlt (by
    unfold HeapMem at hm; rw [sep_comm _ (array64 h.score sc), sep_assoc] at hm; exact hm) hk
private theorem bd_st_pair {i w : BitVec 32} {k} (hi : i.toNat < hp.length)
    (hw : w.toNat < ps.length) (hm : (HeapMem p h hp ps sc ⋆ R) m) (hk : ∀ m', (HeapMem p h
    (hp.set i.toNat w) (ps.set w.toNat i) sc ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (bdA32 h.heap i 4
    fun q => .store (t := i32) (.var w) (.var q) (bdA32 h.pos w 4 fun r => .store (t := i32)
    (.var i) (.var r) k)) m := head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
  head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide) (bd_a32 h.heap i 4) hi (by
    unfold HeapMem at hm; rw [sep_comm (Eq (h.At p))] at hm; simp only [sep_assoc] at hm; exact hm)
    fun _ hm1 => head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wp_store_array (t := i32) (by decide) (bd_a32 h.pos w 4) hw (by
        rw [← sep_assoc, sep_comm _ (Eq (h.At p)), ← sep_assoc,
          sep_comm _ (array (t := i32) h.pos ps), sep_assoc] at hm1; exact hm1) fun m2 hm2 =>
        hk m2 (by unfold HeapMem; rw [← sep_assoc, sep_comm (array (t := i32) h.pos _)] at hm2
                  simp only [sep_assoc] at hm2 ⊢; exact hm2)
end Comb
/-- Soundness proof for `kissat_bubble_down` against `bubbleDownSpec`. -/
public theorem kissat_bubble_down_wp (Γ : Env) :
    ∀ xs m Q X, bubbleDownSpec xs m Q X → Func.wp Γ kissat_bubble_down_body xs m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨h, hp, ps, sc, R, ⟨hcv_lt, hhp_len, hps_len, hsc_len⟩, hm, hQ⟩
  dsimp only [Func.wp, kissat_bubble_down_body, Prod.fst, Prod.snd]
  have ret0 : wp Γ Q X (.ret ()) m := head_wp_ret rfl (hQ hp ps m rfl rfl hm)
  refine bd_ld_hdr h.slice_cur_vars (by decide) hm <| head_wp_zext rfl (by decide) <|
    bd_jnz (fun _ => ret0) fun hv_ge => ?_
  have hv_lt := bd_sw64 v ▸ Nat.lt_of_not_le (of_decide_eq_false hv_ge)
  have hv_ps := Nat.lt_of_lt_of_le hv_lt hps_len
  refine bd_ld_hdr h.slice_heap (by decide) hm <| bd_ld_hdr h.slice_pos (by decide) hm <|
    bd_ld_hdr h.slice_score (by decide) hm <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide) (bd_a32 h.pos v 4) hv_ps (by
      unfold HeapMem at hm; rw [sep_comm _ (array (t := i32) h.pos ps), sep_assoc, sep_assoc] at hm
      exact hm) <| bd_ld_hdr h.slice_heap_len (by decide) hm <| head_wp_zext rfl (by decide) <|
    bd_jnz (fun _ => ret0) fun hp0_ge => bd_jnz (fun _ => ret0) fun hhl_gt => ?_
  have hp0_lt := bd_sw64 (ps[v.toNat]'hv_ps) ▸ Nat.lt_of_not_le (of_decide_eq_false hp0_ge)
  have hhl_le := Nat.le_of_not_lt (of_decide_eq_false hhl_gt)
  have hhl_hp := Nat.le_trans hhl_le hhp_len
  refine head_wp_zext rfl (by decide) <| bd_ld_hp (bd_sw64 (ps[v.toNat]'hv_ps) ▸
    Nat.lt_of_lt_of_le hp0_lt hhl_hp) hm <| bd_jnz (fun _ => ret0) fun _ =>
    bd_ld_sc (Nat.lt_of_lt_of_le hv_lt hsc_len) hm ?_
  let Inv (s : BitVec 32 × List (BitVec 32) × List (BitVec 32)) m' := s.1.toNat < h.heap_len.toNat ∧
    s.2.1.length = hp.length ∧ s.2.2.length = ps.length ∧ (HeapMem p h s.2.1 s.2.2 sc ⋆ R) m'
  refine wp_while_break_state (fun s => (s.1, ())) Inv (fun s => (s.1, ())) (fun s =>
    h.heap_len.toNat - s.1.toNat) Inv ?_ ?_ fun _ _ _ hL => head_wp_jump rfl rfl (hL ⟨ps[v.toNat]'
      hv_ps, hp, ps⟩ m ⟨hp0_lt, rfl, rfl, hm⟩)
  · rintro _ ⟨i, hp', ps'⟩ m' ⟨hi_lt, hhp', hps', hm'⟩; dsimp only; rw [Blocks.get_here]
    exact bd_st_pair (hhp'.symm ▸ Nat.lt_of_lt_of_le hi_lt hhl_hp) (hps'.symm ▸ hv_ps) hm' fun _
      h => head_wp_ret rfl (hQ _ _ _ (hhp' ▸ List.length_set) (hps' ▸ List.length_set) h)
  · rintro B L ⟨i, hp', ps'⟩ m' hB hL ⟨hi_lt, hhp', hps', hm'⟩; dsimp only; rw [Blocks.get_here]
    have hpLt {k} (hk : k < h.heap_len.toNat) := hhp'.symm ▸ Nat.lt_of_lt_of_le hk hhl_hp
    have hBm := hB ⟨i, hp', ps'⟩ m' ⟨hi_lt, hhp', hps', hm'⟩
    let cp := i.setWidth 64 <<< (1 : Nat) + 1#64; let sp := cp + 1#64
    refine head_wp_jnz rfl (fun _ => head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
      head_wp_shl_imm (c := 1) rfl (by decide) <| head_wp_add rfl rfl <|
      bd_jnz (fun _ => head_wp_jump rfl rfl hBm) fun hcp_ge => ?_) (fun h => absurd h (by decide))
    have hcp_lt : cp.toNat < h.heap_len.toNat := Nat.lt_of_not_le (of_decide_eq_false hcp_ge)
    refine bd_ld_hp (hpLt hcp_lt) hm' <| head_wp_zext rfl (by decide) <| bd_jnz (fun _ =>
      head_wp_jump rfl rfl hBm) fun hcv_ge => ?_
    let cv0 := hp'[cp.toNat]'(hpLt hcp_lt)
    have hcv0 := bd_sw64 cv0 ▸ Nat.lt_of_not_le (of_decide_eq_false hcv_ge)
    refine bd_ld_sc (Nat.lt_of_lt_of_le hcv0 hsc_len) hm' <| head_wp_add rfl rfl ?_
    let Inv2 (s : BitVec 64 × BitVec 32 × BitVec 64) m2 := i.toNat < s.1.toNat ∧
      s.1.toNat < h.heap_len.toNat ∧ s.2.1.toNat < h.cur_vars.toNat ∧ m2 = m'
    let f2 (s : _ × _ × _) : Tup Val [i64, i32, i64] := (s.1, s.2.1, s.2.2, ())
    refine wp_join_state f2 Inv2 ?_ ?_
    · rintro _ ⟨cp', cv', _⟩ m2 ⟨hgt, hlt, hcv', hm2⟩; subst hm2; dsimp only; rw [Blocks.get_here]
      have hc := bv64_setWidth32_toNat_of_lt (Nat.lt_trans (Nat.lt_of_lt_of_le hlt hhl_le) hcv_lt)
      exact bd_jnz (fun _ => head_wp_jump rfl rfl hBm) fun _ => bd_st_pair (hpLt hi_lt) (hps'.symm ▸
        Nat.lt_of_lt_of_le hcv' hps_len) hm' fun m3 hm3 => head_wp_trunc rfl (by decide) <|
        head_wp_jump rfl rfl (hL (cp'.setWidth 32, hp'.set i.toNat cv', ps'.set cv'.toNat i) m3
          (Nat.sub_lt_sub_left hi_lt (hc ▸ hgt))
          ⟨hc.symm ▸ hlt, hhp' ▸ List.length_set, hps' ▸ List.length_set, hm3⟩)
    · intro J hJ
      have h0 : Inv2 (cp, cv0, sc[cv0.toNat]'(Nat.lt_of_lt_of_le hcv0 hsc_len)) m' :=
        ⟨bv64_shl1_add1_toNat i ▸ Nat.lt_succ_of_le (Nat.le_mul_of_pos_left i.toNat (by decide)),
         hcp_lt, hcv0, rfl⟩
      refine bd_jnz (fun hsp_u => ?_) (fun _ => head_wp_jump rfl rfl (hJ _ m' h0))
      have hsp : sp.toNat < h.heap_len.toNat := of_decide_eq_true hsp_u
      refine bd_ld_hp (hpLt hsp) hm' <| wp_join_state f2 Inv2 (fun _ s m2 hs => by
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ s m2 hs)) fun J1 hJ1 => head_wp_zext
        rfl (by decide) <| bd_jnz (fun hsv_u => ?_) fun _ => head_wp_jump rfl rfl (hJ1 _ m' h0)
      have hsv_lt := bd_sw64 (hp'[sp.toNat]'(hpLt hsp)) ▸ of_decide_eq_true hsv_u
      exact bd_ld_sc (Nat.lt_of_lt_of_le hsv_lt hsc_len) hm' <| wp_join_state f2 Inv2 (fun _ s m2 hs
        => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ1 s m2 hs)) fun J2 hJ2 => bd_jnz
        (fun _ => head_wp_jump rfl rfl (hJ2 (_, _, _) m' ⟨bv64_shl1_add2_toNat i ▸
          Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_mul_of_pos_left i.toNat (by decide))), hsp,
          hsv_lt, rfl⟩)) fun _ => head_wp_jump rfl rfl (hJ2 _ m' h0)
end LeanQbe.T.Examples.Kissat.Proofs.Heap
