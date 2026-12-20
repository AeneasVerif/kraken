/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-! # WP Soundness Proof for `kissat_find_and_gate` (`Proofs.Gates.kissat_find_and_gate`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates

/-! ## 1. Pure `Nat`/`BitVec`, `GMem` Separation, & `FC.Head` Micro-Kit -/

private theorem ag_z64_eq (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    have hx : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]
private theorem ag_addr4_64 (b : BitVec 64) {idx : BitVec 64} {i : Nat} (hi : idx.toNat = i) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * i) := by
  subst hi; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
    Nat.mul_comm]; rfl
private theorem ag_addr4 (b : BitVec 64) {x : BitVec 32} {i : Nat} (hi : x.toNat = i) :
    b + x.setWidth 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * i) :=
  ag_addr4_64 b ((zext32_toNat x).trans hi)
private theorem ag_addr1 (b : BitVec 64) {x : BitVec 32} {i : Nat} (hi : x.toNat = i) :
    b + x.setWidth 64 = b + BitVec.ofNat 64 (i8.bytes * i) := by
  subst hi; congr 1; rw [← ag_z64_eq]; exact congrArg (BitVec.ofNat 64) (Nat.one_mul _).symm
private theorem ag_add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem ag_add1_lt {a b : BitVec 32} (h : a.toNat < b.toNat) :
    (a + 1#32).toNat = a.toNat + 1 :=
  ag_add32 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) b.isLt)
private theorem ag_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem ag_u32_add2 (x : BitVec 32) : (x.setWidth 64 + 2#64).toNat = x.toNat + 2 := by
  rw [ag_add64 (zext32_toNat x ▸ Nat.lt_trans (Nat.add_lt_add_right x.isLt 2) (by decide)),
    zext32_toNat]; rfl
private theorem ag_u32_add3_add (x y : BitVec 32) :
    (x.setWidth 64 + 3#64 + y.setWidth 64).toNat = x.toNat + 3 + y.toNat := by
  have h1 : (x.setWidth 64 + 3#64).toNat = x.toNat + 3 := by
    rw [ag_add64 (zext32_toNat x ▸ Nat.lt_trans (Nat.add_lt_add_right x.isLt 3) (by decide)),
      zext32_toNat]; rfl
  rw [ag_add64 (by
    rw [h1, zext32_toNat]
    exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right x.isLt 3) y.isLt) (by decide)),
    h1, zext32_toNat]
private theorem ag_mul2_u32 (x : BitVec 32) : (2#64 * x.setWidth 64).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_mul, zext32_toNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt (by decide)) (by decide))]
private theorem ag_trunc32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
private theorem ag_u8_eq0 {b : BitVec 8}
    (h : (b.setWidth 32 != ((0#32).setWidth 8).setWidth 32) = false) : b = 0#8 := by
  have h1 := bne_eq_false_iff_eq.mp h; apply BitVec.eq_of_toNat_eq
  have h2 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))] at h2; exact h2
private theorem ag_off_bd {off n : BitVec 32} (ho : off = 0#32 ∨ off = 2001#32)
    (hn : n.toNat ≤ 2001) : off.toNat + n.toNat ≤ 4002 := by
  rcases ho with rfl | rfl
  · rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.zero_add]; exact Nat.le_trans hn (by decide)
  · exact Nat.add_le_add_left hn 2001
private theorem ag_hdrRel_fields {h h' : FullHdr} (hr : GatesBveHdrRel h h') :
    h.CfgEq h' ∧ h'.cur_vars = h.cur_vars ∧ h'.max_vars = h.max_vars ∧
    h'.arena_cap = h.arena_cap ∧ h'.scratch_cap = h.scratch_cap ∧
    h'.wlen = h.wlen ∧ h'.arena = h.arena ∧ h'.values = h.values ∧
    h'.lit_mark = h.lit_mark ∧ h'.scratch_buf = h.scratch_buf := by
  rcases hr with ⟨_, _, _, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem ag_lm_set0 {lm : List (BitVec 8)} {idx : Nat} {P : Nat → Prop}
    (hprev : ∀ y < lm.length, lm[y]?.getD 0#8 ≠ 0#8 → P y) :
    ∀ y < (lm.set idx 0#8).length, (lm.set idx 0#8)[y]?.getD 0#8 ≠ 0#8 → P y := by
  intro y hy hnz; rw [List.length_set] at hy
  by_cases heq : y = idx
  · subst heq; rw [List.getElem?_set_self hy, Option.getD_some] at hnz; exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm heq)] at hnz; exact hprev y hy hnz
private theorem ag_gateEntry_bin_lt {ar : List (BitVec 32)} {nv : Nat} {w : BitVec 32}
    (hent : GateEntryOk ar nv w) (hbin : (w &&& 0x80000000#32) ≠ 0#32) :
    (w &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
  unfold GateEntryOk at hent; rwa [ite_eq_left hbin] at hent
private theorem ag_scrFrame_win_elim {scr0 scr1 scr2 : List (BitVec 32)}
    (h01 : ScrFrame scr0 scr1 4133 4134) (h12 : ScrFrame scr1 scr2 4002 4132) :
    scr2.length = scr0.length ∧
    ∀ i < scr0.length, (i < 4002 ∨ (4132 ≤ i ∧ i ≠ 4133)) → scr2[i]? = scr0[i]? := by
  refine ⟨h12.1.trans h01.1, fun i hi hor => ?_⟩
  have h12' : i < 4002 ∨ 4132 ≤ i := hor.elim Or.inl fun h => Or.inr h.1
  have h01' : i < 4133 ∨ 4134 ≤ i := hor.elim (fun h => Or.inl (Nat.lt_trans h (by decide)))
    fun ⟨_, hne⟩ => (Nat.lt_or_ge i 4133).elim Or.inl fun hge =>
      Or.inr (Nat.lt_of_le_of_ne hge hne.symm)
  exact (h12.2 i (h01.1 ▸ hi) h12').trans (h01.2 i hi h01')
private theorem ag_scrFrame_4133_trans {scr0 scr1 scr2 : List (BitVec 32)}
    (h01 : ScrFrame scr0 scr1 4133 4134) (hlen2 : scr2.length = scr1.length)
    (h12 : ∀ k < scr1.length, k ≠ 4133 → scr2[k]? = scr1[k]?) :
    ScrFrame scr0 scr2 4133 4134 :=
  ⟨hlen2.trans h01.1, fun k hk hor =>
    (h12 k (h01.1 ▸ hk) (hor.elim Nat.ne_of_lt fun h =>
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h))).trans (h01.2 k hk hor)⟩
private theorem ag_lens_elim {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h bveGateM8Arrs vs) : ArrLensOk h bveElimClauseArrs vs :=
  fun a ha => hlen a (List.mem_cons_of_mem _ ha)
private theorem ag_lens_upd {h : FullHdr} {vs : ArrVals} {lm : List (BitVec 8)}
    {scr : List (BitVec 32)} (hlen : ArrLensOk h bveElimClauseArrs vs)
    (hlm : lm.length = 2 * h.max_vars.toNat) (hscr : scr.length = h.scratch_cap.toNat) :
    ArrLensOk h bveGateM8Arrs { vs with lit_mark := lm, scratch_buf := scr } := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha; · exact hlm
  rcases List.mem_cons.mp ha with rfl | ha; · exact hlen .values (by decide)
  rcases List.mem_cons.mp ha with rfl | ha; · exact hlen .flags (by decide)
  rcases List.mem_cons.mp ha with rfl | ha; · exact hlen .arena (by decide)
  rcases List.mem_cons.mp ha with rfl | ha; · exact hlen .watch_vec (by decide)
  rcases List.mem_cons.mp ha with rfl | ha; · exact hlen .watch_stk (by decide)
  rcases List.mem_cons.mp ha with rfl | ha; · exact hlen .q_stamp (by decide)
  rcases List.mem_cons.mp ha with rfl | ha; · exact hlen .score (by decide)
  rcases List.mem_cons.mp ha with rfl | ha; · exact hlen .work_stk1 (by decide)
  rcases List.mem_cons.mp ha with rfl | ha; · exact hlen .sim_sig (by decide)
  rcases List.mem_cons.mp ha with rfl | ha; · exact hscr
  cases ha

private def GMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (lm : List (BitVec 8)) (scr : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆
    (array (t := i8) h.lit_mark lm ⋆ (array (t := i8) h.values vs.values ⋆
      (array (t := i32) h.flags vs.flags ⋆ (array (t := i32) h.arena vs.arena ⋆
        (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
          (array (t := i32) h.q_stamp vs.q_stamp ⋆ (array64 h.score vs.score ⋆
            (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ (array64 h.sim_sig vs.sim_sig ⋆
              (array (t := i32) h.scratch_buf scr ⋆ emp))))))))))) ⋆ R) m

private theorem gmem_to_elim {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : GMem hp h vs lm vs.scratch_buf R m) :
    (Eq (h.At hp) ⋆ ArrSet h bveElimClauseArrs vs ⋆ (array (t := i8) h.lit_mark lm ⋆ R)) m := by
  change ((Eq (h.At hp) ⋆ (array (t := i8) h.lit_mark lm ⋆ ArrSet h bveElimClauseArrs vs)) ⋆ R) m
    at hm
  rw [sep_comm (array (t := i8) h.lit_mark lm), ← sep_assoc, sep_assoc _ (array _ _)] at hm
  exact hm
private theorem gmem_of_elim {hp : BitVec 64} {h h' : FullHdr} {vs' : ArrVals}
    {lm : List (BitVec 8)} {R : Mem 64 → Prop} {m' : Mem 64} (hlm_ptr : h'.lit_mark = h.lit_mark)
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' bveElimClauseArrs vs' ⋆
      (array (t := i8) h.lit_mark lm ⋆ R)) m') :
    GMem hp h' vs' lm vs'.scratch_buf R m' := by
  change ((Eq (h'.At hp) ⋆ (array (t := i8) h'.lit_mark lm ⋆
    ArrSet h' bveElimClauseArrs vs')) ⋆ R) m'
  rw [hlm_ptr, sep_comm (array (t := i8) h.lit_mark lm), ← sep_assoc, sep_assoc _ (array _ _)]
  exact hm

private theorem ag_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)
private theorem ag_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  ag_ld_l (sep_comm P Q ▸ h) hl
private theorem ag_ld_r4 {A B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m)
    (hl : ∀ {m1}, E m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  ag_ld_r h fun h => ag_ld_r h fun h => ag_ld_r h fun h => ag_ld_r h hl
private theorem ag_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let ⟨hok, hp'⟩ := hs hp
  ⟨storeOk_frame hm hok, sep_eq_subst hp' (storeMem_frame hm hok v)⟩
private theorem ag_st_r {P Q Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  let ⟨hok, h'⟩ := ag_st_l (sep_comm P Q ▸ h) hs; ⟨hok, sep_comm Q' P ▸ h'⟩
private theorem ag_st_r4 {A B C D E E' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m)
    (hs : ∀ {m1}, E m1 → storeOk m1 t a ∧ E' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ (B ⋆ (C ⋆ (D ⋆ E')))) (storeMem m t a v) :=
  ag_st_r h fun h => ag_st_r h fun h => ag_st_r h fun h => ag_st_r h hs

private theorem gmem_ld_lm {hp h vs lm scr R m} {i : Nat} (hi : i < lm.length)
    (hm : GMem hp h vs lm scr R m) :
    loadVal m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) = some (lm[i]'hi) :=
  ag_ld_l hm fun h => ag_ld_r h fun h => loadVal_array (by decide) hi h
private theorem gmem_st_lm {hp h vs lm scr R m} {i : Nat} (v : BitVec 8) (hi : i < lm.length)
    (hm : GMem hp h vs lm scr R m) :
    storeOk m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) ∧
    GMem hp h vs (lm.set i v) scr R
      (storeMem m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) v) :=
  ag_st_l hm fun h => ag_st_r h fun h => store_array (t := i8) v (by decide) hi h
private theorem gmem_ld_vals {hp h vs lm scr R m} {i : Nat} (hi : i < vs.values.length)
    (hm : GMem hp h vs lm scr R m) :
    loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some (vs.values[i]'hi) :=
  ag_ld_l hm fun h => ag_ld_r h fun h => ag_ld_r h fun h => loadVal_array (by decide) hi h
private theorem gmem_ld_ar {hp h vs lm scr R m} {i : Nat} (hi : i < vs.arena.length)
    (hm : GMem hp h vs lm scr R m) :
    loadVal m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.arena[i]'hi) :=
  ag_ld_l hm fun h => ag_ld_r4 h fun h => loadVal_array (by decide) hi h
private theorem gmem_ld_scr {hp h vs lm scr R m} {i : Nat} (hi : i < scr.length)
    (hm : GMem hp h vs lm scr R m) :
    loadVal m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) = some (scr[i]'hi) :=
  ag_ld_l hm fun h => ag_ld_r4 h fun h => ag_ld_r4 h fun h => ag_ld_r h fun h =>
    ag_ld_r h fun h => ag_ld_r h fun h => loadVal_array (by decide) hi h
private theorem gmem_st_scr {hp h vs lm scr R m} {i : Nat} (v : BitVec 32) (hi : i < scr.length)
    (hm : GMem hp h vs lm scr R m) :
    storeOk m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) ∧
    GMem hp h vs lm (scr.set i v) R
      (storeMem m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  ag_st_l hm fun h => ag_st_r4 h fun h => ag_st_r4 h fun h => ag_st_r h fun h =>
    ag_st_r h fun h => ag_st_r h fun h => store_array (t := i32) v (by decide) hi h

section HeadComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem ag_and {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va &&& vb, ())) m) :
    wp Γ Q X (.let_ ⟨.and (.bits n), (.var va, .imm vb, ())⟩ k) m := head_wp_and rfl rfl h
private theorem ag_add_vv {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va + vb, ())) m) :
    wp Γ Q X (.let_ ⟨.add (.bits n), (.var va, .var vb, ())⟩ k) m := head_wp_add rfl rfl h
private theorem ag_add_vi {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va + vb, ())) m) :
    wp Γ Q X (.let_ ⟨.add (.bits n), (.var va, .imm vb, ())⟩ k) m := head_wp_add rfl rfl h
private theorem ag_xor {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va ^^^ vb, ())) m) :
    wp Γ Q X (.let_ ⟨.xor (.bits n), (.var va, .imm vb, ())⟩ k) m := head_wp_xor rfl rfl h
private theorem ag_or_vv {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va ||| vb, ())) m) :
    wp Γ Q X (.let_ ⟨.or (.bits n), (.var va, .var vb, ())⟩ k) m := head_wp_or rfl rfl h
private theorem ag_mul_iv {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va * vb, ())) m) :
    wp Γ Q X (.let_ ⟨.mul (.bits n), (.imm va, .var vb, ())⟩ k) m := head_wp_mul rfl rfl h
private theorem ag_mul_vi {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va * vb, ())) m) :
    wp Γ Q X (.let_ ⟨.mul (.bits n), (.var va, .imm vb, ())⟩ k) m := head_wp_mul rfl rfl h
private theorem ag_lshr5 {va : BitVec 32} {k : K1 rs i32}
    (h : wp Γ Q X (k (va >>> (5 : Nat), ())) m) :
    wp Γ Q X (.let_ ⟨.lshr i32, (.var va, .imm 5, ())⟩ k) m := head_wp_lshr_imm rfl rfl h
private theorem ag_shl_iv {va vb : BitVec 32} {k : K1 rs i32}
    (h : wp Γ Q X (k (va <<< (vb.toNat % 32), ())) m) :
    wp Γ Q X (.let_ ⟨.shl i32, (.imm va, .var vb, ())⟩ k) m := head_wp_shl rfl rfl h
private theorem ag_zext {va : BitVec 32} {k : K1 rs i64}
    (h : wp Γ Q X (k (va.setWidth 64, ())) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var va, ())⟩ k) m := head_wp_zext rfl (by decide) h
private theorem ag_trunc {va : BitVec 64} {k : K1 rs i32}
    (h : wp Γ Q X (k (va.setWidth 32, ())) m) :
    wp Γ Q X (.let_ ⟨.trunc 64 32, (.var va, ())⟩ k) m := head_wp_trunc rfl (by decide) h
private theorem ag_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact ⟨val, loadVal_cell64 hm1, hk⟩)
private theorem ag_wp_ld32 {base : BitVec 64} {idx : Arg Val i32} {i : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hi : idx.val.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 => .load i32 (.var p3.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load (ag_addr4 base hi) hl hk
private theorem ag_wp_ld32_add2 {base : BitVec 64} {x : BitVec 32} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * (x.toNat + 2))) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var x, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var p1.1, .imm 2, ())⟩ fun p2 =>
      .let_ ⟨.mul i64, (.var p2.1, .imm 4, ())⟩ fun p3 =>
      .let_ ⟨.add i64, (.var base, .var p3.1, ())⟩ fun p4 => .load i32 (.var p4.1) k) m :=
  ag_zext <| ag_add_vi <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load (ag_addr4_64 base (ag_u32_add2 x)) hl hk
private theorem ag_wp_ld32_add3k {base : BitVec 64} {x y : BitVec 32} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * (x.toNat + 3 + y.toNat))) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var x, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var p1.1, .imm 3, ())⟩ fun p2 =>
      .let_ ⟨.zext 32 64, (.var y, ())⟩ fun p3 =>
      .let_ ⟨.add i64, (.var p2.1, .var p3.1, ())⟩ fun p4 =>
      .let_ ⟨.mul i64, (.var p4.1, .imm 4, ())⟩ fun p5 =>
      .let_ ⟨.add i64, (.var base, .var p5.1, ())⟩ fun p6 => .load i32 (.var p6.1) k) m :=
  ag_zext <| ag_add_vi <| ag_zext <| ag_add_vv <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load (ag_addr4_64 base (ag_u32_add3_add x y)) hl hk
private theorem ag_wp_st32 {base : BitVec 64} {idx val : Arg Val i32} {i : Nat} {vv : BitVec 32}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) vv))
    (hi : idx.val.toNat = i) (hv : val.val = vv) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 =>
      .store (t := i32) val (.var p3.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ⟨ag_addr4 base hi ▸ hs.1, hk _ (hv ▸ ag_addr4 base hi ▸ hs.2)⟩
private theorem ag_wp_ld8 {base : BitVec 64} {idx : BitVec 32} {i : Nat} {v : BitVec 8}
    {k : Val i8 → Expr Val Cont rs}
    (hl : loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) = some v)
    (hi : idx.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 => .load i8 (.var p2.1) k) m :=
  ag_zext <| ag_add_vv <| head_wp_load (ag_addr1 base hi) hl hk
private theorem ag_wp_st8 {base : BitVec 64} {idx c : BitVec 32} {i : Nat} {vv : BitVec 8}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) ∧
      P (storeMem m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) vv))
    (hi : idx.toNat = i) (hv : c.setWidth 8 = vv) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 =>
      .let_ ⟨.trunc 32 8, (.imm c, ())⟩ fun p3 => .store (t := i8) (.var p3.1) (.var p2.1) k) m :=
  ag_zext <| ag_add_vv <| head_wp_trunc rfl (by decide) <|
    ⟨ag_addr1 base hi ▸ hs.1, hk _ (hv ▸ ag_addr1 base hi ▸ hs.2)⟩
private theorem ag_jnz_ult {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (.var va, .var vb, ())⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ag_jnz_ult_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (.var va, .imm vb, ())⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ag_jnz_ule {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ule (.bits n) .bool rfl, (.var va, .var vb, ())⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem ag_jnz_uge {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .uge (.bits n) .bool rfl, (.var va, .var vb, ())⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem ag_jnz_ne_v {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (.var va, .var vb, ())⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem ag_jnz_ne {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (.var va, .imm vb, ())⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem ag_jnz_eq {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (.var va, .imm vb, ())⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem ag_s8_jnz {o : CmpOp} {b : BitVec 8} {e₁ e₂ : Expr Val Cont rs}
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p1 =>
      .let_ ⟨.sext 8 32, (.var b, ())⟩ fun p2 =>
      .let_ ⟨.sext 8 32, (.var p1.1, ())⟩ fun p3 =>
      .let_ ⟨.cmp o i32 .bool rfl, (.var p2.1, .var p3.1, ())⟩ fun p4 =>
      .jnz (.var p4.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl (fun _ => hT) (fun _ => hF)
private theorem ag_u8_jnz {o : CmpOp} {b : BitVec 8} {e₁ e₂ : Expr Val Cont rs}
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p1 =>
      .let_ ⟨.zext 8 32, (.var b, ())⟩ fun p2 =>
      .let_ ⟨.zext 8 32, (.var p1.1, ())⟩ fun p3 =>
      .let_ ⟨.cmp o i32 .bool rfl, (.var p2.1, .var p3.1, ())⟩ fun p4 =>
      .jnz (.var p4.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl (fun _ => hT) (fun _ => hF)
private theorem ag_u8_jnz_ne0 {b : BitVec 8} {e₁ e₂ : Expr Val Cont rs}
    (hT : wp Γ Q X e₁ m) (hF : b = 0#8 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p1 =>
      .let_ ⟨.zext 8 32, (.var b, ())⟩ fun p2 =>
      .let_ ⟨.zext 8 32, (.var p1.1, ())⟩ fun p3 =>
      .let_ ⟨.cmp .ne i32 .bool rfl, (.var p2.1, .var p3.1, ())⟩ fun p4 =>
      .jnz (.var p4.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun _ => hT) (fun hf => hF (ag_u8_eq0 hf))
private theorem ag_pol_sel {pol a b : BitVec 32} {f : K1 rs i32}
    (hk : ∀ x : BitVec 32, x = (if pol ≠ 0#32 then a else b) → wp Γ Q X (f (x, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => Blocks.cons f Blocks.nil)
      fun Js => .let_ ⟨.cmp .ne i32 .bool rfl, (.var pol, .imm 0, ())⟩ fun p =>
        .jnz (.var p.1) (.jump Js.1 (.imm a, ())) (.jump Js.1 (.imm b, ()))) m :=
  wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
    (fun x => x = if pol ≠ 0#32 then a else b) (fun _ x hx => hk x hx)
    (fun _ hJ => ag_jnz_ne
      (fun hne => head_wp_jump rfl rfl (hJ a (ite_eq_left hne).symm))
      (fun heq => head_wp_jump rfl rfl (hJ b (ite_eq_right (fun h => h heq)).symm)))

end HeadComb

/-! ## 2. Clear-Opp, Found-Gate, & Search-Candidate WP Lemmas -/

private def OppMarked (scr : List (BitVec 32)) (oppOff oppN : BitVec 32) (lo : Nat)
    (lm : List (BitVec 8)) : Prop :=
  ∀ x < lm.length, lm[x]?.getD 0#8 ≠ 0#8 →
    ∃ u, lo ≤ u ∧ u < oppN.toNat ∧
      let w := scr[oppOff.toNat + u]?.getD 0#32
      (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat

private theorem ag_clear_opp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp scrPtr lmPtr : BitVec 64} {h : FullHdr} {vs : ArrVals} {lm1 : List (BitVec 8)}
    {R : Mem 64 → Prop} {nv : Nat} {oppOff oppN : BitVec 32} {m1 : Mem 64}
    (hscrPtr : h.scratch_buf = scrPtr) (hlmPtr : h.lit_mark = lmPtr)
    (hlm : 2 * nv ≤ lm1.length) (hscr16 : 16384 ≤ vs.scratch_buf.length)
    (hoo : oppOff.toNat + oppN.toNat ≤ 4002)
    (ho_ok : ∀ j < oppN.toNat, GateBinEntryOk nv (vs.scratch_buf[oppOff.toNat + j]?.getD 0#32))
    (hmk1 : OppMarked vs.scratch_buf oppOff oppN 0 lm1)
    (hm1 : GMem hp h vs lm1 vs.scratch_buf R m1)
    (hQ : ∀ (lm2 : List (BitVec 8)) (m2 : Mem 64),
      lm2.length = lm1.length → LitMarkClear lm2 →
      GMem hp h vs lm2 vs.scratch_buf R m2 → Q (false, ()) m2) :
    wp Γ Q X (.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p =>
      .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.1, .var oppN, ())⟩ fun p1 =>
      .jnz (.var p1.1)
        (.let_ ⟨.add i32, (.var oppOff, .var p.1, ())⟩ fun p2 =>
         .let_ ⟨.zext 32 64, (.var p2.1, ())⟩ fun p3 =>
         .let_ ⟨.mul i64, (.var p3.1, .imm 4, ())⟩ fun p4 =>
         .let_ ⟨.add i64, (.var scrPtr, .var p4.1, ())⟩ fun p5 => .load i32 (.var p5.1) fun ld =>
         .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
           .let_ ⟨.add i32, (.var p.1, .imm 1, ())⟩ fun p6 => .jump Js.1 (.var p6.1, ()))
           Blocks.nil) fun Js1 =>
         .let_ ⟨.and i32, (.var ld, .imm 2147483648, ())⟩ fun p7 =>
         .let_ ⟨.cmp .ne i32 .bool rfl, (.var p7.1, .imm 0, ())⟩ fun p8 =>
         .jnz (.var p8.1)
           (.let_ ⟨.and i32, (.var ld, .imm 2147483647, ())⟩ fun p9 =>
            .let_ ⟨.zext 32 64, (.var p9.1, ())⟩ fun p10 =>
            .let_ ⟨.add i64, (.var lmPtr, .var p10.1, ())⟩ fun p11 =>
            .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p12 =>
            .store (t := i8) (.var p12.1) (.var p11.1) (.jump Js1.1 ())) (.jump Js1.1 ()))
        (.ret (.imm false, ()))) Blocks.nil) fun Js => .jump Js.1 (.imm 0, ())) m1 := by
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
    (fun st => (st.1, ())) (fun st => oppN.toNat - st.1.toNat)
    (fun st m2 => st.2.length = lm1.length ∧ st.1.toNat ≤ oppN.toNat ∧
      OppMarked vs.scratch_buf oppOff oppN st.1.toNat st.2 ∧
      GMem hp h vs st.2 vs.scratch_buf R m2)
    (fun _ hJ => head_wp_jump rfl rfl (hJ (0#32, lm1) m1 ⟨rfl, Nat.zero_le _, hmk1, hm1⟩)) ?_
  rintro J ⟨jc, lm2⟩ m2 ⟨hlm2, hjc_le, hrem2, hm2⟩ ih
  rw [Blocks.get_here]; dsimp only at hlm2 hjc_le hrem2 hm2 ⊢
  refine ag_jnz_ult (fun hjc_lt => ?_) (fun hge =>
    head_wp_ret rfl <| hQ lm2 m2 hlm2 (fun x hx => Classical.byContradiction fun hnz =>
      let ⟨u, hu1, hu2, _⟩ := hrem2 x hx hnz; Nat.not_lt.mpr (Nat.le_trans hge hu1) hu2) hm2)
  have hoj_lt : oppOff.toNat + jc.toNat < 4002 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjc_lt _) hoo
  have hoj_add : (oppOff + jc).toNat = oppOff.toNat + jc.toNat :=
    ag_add32 (Nat.lt_trans hoj_lt (by decide))
  have hoj_sc : oppOff.toNat + jc.toNat < vs.scratch_buf.length :=
    Nat.lt_of_lt_of_le (Nat.lt_trans hoj_lt (by decide)) hscr16
  let wc := vs.scratch_buf[oppOff.toNat + jc.toNat]'hoj_sc
  have hwc_get : vs.scratch_buf[oppOff.toNat + jc.toNat]?.getD 0#32 = wc :=
    getElem?_getD_eq _ hoj_sc 0#32
  have hjc1 : (jc + 1#32).toNat = jc.toNat + 1 := ag_add1_lt hjc_lt
  refine ag_add_vv <| ag_wp_ld32 (hscrPtr ▸ gmem_ld_scr hoj_sc hm2) hoj_add <|
    wp_join0 (fun m2' => ∃ lm2', lm2'.length = lm1.length ∧
      OppMarked vs.scratch_buf oppOff oppN (jc.toNat + 1) lm2' ∧
      GMem hp h vs lm2' vs.scratch_buf R m2')
      (fun _ m2' ⟨lm2', hlm2', hrem2', hm2'⟩ =>
        ag_add_vi <| head_wp_jump rfl rfl <|
          ih (jc + 1#32, lm2') m2'
            (by dsimp only; rw [hjc1]; exact Nat.sub_lt_sub_left hjc_lt (Nat.lt_succ_self _))
            ⟨hlm2', hjc1 ▸ hjc_lt, hjc1 ▸ hrem2', hm2'⟩)
      (fun _ hJ1 => ag_and <| ag_jnz_ne
        (fun hbin => ag_and <| by
          have hbin' : wc &&& 2147483648#32 ≠ 0#32 := hbin
          have hot_lt : (wc &&& 0x7FFFFFFF#32).toNat < 2 * nv :=
            hwc_get ▸ ho_ok jc.toNat hjc_lt <| hwc_get.symm ▸ hbin'
          have hot_lm : (wc &&& 0x7FFFFFFF#32).toNat < lm2.length :=
            Nat.lt_of_lt_of_le hot_lt (hlm2 ▸ hlm)
          refine ag_wp_st8 (hlmPtr ▸ gmem_st_lm 0#8 hot_lm hm2) rfl rfl fun m3 hm3 =>
            head_wp_jump rfl rfl <| hJ1 m3 ⟨_, (List.length_set ..).trans hlm2, ?_, hm3⟩
          exact lm_clear_step hot_lm fun y hy hnz => by
            obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hrem2 y hy hnz
            rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
            · exact Or.inl (by rw [hyeq, hwc_get])
            · exact Or.inr ⟨u, hgt, hu2, hwu, hyeq⟩)
        (fun hnb => head_wp_jump rfl rfl <| hJ1 m2 ⟨lm2, hlm2, fun y hy hnz => by
          obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hrem2 y hy hnz
          rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
          · exact False.elim (hwu (hwc_get.symm ▸ hnb))
          · exact ⟨u, hgt, hu2, hwu, hyeq⟩, hm2⟩))

private theorem ag_unmark_finish_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp arPtr scrPtr valsPtr lmPtr : BitVec 64} {hf : FullHdr} {vsf : ArrVals}
    {lm1 : List (BitVec 8)} {R : Mem 64 → Prop} {nv : Nat}
    {lit litOff oppOff oppN litMask oppMask fi : BitVec 32} {mf : Mem 64}
    (harPtr : hf.arena = arPtr) (hscrPtr : hf.scratch_buf = scrPtr)
    (hvalsPtr : hf.values = valsPtr) (hlmPtr : hf.lit_mark = lmPtr)
    (hvals : 2 * nv ≤ vsf.values.length) (hlm : 2 * nv ≤ lm1.length)
    (hscr16 : 16384 ≤ vsf.scratch_buf.length)
    (hlo_fi : litOff.toNat + fi.toNat < 4002) (hoo : oppOff.toNat + oppN.toNat ≤ 4002)
    (hon : oppN.toNat ≤ 2001) (hlm_k : litMask = 4002#32 ∨ litMask = 4066#32)
    (hom_k : oppMask = 4002#32 ∨ oppMask = 4066#32) (hfi_lt : fi.toNat < 2001)
    (hcr_ok : GateClauseOk vsf.arena nv (vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32).toNat)
    (ho_ok : ∀ j < oppN.toNat, GateBinEntryOk nv (vsf.scratch_buf[oppOff.toNat + j]?.getD 0#32))
    (hmk1 : OppMarked vsf.scratch_buf oppOff oppN 0 lm1)
    (hmf : GMem hp hf vsf lm1 vsf.scratch_buf R mf)
    (hQ : ∀ (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
      lm'.length = lm1.length → LitMarkClear lm' → ScrFrame vsf.scratch_buf scr' 4002 4132 →
      GMem hp hf vsf lm' scr' R m' → Q (true, ()) m') :
    wp Γ Q X
      (.let_ ⟨.add i32, (.var litOff, .var fi, ())⟩ fun p17 =>
       .let_ ⟨.zext 32 64, (.var p17.1, ())⟩ fun p18 =>
       .let_ ⟨.mul i64, (.var p18.1, .imm 4, ())⟩ fun p19 =>
       .let_ ⟨.add i64, (.var scrPtr, .var p19.1, ())⟩ fun p20 => .load i32 (.var p20.1) fun cr =>
       .let_ ⟨.zext 32 64, (.var cr, ())⟩ fun p21 =>
       .let_ ⟨.add i64, (.var p21.1, .imm 2, ())⟩ fun p22 =>
       .let_ ⟨.mul i64, (.var p22.1, .imm 4, ())⟩ fun p23 =>
       .let_ ⟨.add i64, (.var arPtr, .var p23.1, ())⟩ fun p24 => .load i32 (.var p24.1) fun sz =>
       .group (sig := [[i32]]) (fun Ju => Blocks.cons (fun p25 =>
         .let_ ⟨.cmp .ult i32 .bool rfl, (.var p25.1, .var sz, ())⟩ fun p26 =>
         .jnz (.var p26.1)
           (.let_ ⟨.zext 32 64, (.var cr, ())⟩ fun p =>
            .let_ ⟨.add i64, (.var p.1, .imm 3, ())⟩ fun p =>
            .let_ ⟨.zext 32 64, (.var p25.1, ())⟩ fun p27 =>
            .let_ ⟨.add i64, (.var p.1, .var p27.1, ())⟩ fun p =>
            .let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p =>
            .let_ ⟨.add i64, (.var arPtr, .var p.1, ())⟩ fun p => .load i32 (.var p.1) fun ld =>
            .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              .let_ ⟨.add i32, (.var p25.1, .imm 1, ())⟩ fun p => .jump Ju.1 (.var p.1, ()))
              Blocks.nil) fun Ju1 =>
            .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld, .var lit, ())⟩ fun p => .jnz (.var p.1)
              (.let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p =>
               .let_ ⟨.add i64, (.var valsPtr, .var p.1, ())⟩ fun p =>
               .load i8 (.var p.1) fun ld8 =>
               .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p =>
               .let_ ⟨.sext 8 32, (.var ld8, ())⟩ fun p28 =>
               .let_ ⟨.sext 8 32, (.var p.1, ())⟩ fun p =>
               .let_ ⟨.cmp .eq i32 .bool rfl, (.var p28.1, .var p.1, ())⟩ fun p => .jnz (.var p.1)
                 (.let_ ⟨.xor i32, (.var ld, .imm 1, ())⟩ fun p =>
                  .let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p =>
                  .let_ ⟨.add i64, (.var lmPtr, .var p.1, ())⟩ fun p =>
                  .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p29 =>
                  .store (t := i8) (.var p29.1) (.var p.1) (.jump Ju1.1 ())) (.jump Ju1.1 ()))
              (.jump Ju1.1 ()))
       (.group (sig := [[i32]]) (fun Jf => Blocks.cons (fun p27 =>
         .let_ ⟨.cmp .ult i32 .bool rfl, (.var p27.1, .var oppN, ())⟩ fun p28 => .jnz (.var p28.1)
           (.let_ ⟨.add i32, (.var oppOff, .var p27.1, ())⟩ fun p29 =>
            .let_ ⟨.zext 32 64, (.var p29.1, ())⟩ fun p30 =>
            .let_ ⟨.mul i64, (.var p30.1, .imm 4, ())⟩ fun p31 =>
            .let_ ⟨.add i64, (.var scrPtr, .var p31.1, ())⟩ fun p32 =>
            .load i32 (.var p32.1) fun ld =>
            .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              .let_ ⟨.add i32, (.var p27.1, .imm 1, ())⟩ fun p => .jump Jf.1 (.var p.1, ()))
              Blocks.nil) fun Jf1 =>
            .let_ ⟨.and i32, (.var ld, .imm 2147483648, ())⟩ fun p33 =>
            .let_ ⟨.cmp .ne i32 .bool rfl, (.var p33.1, .imm 0, ())⟩ fun p34 => .jnz (.var p34.1)
              (.let_ ⟨.and i32, (.var ld, .imm 2147483647, ())⟩ fun p35 =>
               .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Jf1.1 ())
                 Blocks.nil) fun Jf2 =>
               .let_ ⟨.zext 32 64, (.var p35.1, ())⟩ fun p36 =>
               .let_ ⟨.add i64, (.var lmPtr, .var p36.1, ())⟩ fun p37 =>
               .load i8 (.var p37.1) fun ld =>
               .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p38 =>
               .let_ ⟨.zext 8 32, (.var ld, ())⟩ fun p39 =>
               .let_ ⟨.zext 8 32, (.var p38.1, ())⟩ fun p40 =>
               .let_ ⟨.cmp .ne i32 .bool rfl, (.var p39.1, .var p40.1, ())⟩ fun p41 =>
               .jnz (.var p41.1)
                 (.let_ ⟨.zext 32 64, (.var p35.1, ())⟩ fun p =>
                  .let_ ⟨.add i64, (.var lmPtr, .var p.1, ())⟩ fun p =>
                  .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p42 =>
                  .store (t := i8) (.var p42.1) (.var p.1) (.jump Jf2.1 ()))
                 (.let_ ⟨.lshr i32, (.var p27.1, .imm 5, ())⟩ fun p42 =>
                  .let_ ⟨.add i32, (.var oppMask, .var p42.1, ())⟩ fun p =>
                  .let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p43 =>
                  .let_ ⟨.mul i64, (.var p43.1, .imm 4, ())⟩ fun p44 =>
                  .let_ ⟨.add i64, (.var scrPtr, .var p44.1, ())⟩ fun p45 =>
                  .let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p =>
                  .let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p =>
                  .let_ ⟨.add i64, (.var scrPtr, .var p.1, ())⟩ fun p =>
                  .load i32 (.var p.1) fun ld =>
                  .let_ ⟨.and i32, (.var p27.1, .imm 31, ())⟩ fun p =>
                  .let_ ⟨.shl i32, (.imm 1, .var p.1, ())⟩ fun p =>
                  .let_ ⟨.or i32, (.var ld, .var p.1, ())⟩ fun p =>
                  .store (t := i32) (.var p.1) (.var p45.1) (.jump Jf2.1 ()))) (.jump Jf1.1 ()))
           (.let_ ⟨.lshr i32, (.var fi, .imm 5, ())⟩ fun p =>
            .let_ ⟨.add i32, (.var litMask, .var p.1, ())⟩ fun p =>
            .let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p =>
            .let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p =>
            .let_ ⟨.add i64, (.var scrPtr, .var p.1, ())⟩ fun p =>
            .let_ ⟨.and i32, (.var fi, .imm 31, ())⟩ fun p29 =>
            .let_ ⟨.shl i32, (.imm 1, .var p29.1, ())⟩ fun p30 =>
            .store (t := i32) (.var p30.1) (.var p.1)
              (.let_ ⟨.zext 32 64, (.imm 4130, ())⟩ fun p =>
               .let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p =>
               .let_ ⟨.add i64, (.var scrPtr, .var p.1, ())⟩ fun p =>
               .store (t := i32) (.imm 1) (.var p.1)
                 (.let_ ⟨.zext 32 64, (.imm 4131, ())⟩ fun p =>
                  .let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p =>
                  .let_ ⟨.add i64, (.var scrPtr, .var p.1, ())⟩ fun p =>
                  .store (t := i32) (.imm 0) (.var p.1) (.ret (.imm true, ())))))) Blocks.nil)
        fun Jf => .jump Jf.1 (.imm 0, ()))) Blocks.nil)
        fun Ju => .jump Ju.1 (.imm 0, ())) mf := by
  have hlo_add : (litOff + fi).toNat = litOff.toNat + fi.toNat :=
    ag_add32 (Nat.lt_trans hlo_fi (by decide))
  have hlo_sc : litOff.toNat + fi.toNat < vsf.scratch_buf.length :=
    Nat.lt_of_lt_of_le (Nat.lt_trans hlo_fi (by decide)) hscr16
  let cr := vsf.scratch_buf[litOff.toNat + fi.toNat]'hlo_sc
  have hcr_ok' : GateClauseOk vsf.arena nv cr.toNat := by
    rw [getElem?_getD_eq _ hlo_sc] at hcr_ok; exact hcr_ok
  have hcr_ar2 : cr.toNat + 2 < vsf.arena.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) hcr_ok'.1
  let sz := vsf.arena[cr.toNat + 2]'hcr_ar2
  have hsz_eq : (vsf.arena[cr.toNat + 2]?.getD 0#32).toNat = sz.toNat :=
    congrArg BitVec.toNat (getElem?_getD_eq _ hcr_ar2 0#32)
  have hcr_bd : cr.toNat + 3 + sz.toNat ≤ vsf.arena.length := hsz_eq ▸ hcr_ok'.1
  refine ag_add_vv <| ag_wp_ld32 (hscrPtr ▸ gmem_ld_scr hlo_sc hmf) hlo_add <|
    ag_wp_ld32_add2 (harPtr ▸ gmem_ld_ar hcr_ar2 hmf) <|
    wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
      (fun st => (st.1, ())) (fun st => sz.toNat - st.1.toNat)
      (fun st m2 => st.2.length = lm1.length ∧ st.1.toNat ≤ sz.toNat ∧
        OppMarked vsf.scratch_buf oppOff oppN 0 st.2 ∧ GMem hp hf vsf st.2 vsf.scratch_buf R m2)
      (fun _ hJ => head_wp_jump rfl rfl (hJ (0#32, lm1) mf ⟨rfl, Nat.zero_le _, hmk1, hmf⟩)) ?_
  rintro Ju ⟨k, lm2⟩ m2 ⟨hlm2, hk_le, hmk2, hm2⟩ ihu
  rw [Blocks.get_here]; dsimp only at hlm2 hk_le hmk2 hm2 ⊢
  refine ag_jnz_ult (fun hk_lt => ?_) (fun _ => ?_)
  · have hwk_ar : cr.toNat + 3 + k.toNat < vsf.arena.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hcr_bd
    let lu := vsf.arena[cr.toNat + 3 + k.toNat]'hwk_ar
    have hlu_lt : lu.toNat < 2 * nv := by
      have h := hcr_ok'.2 k.toNat (hsz_eq.symm ▸ hk_lt); rwa [getElem?_getD_eq _ hwk_ar] at h
    have hlu_v : lu.toNat < vsf.values.length := Nat.lt_of_lt_of_le hlu_lt hvals
    have hxor_lm : (lu ^^^ 1#32).toNat < lm2.length :=
      Nat.lt_of_lt_of_le (bv32_xor1_lt lu hlu_lt).2 (hlm2 ▸ hlm)
    have hk1 : (k + 1#32).toNat = k.toNat + 1 := ag_add1_lt hk_lt
    exact ag_wp_ld32_add3k (harPtr ▸ gmem_ld_ar hwk_ar hm2) <|
      wp_join0 (fun m2' => ∃ lm2', lm2'.length = lm1.length ∧
        OppMarked vsf.scratch_buf oppOff oppN 0 lm2' ∧ GMem hp hf vsf lm2' vsf.scratch_buf R m2')
        (fun _ m2' ⟨lm2', hlm2', hmk2', hm2'⟩ =>
          ag_add_vi <| head_wp_jump rfl rfl <|
            ihu (k + 1#32, lm2') m2'
              (by dsimp only; rw [hk1]; exact Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
              ⟨hlm2', hk1 ▸ hk_lt, hmk2', hm2'⟩)
        (fun Ju1 hJu1 =>
          have hskip : wp Γ Q X (.jump Ju1 ()) m2 :=
            head_wp_jump rfl rfl (hJu1 m2 ⟨lm2, hlm2, hmk2, hm2⟩)
          ag_jnz_ne_v
            (fun _ => ag_wp_ld8 (i := lu.toNat) (v := vsf.values[lu.toNat]'hlu_v)
              (hvalsPtr ▸ gmem_ld_vals hlu_v hm2) rfl <| ag_s8_jnz
              (ag_xor <| ag_wp_st8 (hlmPtr ▸ gmem_st_lm 0#8 hxor_lm hm2) rfl rfl fun m3 hm3 =>
                head_wp_jump rfl rfl <|
                  hJu1 m3 ⟨_, by rw [List.length_set, hlm2], ag_lm_set0 hmk2, hm3⟩)
              hskip)
            (fun _ => hskip))
  · refine wp_while_state (ts := [i32])
      (α := BitVec 32 × List (BitVec 8) × List (BitVec 32))
      (fun st => (st.1, ())) (fun st => oppN.toNat - st.1.toNat)
      (fun st mf => st.2.1.length = lm1.length ∧ st.1.toNat ≤ oppN.toNat ∧
        ScrFrame vsf.scratch_buf st.2.2 4002 4132 ∧
        OppMarked vsf.scratch_buf oppOff oppN st.1.toNat st.2.1 ∧
        GMem hp hf vsf st.2.1 st.2.2 R mf)
      (fun _ hJ => head_wp_jump rfl rfl
        (hJ (0#32, lm2, vsf.scratch_buf) m2 ⟨hlm2, Nat.zero_le _, scrFrame_refl _ _ _, hmk2, hm2⟩))
      ?_
    rintro Jf ⟨jf, lmf, scrf⟩ mf ⟨hlmf, hjf_le, hfrf, hremf, hmf⟩ ihf
    rw [Blocks.get_here]; dsimp only at hlmf hjf_le hfrf hremf hmf ⊢
    refine ag_jnz_ult (fun hjf_lt => ?_) (fun hge => ?_)
    · have hoj_lt : oppOff.toNat + jf.toNat < 4002 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjf_lt _) hoo
      have hoj_add : (oppOff + jf).toNat = oppOff.toNat + jf.toNat :=
        ag_add32 (Nat.lt_trans hoj_lt (by decide))
      have hoj_sc0 : oppOff.toNat + jf.toNat < vsf.scratch_buf.length :=
        Nat.lt_of_lt_of_le (Nat.lt_trans hoj_lt (by decide)) hscr16
      have hoj_sc : oppOff.toNat + jf.toNat < scrf.length := hfrf.1.symm ▸ hoj_sc0
      let wf := scrf[oppOff.toNat + jf.toNat]'hoj_sc
      have hwf_eq : vsf.scratch_buf[oppOff.toNat + jf.toNat]?.getD 0#32 = wf := by
        rw [← hfrf.2 _ hoj_sc0 (Or.inl hoj_lt), getElem?_getD_eq _ hoj_sc]
      have hjf1 : (jf + 1#32).toNat = jf.toNat + 1 := ag_add1_lt hjf_lt
      refine ag_add_vv <| ag_wp_ld32 (hscrPtr ▸ gmem_ld_scr hoj_sc hmf) hoj_add <|
        wp_join0 (fun mf' => ∃ lmf' scrf', lmf'.length = lm1.length ∧
          ScrFrame vsf.scratch_buf scrf' 4002 4132 ∧
          OppMarked vsf.scratch_buf oppOff oppN (jf.toNat + 1) lmf' ∧
          GMem hp hf vsf lmf' scrf' R mf')
          (fun _ mf' ⟨lmf', scrf', hlmf', hfrf', hremf', hmf'⟩ =>
            ag_add_vi <| head_wp_jump rfl rfl <|
              ihf (jf + 1#32, lmf', scrf') mf'
                (by dsimp only; rw [hjf1]; exact Nat.sub_lt_sub_left hjf_lt (Nat.lt_succ_self _))
                ⟨hlmf', hjf1 ▸ hjf_lt, hfrf', hjf1 ▸ hremf', hmf'⟩)
          (fun _ hJf1 => ag_and <| ag_jnz_ne
            (fun hbin => ag_and <| wp_unroll_group fun Jf2 hJf2 => by
              have hbin' : wf &&& 2147483648#32 ≠ 0#32 := hbin
              have hot_lt : (wf &&& 0x7FFFFFFF#32).toNat < 2 * nv :=
                hwf_eq ▸ ho_ok jf.toNat hjf_lt <| hwf_eq.symm ▸ hbin'
              have hot_lm : (wf &&& 0x7FFFFFFF#32).toNat < lmf.length :=
                Nat.lt_of_lt_of_le hot_lt (hlmf ▸ hlm)
              have hmf_bd := m8_mask_idx_lo oppMask jf hom_k (Nat.lt_of_lt_of_le hjf_lt hon)
              exact ag_wp_ld8 (hlmPtr ▸ gmem_ld_lm hot_lm hmf) rfl <| ag_u8_jnz_ne0
                (ag_wp_st8 (hlmPtr ▸ gmem_st_lm 0#8 hot_lm hmf) rfl rfl fun m3 hm3 =>
                  head_wp_jump rfl rfl <| hJf2 _ _ <| head_wp_jump rfl rfl <|
                    hJf1 m3 ⟨_, scrf, by rw [List.length_set, hlmf], hfrf,
                      lm_clear_step hot_lm fun y hy hnz => by
                        obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hremf y hy hnz
                        rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                        · exact Or.inl (by rw [hyeq, hwf_eq])
                        · exact Or.inr ⟨u, hgt, hu2, hwu, hyeq⟩, hm3⟩)
                (fun hlm_z => by
                  have hmidx_lt : (oppMask + (jf >>> (5 : Nat))).toNat < scrf.length :=
                    hfrf.1.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_trans hmf_bd.2.2 (by decide)) hscr16
                  refine ag_lshr5 <| ag_add_vv <| ag_zext <| ag_mul_vi <|
                    ag_add_vv <| ag_wp_ld32 (hscrPtr ▸ gmem_ld_scr hmidx_lt hmf) rfl <|
                    ag_and <| ag_shl_iv <| ag_or_vv <| ?_
                  have hst := gmem_st_scr
                    (scrf[(oppMask + (jf >>> (5 : Nat))).toNat]'hmidx_lt |||
                      (1#32 <<< ((jf &&& 31#32).toNat % 32))) hmidx_lt hmf
                  rw [hscrPtr] at hst
                  refine ⟨ag_addr4 scrPtr rfl ▸ hst.1, head_wp_jump rfl rfl <| hJf2 _ _ <|
                    head_wp_jump rfl rfl <| hJf1 _ ⟨lmf, _, hlmf,
                      scrFrame_trans hfrf (scrFrame_set hmf_bd.2.1
                        (Nat.lt_trans hmf_bd.2.2 (by decide))),
                      fun y hy hnz => by
                        obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hremf y hy hnz
                        rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                        · rw [hwf_eq] at hyeq; rw [hyeq, getElem?_getD_eq _ hot_lm] at hnz
                          exact absurd hlm_z hnz
                        · exact ⟨u, hgt, hu2, hwu, hyeq⟩,
                      ag_addr4 scrPtr rfl ▸ hst.2⟩⟩))
            (fun hnb => head_wp_jump rfl rfl <| hJf1 mf ⟨lmf, scrf, hlmf, hfrf, fun y hy hnz => by
              obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hremf y hy hnz
              rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
              · exact False.elim (hwu (hwf_eq.symm ▸ hnb))
              · exact ⟨u, hgt, hu2, hwu, hyeq⟩, hmf⟩))
    · have hclr_f : LitMarkClear lmf := fun x hx => Classical.byContradiction fun hnz =>
        let ⟨u, hu1, hu2, _⟩ := hremf x hx hnz; Nat.not_lt.mpr (Nat.le_trans hge hu1) hu2
      have hfm_bd := m8_mask_idx_lo litMask fi hlm_k hfi_lt
      have hfm_sc : (litMask + (fi >>> (5 : Nat))).toNat < scrf.length :=
        hfrf.1.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_trans hfm_bd.2.2 (by decide)) hscr16
      let vbit : BitVec 32 := 1#32 <<< ((fi &&& 31#32).toNat % 32)
      have h4130 : 4130 < (scrf.set (litMask + (fi >>> (5 : Nat))).toNat vbit).length := by
        rw [List.length_set, hfrf.1]; exact Nat.lt_of_lt_of_le (by decide) hscr16
      have h4131 :
          4131 < ((scrf.set (litMask + (fi >>> (5 : Nat))).toNat vbit).set 4130 1#32).length := by
        rw [List.length_set, List.length_set, hfrf.1]; exact Nat.lt_of_lt_of_le (by decide) hscr16
      refine ag_lshr5 <| ag_add_vv <| ag_zext <| ag_mul_vi <| ag_add_vv <|
        ag_and <| ag_shl_iv <| ?_
      have hst1 := gmem_st_scr vbit hfm_sc hmf
      rw [hscrPtr] at hst1
      refine ⟨ag_addr4 scrPtr rfl ▸ hst1.1, ?_⟩
      have hm1' := ag_addr4 scrPtr rfl ▸ hst1.2
      exact ag_wp_st32 (hscrPtr ▸ gmem_st_scr 1#32 h4130 hm1') rfl rfl fun m2' hm2' =>
        ag_wp_st32 (hscrPtr ▸ gmem_st_scr 0#32 h4131 hm2') rfl rfl fun m3' hm3' =>
        head_wp_ret rfl <| hQ lmf _ m3' hlmf hclr_f
          (scrFrame_trans (scrFrame_trans (scrFrame_trans hfrf
            (scrFrame_set hfm_bd.2.1 (Nat.lt_trans hfm_bd.2.2 (by decide))))
            (scrFrame_set (lo := 4002) (hi := 4132) (by decide) (by decide)))
            (scrFrame_set (lo := 4002) (hi := 4132) (by decide) (by decide))) hm3'

private def AndSearchInv (h : FullHdr) (hp : BitVec 64) (litOff litN : BitVec 32)
    (vs : ArrVals) (lm1 : List (BitVec 8)) (R : Mem 64 → Prop) (i : BitVec 32)
    (hi : FullHdr) (vsi : ArrVals) (mi : Mem 64) : Prop :=
  i.toNat ≤ litN.toNat ∧ GatesBveHdrRel h hi ∧ ArrLensOk hi bveGateM8Arrs vsi ∧
  vsi.values = vs.values ∧ vsi.watch_vec = vs.watch_vec ∧ vsi.watch_stk = vs.watch_stk ∧
  vsi.q_stamp = vs.q_stamp ∧ vsi.score = vs.score ∧
  BveFlagsRel vs.values vs.flags vsi.flags ∧
  GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf litOff.toNat litN.toNat)
    vs.arena vsi.arena ∧
  ScrFrame vs.scratch_buf vsi.scratch_buf 4133 4134 ∧
  (vsi.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
  GMem hp hi vsi lm1 vsi.scratch_buf R mi

private theorem ag_search_cand_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hElim : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec)
    {h hi : FullHdr} {hp : BitVec 64} {vs vsi : ArrVals} {lm1 : List (BitVec 8)}
    {R : Mem 64 → Prop} {litOff litN lit i w sz : BitVec 32} {mi : Mem 64}
    {B2 : Cont [i32, i32]} {Js2 : Cont [i32]}
    (hb : GatesBveBounds h) (hcap16 : 16384 ≤ h.scratch_cap.toNat)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hlen : ArrLensOk h bveGateM8Arrs vs) (hlm1 : lm1.length = 2 * h.max_vars.toNat)
    (hlo_bd : litOff.toNat + litN.toNat ≤ 4002) (hi_lt : i.toNat < litN.toNat)
    (hinv : AndSearchInv h hp litOff litN vs lm1 R i hi vsi mi)
    (hw_nb : (w &&& 0x80000000#32) = 0#32) (hw2_lt : w.toNat + 2 < vsi.arena.length)
    (hsz_val : sz = vsi.arena[w.toNat + 2]'hw2_lt)
    (hw_orig : vs.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w)
    (hB2 : ∀ (fi io : BitVec 32) (mf : Mem 64),
      (∃ hf vsf, AndSearchInv h hp litOff litN vs lm1 R 0#32 hf vsf mf ∧
        (fi ≠ 0xFFFFFFFF#32 → fi.toNat < litN.toNat ∧
          (vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 ∧
          GateClauseOk vsf.arena h.cur_vars.toNat
            (vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32).toNat)) →
      B2 (fi, io, ()) mf)
    (hJs2 : ∀ (r : BitVec 32) (mn : Mem 64),
      (∃ hj vsj, AndSearchInv h hp litOff litN vs lm1 R (i + 1#32) hj vsj mn) → Js2 (r, ()) mn) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
      .jump Js2 (.var p.1, ())) Blocks.nil) fun Js3 =>
      .let_ ⟨.zext 32 64, (.var w, ())⟩ fun p35 =>
      .let_ ⟨.add i64, (.var p35.1, .imm 3, ())⟩ fun p36 =>
      .let_ ⟨.zext 32 64, (.var sz, ())⟩ fun p37 =>
      .let_ ⟨.add i64, (.var p36.1, .var p37.1, ())⟩ fun p38 =>
      .let_ ⟨.zext 32 64, (.var (h.arena_cap.setWidth 32), ())⟩ fun p39 =>
      .let_ ⟨.cmp .ule i64 .bool rfl, (.var p38.1, .var p39.1, ())⟩ fun p40 =>
      .jnz (.var p40.1)
        (.group (sig := [[.bool, .bool, i32]]) (fun _ => Blocks.cons (fun p41 =>
          .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            .jnz (.var p41.1) (.jump B2 (.var i, .var i, ()))
              (.jump Js3.1 (.imm 4294967295, ()))) Blocks.nil) fun Jsat =>
          .jnz (.var p41.2.1)
            (.call (as := [i64, i32, i32]) (bs := []) "kissat_bve_elim_clause"
              (.var hp, .var w, .imm 4294967295, ()) fun _ => .jump Jsat.1 ())
            (.jump Jsat.1 ())) Blocks.nil) fun B =>
         .group (sig := [[.bool, .bool, i32]]) (fun Js4 => Blocks.cons (fun p =>
           .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.2.2.1, .var sz, ())⟩ fun p41 =>
           .jnz (.var p41.1)
             (.let_ ⟨.zext 32 64, (.var w, ())⟩ fun p42 =>
              .let_ ⟨.add i64, (.var p42.1, .imm 3, ())⟩ fun p43 =>
              .let_ ⟨.zext 32 64, (.var p.2.2.1, ())⟩ fun p44 =>
              .let_ ⟨.add i64, (.var p43.1, .var p44.1, ())⟩ fun p45 =>
              .let_ ⟨.mul i64, (.var p45.1, .imm 4, ())⟩ fun p46 =>
              .let_ ⟨.add i64, (.var h.arena, .var p46.1, ())⟩ fun p47 =>
              .load i32 (.var p47.1) fun ld =>
              .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p48 =>
              .let_ ⟨.zext 32 64, (.var (h.cur_vars.setWidth 32), ())⟩ fun p49 =>
              .let_ ⟨.mul i64, (.imm 2, .var p49.1, ())⟩ fun p50 =>
              .let_ ⟨.cmp .uge i64 .bool rfl, (.var p48.1, .var p50.1, ())⟩ fun p51 =>
              .jnz (.var p51.1) (.jump B.1 (.imm false, .imm false, .var p.2.2.1, ()))
                (.group (sig := [[.bool, .bool]]) (fun _ => Blocks.cons (fun p52 =>
                  .let_ ⟨.add i32, (.var p.2.2.1, .imm 1, ())⟩ fun pn =>
                  .jump Js4.1 (.var p52.1, .var p52.2.1, .var pn.1, ())) Blocks.nil) fun Jn =>
                 .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld, .var lit, ())⟩ fun p52 =>
                 .jnz (.var p52.1)
                   (.let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p53 =>
                    .let_ ⟨.add i64, (.var h.values, .var p53.1, ())⟩ fun p54 =>
                    .load i8 (.var p54.1) fun ld9 =>
                    .group (sig := [[.bool, .bool]]) (fun _ => Blocks.cons (fun q =>
                      .jump Jn.1 (.var q.1, .var q.2.1, ())) Blocks.nil) fun Jv =>
                    .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p55 =>
                    .let_ ⟨.sext 8 32, (.var ld9, ())⟩ fun p56 =>
                    .let_ ⟨.sext 8 32, (.var p55.1, ())⟩ fun p57 =>
                    .let_ ⟨.cmp .sgt i32 .bool rfl, (.var p56.1, .var p57.1, ())⟩ fun p58 =>
                    .jnz (.var p58.1) (.jump Jv.1 (.imm false, .imm true, ()))
                      (.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun p59 =>
                        .jump Jv.1 (.var p59.1, .var p.2.1, ())) Blocks.nil) fun Jo =>
                       .jnz (.var p.1)
                         (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p59 =>
                          .let_ ⟨.sext 8 32, (.var ld9, ())⟩ fun p60 =>
                          .let_ ⟨.sext 8 32, (.var p59.1, ())⟩ fun p61 =>
                          .let_ ⟨.cmp .eq i32 .bool rfl, (.var p60.1, .var p61.1, ())⟩ fun p62 =>
                          .jnz (.var p62.1)
                            (.let_ ⟨.xor i32, (.var ld, .imm 1, ())⟩ fun p63 =>
                             .let_ ⟨.zext 32 64, (.var p63.1, ())⟩ fun p64 =>
                             .let_ ⟨.add i64, (.var h.lit_mark, .var p64.1, ())⟩ fun p65 =>
                             .load i8 (.var p65.1) fun ld =>
                             .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p66 =>
                             .let_ ⟨.zext 8 32, (.var ld, ())⟩ fun p67 =>
                             .let_ ⟨.zext 8 32, (.var p66.1, ())⟩ fun p68 =>
                             .let_ ⟨.cmp .eq i32 .bool rfl, (.var p67.1, .var p68.1, ())⟩ fun p69 =>
                             .jnz (.var p69.1) (.jump Jo.1 (.imm false, ()))
                               (.jump Jo.1 (.var p.1, ())))
                            (.jump Jo.1 (.var p.1, ())))
                         (.jump Jo.1 (.var p.1, ()))))
                   (.jump Jn.1 (.var p.1, .var p.2.1, ()))))
             (.jump B.1 (.var p.1, .var p.2.1, .var p.2.2.1, ()))) Blocks.nil) fun Js4 =>
           .jump Js4.1 (.imm true, .imm false, .imm 0, ()))
        (.jump Js3.1 (.imm 4294967295, ()))) mi := by
  obtain ⟨_, hrel_i, hlen_i, hv_i, hwv_i, hws_i, hqs_i, hsc_i, hfl_i,
    hgarb_i, hfr_i, hhidx_i, hmi⟩ := hinv
  obtain ⟨_, hcv_i, _, hac_i, hsc_cap_i, hwl_i, har_i, hv_f_i, hlm_f_i, _⟩ :=
    ag_hdrRel_fields hrel_i
  have hhidx_eq : bveHeapIdx h = 4133 := bveHeapIdx_m8 hcap16
  have har_i_len : vsi.arena.length = h.arena_cap.toNat :=
    (hlen_i .arena (by decide)).trans (by rw [expectedArrLen, hac_i])
  have hscr_i_len : vsi.scratch_buf.length = h.scratch_cap.toNat :=
    (hlen_i .scratch_buf (by decide)).trans (by rw [expectedArrLen, hsc_cap_i])
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hi1 : (i + 1#32).toNat = i.toNat + 1 := ag_add1_lt hi_lt
  have hinv_next : AndSearchInv h hp litOff litN vs lm1 R (i + 1#32) hi vsi mi :=
    ⟨hi1 ▸ hi_lt, hrel_i, hlen_i, hv_i, hwv_i, hws_i, hqs_i, hsc_i, hfl_i,
      hgarb_i, hfr_i, hhidx_i, hmi⟩
  have hac32 : (h.arena_cap.setWidth 32).toNat = h.arena_cap.toNat :=
    ag_trunc32 (Nat.lt_trans hb.arena_cap_lt (by decide))
  have hcv32 : (h.cur_vars.setWidth 32).toNat = h.cur_vars.toNat :=
    ag_trunc32 (Nat.lt_of_le_of_lt hb.cur_vars_le (Nat.lt_trans hb.max_vars_lt (by decide)))
  refine wp_unroll_group fun Js3 hJs3 =>
    ag_zext <| ag_add_vi <| ag_zext <| ag_add_vv <| ag_zext <|
    ag_jnz_ule (fun hsz_le => ?_)
      (fun _ => head_wp_jump rfl rfl <| hJs3 _ _ <| head_wp_jump rfl rfl <|
        hJs2 4294967295#32 mi ⟨hi, vsi, hinv_next⟩)
  have hsz_lt : w.toNat + 3 + sz.toNat ≤ vsi.arena.length := by
    change (BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 sz).toNat ≤ _ at hsz_le
    rw [ag_u32_add3_add, zext32_toNat, hac32, ← har_i_len] at hsz_le; exact hsz_le
  refine wp_join_state_pure (ts := [.bool, .bool, i32]) (α := Bool × Bool × BitVec 32)
    (fun st => (st.1, st.2.1, st.2.2, ()))
    (fun st =>
      (st.1 = true → ∀ k' < sz.toNat,
        (vsi.arena[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (st.2.1 = true → ∀ k' < sz.toNat,
        (vsi.arena[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * h.cur_vars.toNat)) ?_
    (fun _ hB => by
      refine wp_while_state_pure (ts := [.bool, .bool, i32]) (α := Bool × Bool × BitVec 32)
        (fun st => (st.1, st.2.1, st.2.2, ())) (fun st => sz.toNat - st.2.2.toNat)
        (fun st => st.2.2.toNat ≤ sz.toNat ∧
          ∀ k' < st.2.2.toNat,
            (vsi.arena[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
        (fun _ hJ => head_wp_jump rfl rfl (hJ (true, false, 0#32)
          ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)) ?_
      rintro J ⟨ok, sat, k⟩ ⟨hk_le, hok_lits⟩ ih
      rw [Blocks.get_here]; dsimp only at hk_le hok_lits ⊢
      refine ag_jnz_ult (fun hk_lt => ?_) (fun hge =>
        have hk_eq : k.toNat = sz.toNat := Nat.le_antisymm hk_le hge
        head_wp_jump rfl rfl <| hB (ok, sat, k)
          ⟨fun _ k' hk' => hok_lits k' (hk_eq.symm ▸ hk'),
           fun _ k' hk' => hok_lits k' (hk_eq.symm ▸ hk')⟩)
      have hwk_ar : w.toNat + 3 + k.toNat < vsi.arena.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hsz_lt
      let l := vsi.arena[w.toNat + 3 + k.toNat]'hwk_ar
      have hk1 : (k + 1#32).toNat = k.toNat + 1 := ag_add1_lt hk_lt
      refine ag_wp_ld32_add3k (har_i ▸ gmem_ld_ar hwk_ar hmi) <|
        ag_zext <| ag_zext <| ag_mul_iv <|
        ag_jnz_uge
          (fun _ => head_wp_jump rfl rfl <| hB (false, false, k)
            ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩)
          (fun hl_lt64 => ?_)
      have hl_lt : l.toNat < 2 * h.cur_vars.toNat := by
        change (BitVec.setWidth 64 l).toNat <
          (2#64 * BitVec.setWidth 64 (BitVec.setWidth 32 h.cur_vars)).toNat at hl_lt64
        rw [zext32_toNat, ag_mul2_u32, hcv32] at hl_lt64; exact hl_lt64
      have hl_vals : l.toNat < vsi.values.length :=
        Nat.lt_of_lt_of_le hl_lt (hv_i.symm ▸ hvals_len ▸ Nat.mul_le_mul_left 2 hb.cur_vars_le)
      have hxor_lm : (l ^^^ 1#32).toNat < lm1.length :=
        Nat.lt_of_lt_of_le (bv32_xor1_lt l hl_lt).2 (hlm1 ▸ Nat.mul_le_mul_left 2 hb.cur_vars_le)
      exact wp_join_state_pure (ts := [.bool, .bool]) (α := Bool × Bool)
        (fun st => (st.1, st.2, ())) (fun _ => True)
        (fun _ st _ => ag_add_vi <| head_wp_jump rfl rfl <|
          ih (st.1, st.2, k + 1#32)
            (by dsimp only; rw [hk1]; exact Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
            ⟨hk1 ▸ hk_lt, fun k' hk' => by
              rw [hk1] at hk'
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk') with hlt | rfl
              · exact hok_lits k' hlt
              · rw [getElem?_getD_eq _ hwk_ar]; exact hl_lt⟩)
        (fun _ hJn => ag_jnz_ne_v
          (fun _ => ag_wp_ld8 (hv_f_i ▸ gmem_ld_vals hl_vals hmi) rfl <|
            wp_unroll_group fun Jv hJv => ag_s8_jnz
              (head_wp_jump rfl rfl <| hJv _ _ <| head_wp_jump rfl rfl <|
                hJn (false, true) trivial)
              (wp_unroll_group fun Jo hJo =>
                have hkeep : wp Γ Q X (.jump Jo (.var ok, ())) mi :=
                  head_wp_jump rfl rfl <| hJo _ _ <| head_wp_jump rfl rfl <| hJv _ _ <|
                    head_wp_jump rfl rfl <| hJn (ok, sat) trivial
                head_wp_jnz rfl
                  (fun _ => ag_s8_jnz
                    (ag_xor <| ag_wp_ld8 (hlm_f_i ▸ gmem_ld_lm hxor_lm hmi) rfl <|
                      ag_u8_jnz
                        (head_wp_jump rfl rfl <| hJo _ _ <| head_wp_jump rfl rfl <| hJv _ _ <|
                          head_wp_jump rfl rfl <| hJn (false, sat) trivial)
                        hkeep)
                    hkeep)
                  (fun _ => hkeep)))
          (fun _ => head_wp_jump rfl rfl <| hJn (ok, sat) trivial)))
  rintro _ ⟨ok_f, sat_f, _kf⟩ ⟨hok_c, hsat_c⟩
  rw [Blocks.get_here]; dsimp only
  have hlo_orig : litOff.toNat + i.toNat < vs.scratch_buf.length :=
    hfr_i.1 ▸ Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _)
      hlo_bd) (by decide)) (hscr_i_len.symm ▸ hcap16)
  have hw_mask : ScrMaskNonBinAt vs.scratch_buf litOff.toNat litN.toNat w.toNat :=
    ⟨i.toNat, hi_lt, hw_orig.symm ▸ hw_nb, congrArg BitVec.toNat hw_orig.symm⟩
  have hsz_get : (vsi.arena[w.toNat + 2]?.getD 0#32).toNat = sz.toNat :=
    congrArg BitVec.toNat ((getElem?_getD_eq _ hw2_lt 0#32).trans hsz_val.symm)
  refine wp_join0 (fun mj => ∃ hj vsj,
    AndSearchInv h hp litOff litN vs lm1 R (i + 1#32) hj vsj mj ∧
    (ok_f = true → GateClauseOk vsj.arena h.cur_vars.toNat w.toNat))
    (fun _ mj ⟨hj, vsj, inv_j, hok_w⟩ => head_wp_jnz rfl
      (fun hok_t => head_wp_jump rfl rfl <|
        hB2 i i mj ⟨hj, vsj, ⟨Nat.zero_le _, inv_j.2⟩, fun _ => by
        have hw_jf : vsj.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w := by
          have hlt4002 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hlo_bd
          rw [inv_j.2.2.2.2.2.2.2.2.2.2.1.2 _ hlo_orig (Or.inl (Nat.lt_trans hlt4002 (by decide))),
            hw_orig]
        exact ⟨hi_lt, hw_jf.symm ▸ hw_nb, hw_jf.symm ▸ hok_w hok_t⟩⟩)
      (fun _ => head_wp_jump rfl rfl <| hJs3 _ _ <| head_wp_jump rfl rfl <|
        hJs2 4294967295#32 mj ⟨hj, vsj, inv_j⟩))
    (fun _ hJsat => head_wp_jnz rfl
      (fun hsat_t => by
        have hw_ok_i : GateClauseOk vsi.arena hi.cur_vars.toNat w.toNat :=
          ⟨hsz_get.symm ▸ hsz_lt, fun k' hk' => hcv_i.symm ▸ hsat_c hsat_t k' (hsz_get ▸ hk')⟩
        refine wp_call_of_spec _ _ (hElim _ _ _ X ?_)
        dsimp only [bveElimClauseSpec, vals, Arg.val]
        refine ⟨hi, vsi, array (t := i8) hi.lit_mark lm1 ⋆ R,
          gatesBveHdrRel_bounds hb hrel_i, ag_lens_elim hlen_i, hw_ok_i,
          by rw [hcv_i, hwl_i, hwv_i, hws_i]; exact hlay,
          by rw [bveHeapIdx_eq_of_hdrRel hrel_i, hcv_i]; exact hhidx_i,
          gmem_to_elim hmi,
          fun h' vs' m' hrel' hlen' hv' hwv' hws' hqs' hsc' hfl' hgarb' hfr' hhidx' hm' => ?_⟩
        have hrel_tot := gatesBveHdrRel_trans hrel_i hrel'
        obtain ⟨_, _, hmv_h', _, _, _, _, _, hlm_ptr_h', _⟩ := ag_hdrRel_fields hrel_tot
        have hfr_f := ag_scrFrame_4133_trans hfr_i hfr'.1 fun k' hk' hne =>
          hfr'.2 k' hk' (by
            rw [bveHeapIdx_eq_of_hdrRel hrel_i, hhidx_eq]
            exact (Nat.lt_or_ge k' 4133).elim Or.inl fun hge =>
              Or.inr (Nat.lt_of_le_of_ne hge hne.symm))
        have hlen_m8 : ArrLensOk h' bveGateM8Arrs { vs' with lit_mark := lm1 } :=
          ag_lens_upd hlen' (hmv_h'.symm ▸ hlm1) (hlen' .scratch_buf (by decide))
        have h2_eq : vs'.arena[w.toNat + 2]? = vsi.arena[w.toNat + 2]? :=
          (hgarb'.2 (w.toNat + 2) hw2_lt).elim id fun ⟨heq, _⟩ =>
            absurd heq (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide)))
        have hcl_j : GateClauseOk vs'.arena h.cur_vars.toNat w.toNat := by
          refine ⟨by rw [hgarb'.1, h2_eq, hsz_get]; exact hsz_lt, fun k' hk' => ?_⟩
          rw [h2_eq, hsz_get] at hk'
          have hk_eq : vs'.arena[w.toNat + 3 + k']? = vsi.arena[w.toNat + 3 + k']? :=
            (hgarb'.2 (w.toNat + 3 + k')
              (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk' _) hsz_lt)).elim id fun ⟨heq, _⟩ =>
                absurd heq (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide))
                  (Nat.le_add_right _ _)))
          rw [hk_eq, ← hcv_i]; exact hw_ok_i.2 k' (hsz_get.symm ▸ hk')
        exact head_wp_jump rfl rfl <| hJsat m' ⟨h', { vs' with lit_mark := lm1 },
          ⟨hi1 ▸ hi_lt, hrel_tot, hlen_m8, hv'.trans hv_i, hwv'.trans hwv_i, hws'.trans hws_i,
           hqs'.trans hqs_i, hsc'.trans hsc_i, bveFlagsRel_trans hfl_i (hv_i ▸ hfl'),
           gateClausesMarkedGarb_trans hgarb_i
             (gateClausesMarkedGarb_mono hgarb' fun _ heq => heq ▸ hw_mask),
           hfr_f, by rw [← bveHeapIdx_eq_of_hdrRel hrel_i, ← hcv_i]; exact hhidx',
           gmem_of_elim (hlm_ptr_h'.trans hlm_f_i.symm) hm'⟩, fun _ => hcl_j⟩)
      (fun _ => head_wp_jump rfl rfl <| hJsat mi ⟨hi, vsi, hinv_next, fun hok_t =>
        ⟨hsz_get.symm ▸ hsz_lt, fun k' hk' => hok_c hok_t k' (hsz_get ▸ hk')⟩⟩))

/-! ## 3. Main WP Soundness Theorem -/

/-- Canonical FrameCalc WP soundness proof for `kissat_find_and_gate`. -/
public theorem kissat_find_and_gate_wp (Γ : Env)
    (hElim : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec) :
    ∀ a m Q X, findAndGateSpec a m Q X →
      Func.wp Γ kissat_find_and_gate_body a m Q X := by
  rintro ⟨hp, lit, lit_n, opp_n, ⟨⟩⟩ m0 Q X
    ⟨h, vs, R, hb, hcap16, hlen, hlm_clr, hlay, hln, hon, _hl_ok, ho_ok, hhidx, hm0, hQ⟩
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hcap16' : 16384 ≤ h.scratch_cap.toNat := hcap16
  have hscr_ge : 16384 ≤ vs.scratch_buf.length := hscr_len.symm ▸ hcap16'
  have hln_le : lit_n.toNat ≤ 2001 := hln
  have hon_le : opp_n.toNat ≤ 2001 := hon
  have hcv_v : 2 * h.cur_vars.toNat ≤ vs.values.length :=
    hvals_len ▸ Nat.mul_le_mul_left 2 hb.cur_vars_le
  have hcv_lm : 2 * h.cur_vars.toNat ≤ vs.lit_mark.length :=
    hlm_len ▸ Nat.mul_le_mul_left 2 hb.cur_vars_le
  have hhidx_eq : bveHeapIdx h = 4133 := bveHeapIdx_m8 hcap16'
  have hm0_g : GMem hp h vs vs.lit_mark vs.scratch_buf R m0 := hm0
  have hm0_h : (Eq (h.At hp) ⋆ (ArrSet h bveGateM8Arrs vs ⋆ R)) m0 :=
    sep_assoc (Eq (h.At hp)) (ArrSet h bveGateM8Arrs vs) R ▸ hm0
  dsimp only [Func.wp, kissat_find_and_gate_body]
  refine ag_and <|
    ag_pol_sel fun litOff hlo =>
    ag_pol_sel fun oppOff hoo =>
    ag_pol_sel fun litMask hlmk =>
    ag_pol_sel fun oppMask homk => ?_
  change litOff = if (lit &&& 1#32) ≠ 0#32 then 2001#32 else 0#32 at hlo
  change oppOff = if (lit &&& 1#32) ≠ 0#32 then 0#32 else 2001#32 at hoo
  change litMask = if (lit &&& 1#32) ≠ 0#32 then 4066#32 else 4002#32 at hlmk
  change oppMask = if (lit &&& 1#32) ≠ 0#32 then 4002#32 else 4066#32 at homk
  have hlo_cases : litOff = 0#32 ∨ litOff = 2001#32 := by
    rw [hlo]; by_cases hp1 : (lit &&& 1#32) ≠ 0#32
    · exact Or.inr (ite_eq_left hp1)
    · exact Or.inl (ite_eq_right hp1)
  have hoo_cases : oppOff = 0#32 ∨ oppOff = 2001#32 := by
    rw [hoo]; by_cases hp1 : (lit &&& 1#32) ≠ 0#32
    · exact Or.inl (ite_eq_left hp1)
    · exact Or.inr (ite_eq_right hp1)
  have hlm_k : litMask = 4002#32 ∨ litMask = 4066#32 := by
    rw [hlmk]; by_cases hp1 : (lit &&& 1#32) ≠ 0#32
    · exact Or.inr (ite_eq_left hp1)
    · exact Or.inl (ite_eq_right hp1)
  have hom_k : oppMask = 4002#32 ∨ oppMask = 4066#32 := by
    rw [homk]; by_cases hp1 : (lit &&& 1#32) ≠ 0#32
    · exact Or.inl (ite_eq_left hp1)
    · exact Or.inr (ite_eq_right hp1)
  have hlo_bd : litOff.toNat + lit_n.toNat ≤ 4002 := ag_off_bd hlo_cases hln_le
  have hoo_bd : oppOff.toNat + opp_n.toNat ≤ 4002 := ag_off_bd hoo_cases hon_le
  have hlo_iff : (if (lit &&& 1#32) ≠ 0#32 then gatesM8.half else 0) = litOff.toNat := by
    rw [hlo]; by_cases hp1 : (lit &&& 1#32) ≠ 0#32
    · rw [ite_eq_left hp1, ite_eq_left hp1]; rfl
    · rw [ite_eq_right hp1, ite_eq_right hp1]; rfl
  have ho_ok' : ∀ j < opp_n.toNat,
      GateBinEntryOk h.cur_vars.toNat (vs.scratch_buf[oppOff.toNat + j]?.getD 0#32) := by
    intro j hj hbin; have h1 := ho_ok j hj; rw [hoo] at hbin ⊢
    by_cases hp1 : (lit &&& 1#32) ≠ 0#32
    · rw [ite_eq_left hp1] at h1 hbin ⊢; exact ag_gateEntry_bin_lt h1 hbin
    · rw [ite_eq_right hp1] at h1 hbin ⊢; exact ag_gateEntry_bin_lt h1 hbin
  refine ag_ld_hdr (by decide) (FullHdr.slice_arena h) hm0_h <|
    ag_ld_hdr (by decide) (FullHdr.slice_scratch_buf h) hm0_h <|
    ag_ld_hdr (by decide) (FullHdr.slice_lit_mark h) hm0_h <|
    ag_ld_hdr (by decide) (FullHdr.slice_values h) hm0_h <|
    ag_ld_hdr (by decide) (FullHdr.slice_arena_cap h) hm0_h <| ag_trunc <|
    ag_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hm0_h <| ag_trunc <|
    wp_while_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32 × List (BitVec 8))
      (fun st => (st.1, st.2.1, ())) (fun st => opp_n.toNat - st.2.1.toNat)
      (fun st m1 => st.2.2.length = vs.lit_mark.length ∧ st.2.1.toNat ≤ opp_n.toNat ∧
        OppMarked vs.scratch_buf oppOff opp_n 0 st.2.2 ∧ GMem hp h vs st.2.2 vs.scratch_buf R m1)
      (fun _ hJ => head_wp_jump rfl rfl (hJ (0#32, 0#32, vs.lit_mark) m0
        ⟨rfl, Nat.zero_le _, fun x hx hnz => absurd (hlm_clr x hx) hnz, hm0_g⟩)) ?_
  rintro _ ⟨marked, j, lm1⟩ m1 ⟨hlm1, hj_le, hmk1, hm1⟩ ih1
  rw [Blocks.get_here]; dsimp only at hlm1 hj_le hmk1 hm1 ⊢
  refine ag_jnz_ult (fun hj_lt => ?_) (fun _ => ?_)
  · have hoj_lt : oppOff.toNat + j.toNat < 4002 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) hoo_bd
    have hoj_add : (oppOff + j).toNat = oppOff.toNat + j.toNat :=
      ag_add32 (Nat.lt_trans hoj_lt (by decide))
    have hoj_sc : oppOff.toNat + j.toNat < vs.scratch_buf.length :=
      Nat.lt_of_lt_of_le (Nat.lt_trans hoj_lt (by decide)) hscr_ge
    let w1 := vs.scratch_buf[oppOff.toNat + j.toNat]'hoj_sc
    have hw1_eq : vs.scratch_buf[oppOff.toNat + j.toNat]?.getD 0#32 = w1 :=
      getElem?_getD_eq _ hoj_sc 0#32
    have hj1 : (j + 1#32).toNat = j.toNat + 1 := ag_add1_lt hj_lt
    exact ag_add_vv <| ag_wp_ld32 (gmem_ld_scr hoj_sc hm1) hoj_add <|
      wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8)) (fun st => (st.1, ()))
        (fun st mj => st.2.length = vs.lit_mark.length ∧
          OppMarked vs.scratch_buf oppOff opp_n 0 st.2 ∧ GMem hp h vs st.2 vs.scratch_buf R mj)
        (fun _ st mj ⟨hlm1', hmk1', hmj⟩ =>
          ag_add_vi <| head_wp_jump rfl rfl <|
            ih1 (st.1, j + 1#32, st.2) mj
              (by dsimp only; rw [hj1]; exact Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _))
              ⟨hlm1', hj1 ▸ hj_lt, hmk1', hmj⟩)
        (fun _ hJ1 => ag_and <| ag_jnz_ne
          (fun hbin => ag_and <| wp_unroll_group fun J2 hJ2 => by
            have hbin' : w1 &&& 2147483648#32 ≠ 0#32 := hbin
            have hot_lt : (w1 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat :=
              hw1_eq ▸ ho_ok' j.toNat hj_lt <| hw1_eq.symm ▸ hbin'
            have hot_v : (w1 &&& 0x7FFFFFFF#32).toNat < vs.values.length :=
              Nat.lt_of_lt_of_le hot_lt hcv_v
            have hot_lm : (w1 &&& 0x7FFFFFFF#32).toNat < lm1.length :=
              Nat.lt_of_lt_of_le hot_lt (hlm1 ▸ hcv_lm)
            have hskip : wp Γ Q X (.jump J2 (.var marked, ())) m1 :=
              head_wp_jump rfl rfl <| hJ2 _ _ <| head_wp_jump rfl rfl <|
                hJ1 (marked, lm1) m1 ⟨hlm1, hmk1, hm1⟩
            exact ag_wp_ld8 (gmem_ld_vals hot_v hm1) rfl <| ag_s8_jnz
              (ag_wp_ld8 (gmem_ld_lm hot_lm hm1) rfl <| ag_u8_jnz
                (ag_wp_st8 (gmem_st_lm 1#8 hot_lm hm1) rfl rfl fun m2 hm2 =>
                  ag_add_vi <| head_wp_jump rfl rfl <| hJ2 _ _ <| head_wp_jump rfl rfl <|
                    hJ1 (marked + 1#32, lm1.set (w1 &&& 0x7FFFFFFF#32).toNat 1#8) m2
                      ⟨by rw [List.length_set, hlm1],
                       lm_set_at hmk1 ⟨j.toNat, Nat.zero_le _, hj_lt,
                         hw1_eq.symm ▸ hbin, congrArg BitVec.toNat (by rw [hw1_eq])⟩, hm2⟩)
                hskip)
              hskip)
          (fun _ => head_wp_jump rfl rfl <| hJ1 (marked, lm1) m1 ⟨hlm1, hmk1, hm1⟩))
  · refine ag_jnz_ult_i
      (fun _ => ag_clear_opp_wp rfl rfl (hlm1.symm ▸ hcv_lm) hscr_ge hoo_bd ho_ok' hmk1 hm1
        fun lm' m' hlen' hclr' hm' =>
          hQ false h { vs with lit_mark := lm' } m' (gatesBveHdrRel_refl h)
            (ag_lens_upd (ag_lens_elim hlen) ((hlen'.trans hlm1).trans hlm_len)
              (hlen .scratch_buf (by decide)))
            rfl rfl rfl rfl rfl hclr' (bveFlagsRel_refl _ _)
            (gateClausesMarkedGarb_refl _ _) rfl (fun _ _ _ => rfl) hhidx hm')
      (fun _ => ?_)
    have hlm1_mv : lm1.length = 2 * h.max_vars.toNat := hlm1.trans hlm_len
    have hac32 : (h.arena_cap.setWidth 32).toNat = h.arena_cap.toNat :=
      ag_trunc32 (Nat.lt_trans hb.arena_cap_lt (by decide))
    refine wp_while_break_state (brkTs := [i32, i32]) (lpTs := [i32])
      (β := BitVec 32 × BitVec 32 × FullHdr × ArrVals) (α := BitVec 32 × FullHdr × ArrVals)
      (fun b => (b.1, b.2.1, ()))
      (fun b mf => AndSearchInv h hp litOff lit_n vs lm1 R 0#32 b.2.2.1 b.2.2.2 mf ∧
        (b.1 ≠ 0xFFFFFFFF#32 → b.1.toNat < lit_n.toNat ∧
          (b.2.2.2.scratch_buf[litOff.toNat + b.1.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 ∧
          GateClauseOk b.2.2.2.arena h.cur_vars.toNat
            (b.2.2.2.scratch_buf[litOff.toNat + b.1.toNat]?.getD 0#32).toNat))
      (fun st => (st.1, ())) (fun st => lit_n.toNat - st.1.toNat)
      (fun st mi => AndSearchInv h hp litOff lit_n vs lm1 R st.1 st.2.1 st.2.2 mi) ?_ ?_
      (fun _ _ _ hL => head_wp_jump rfl rfl <| hL (0#32, h, vs) m1
        ⟨Nat.zero_le _, gatesBveHdrRel_refl h, hlen, rfl, rfl, rfl, rfl, rfl,
         bveFlagsRel_refl _ _, gateClausesMarkedGarb_refl _ _, scrFrame_refl _ _ _, hhidx, hm1⟩)
    · rintro _ ⟨fi, _io, hf, vsf⟩ mf ⟨hinv_f, hfi_ok⟩
      rw [Blocks.get_here]; dsimp only at hinv_f hfi_ok ⊢
      obtain ⟨_, hrel_f, hlen_f, hv_f, hwv_f, hws_f, hqs_f, hsc_f, hfl_f, hgarb_f, hfr_f,
        hhidx_f, hmf⟩ := hinv_f
      obtain ⟨_, _, hmv_f, _, hsc_cap_f, _, har_f, hv_ptr_f, hlm_ptr_f, hscr_f⟩ :=
        ag_hdrRel_fields hrel_f
      have hscr_f_ge : 16384 ≤ vsf.scratch_buf.length := hfr_f.1.symm ▸ hscr_ge
      have ho_ok_f : ∀ j < opp_n.toNat,
          GateBinEntryOk h.cur_vars.toNat (vsf.scratch_buf[oppOff.toNat + j]?.getD 0#32) := by
        intro j hj; have hlt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hoo_bd
        rw [hfr_f.2 _ (Nat.lt_of_lt_of_le (Nat.lt_trans hlt (by decide)) hscr_ge)
          (Or.inl (Nat.lt_trans hlt (by decide)))]
        exact ho_ok' j hj
      have hmk1_f : OppMarked vsf.scratch_buf oppOff opp_n 0 lm1 := fun x hx hnz => by
        obtain ⟨t, ht0, ht, hbin, hxt⟩ := hmk1 x hx hnz
        have hlt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _) hoo_bd
        have heq := hfr_f.2 (oppOff.toNat + t)
          (Nat.lt_of_lt_of_le (Nat.lt_trans hlt (by decide)) hscr_ge)
          (Or.inl (Nat.lt_trans hlt (by decide)))
        exact ⟨t, ht0, ht, heq.symm ▸ hbin, heq.symm ▸ hxt⟩
      exact ag_jnz_eq
        (fun _ => ag_clear_opp_wp hscr_f hlm_ptr_f (hlm1.symm ▸ hcv_lm) hscr_f_ge hoo_bd
          ho_ok_f hmk1_f hmf fun lm' m' hlen' hclr' hm' =>
            hQ false hf { vsf with lit_mark := lm' } m' hrel_f
              (ag_lens_upd (ag_lens_elim hlen_f) ((hlen'.trans hlm1_mv).trans (by rw [hmv_f]))
                (hlen_f .scratch_buf (by decide)))
              hv_f hwv_f hws_f hqs_f hsc_f hclr' hfl_f (hlo_iff ▸ hgarb_f) hfr_f.1
              (fun i hi hor => hfr_f.2 i hi (by
                dsimp only [gatesM8] at hor; rw [hhidx_eq] at hor
                exact hor.elim (fun h => Or.inl (Nat.lt_trans h (by decide)))
                  fun ⟨_, hne⟩ => (Nat.lt_or_ge i 4133).elim Or.inl fun hge =>
                    Or.inr (Nat.lt_of_le_of_ne hge hne.symm)))
              hhidx_f hm')
        (fun hfi_ne => by
          obtain ⟨hfi_lt, _, hcr_ok⟩ := hfi_ok hfi_ne
          exact ag_unmark_finish_wp har_f hscr_f hv_ptr_f hlm_ptr_f
            (hv_f.symm ▸ hcv_v) (hlm1.symm ▸ hcv_lm) hscr_f_ge
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hfi_lt _) hlo_bd) hoo_bd hon_le hlm_k hom_k
            (Nat.lt_of_lt_of_le hfi_lt hln_le) hcr_ok ho_ok_f hmk1_f hmf
            fun lm' scr' m' hlen' hclr' hfr' hm' => by
              have hwin := ag_scrFrame_win_elim hfr_f hfr'
              have hhidx' : (scr'[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat := by
                rw [hfr'.2 (bveHeapIdx h)
                  (by rw [hfr_f.1, hhidx_eq]; exact Nat.lt_of_lt_of_le (by decide) hscr_ge)
                  (Or.inr (by rw [hhidx_eq]; decide))]
                exact hhidx_f
              exact hQ true hf { vsf with lit_mark := lm', scratch_buf := scr' } m' hrel_f
                (ag_lens_upd (ag_lens_elim hlen_f) ((hlen'.trans hlm1_mv).trans (by rw [hmv_f]))
                  ((hfr'.1.trans (hfr_f.1.trans hscr_len)).trans (by rw [hsc_cap_f])))
                hv_f hwv_f hws_f hqs_f hsc_f hclr' hfl_f (hlo_iff ▸ hgarb_f) hwin.1
                (fun i hi hor => hwin.2 i hi (by
                  dsimp only [gatesM8] at hor; rw [hhidx_eq] at hor; exact hor))
                hhidx' hm')
    · rintro B2 L2 ⟨i, hi, vsi⟩ mi hB2 hL2 hinv_i
      rw [Blocks.get_here]; dsimp only at hinv_i ⊢
      obtain ⟨hi_le, hrel_i, hlen_i, hv_i, hwv_i, hws_i, hqs_i, hsc_i, hfl_i, hgarb_i, hfr_i,
        hhidx_i, hmi⟩ := hinv_i
      obtain ⟨_, _, _, hac_i, _, _, har_i, _, _, hscr_i⟩ := ag_hdrRel_fields hrel_i
      have har_i_len : vsi.arena.length = h.arena_cap.toNat :=
        (hlen_i .arena (by decide)).trans (by rw [expectedArrLen, hac_i])
      have hscr_i_ge : 16384 ≤ vsi.scratch_buf.length := hfr_i.1.symm ▸ hscr_ge
      refine ag_jnz_ult (fun hi_lt => ?_)
        (fun _ => head_wp_jump rfl rfl <| hB2 (0xFFFFFFFF#32, i, hi, vsi) mi
          ⟨⟨Nat.zero_le _, hrel_i, hlen_i, hv_i, hwv_i, hws_i, hqs_i, hsc_i, hfl_i, hgarb_i,
            hfr_i, hhidx_i, hmi⟩, fun hbad => absurd rfl hbad⟩)
      have hlo_lt : litOff.toNat + i.toNat < 4002 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hlo_bd
      have hlo_add : (litOff + i).toNat = litOff.toNat + i.toNat :=
        ag_add32 (Nat.lt_trans hlo_lt (by decide))
      have hlo_sc : litOff.toNat + i.toNat < vsi.scratch_buf.length :=
        Nat.lt_of_lt_of_le (Nat.lt_trans hlo_lt (by decide)) hscr_i_ge
      let w := vsi.scratch_buf[litOff.toNat + i.toNat]'hlo_sc
      have hw_cur : vsi.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w :=
        getElem?_getD_eq _ hlo_sc 0#32
      have hw_orig : vs.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w := by
        rw [← hfr_i.2 _ (hfr_i.1 ▸ hlo_sc) (Or.inl (Nat.lt_trans hlo_lt (by decide))), hw_cur]
      have hi1 : (i + 1#32).toNat = i.toNat + 1 := ag_add1_lt hi_lt
      have hinv_next : AndSearchInv h hp litOff lit_n vs lm1 R (i + 1#32) hi vsi mi :=
        ⟨hi1 ▸ hi_lt, hrel_i, hlen_i, hv_i, hwv_i, hws_i, hqs_i, hsc_i, hfl_i, hgarb_i,
         hfr_i, hhidx_i, hmi⟩
      refine ag_add_vv <| ag_wp_ld32 (hscr_i ▸ gmem_ld_scr hlo_sc hmi) hlo_add <|
        wp_join_state (ts := [i32]) (α := BitVec 32 × FullHdr × ArrVals) (fun st => (st.1, ()))
          (fun st mn => AndSearchInv h hp litOff lit_n vs lm1 R (i + 1#32) st.2.1 st.2.2 mn)
          (fun _ st mn inv_j => ag_add_vi <| head_wp_jump rfl rfl <|
            hL2 (i + 1#32, st.2.1, st.2.2) mn
              (by dsimp only; rw [hi1]; exact Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _)) inv_j)
          (fun Js2 hJs2 =>
            have hskip : wp Γ Q X (.jump Js2 (Arg.imm 4294967295, ())) mi :=
              head_wp_jump rfl rfl <| hJs2 (4294967295#32, hi, vsi) mi hinv_next
            ag_and <| ag_jnz_eq
              (fun hw_nb => ag_zext <| ag_add_vi <| ag_zext <| ag_jnz_ult
                (fun hw2_lt64 => by
                  have hw2_lt : w.toNat + 2 < vsi.arena.length := by
                    change (BitVec.setWidth 64 w + 2#64).toNat < _ at hw2_lt64
                    rw [ag_u32_add2, zext32_toNat, hac32, ← har_i_len] at hw2_lt64; exact hw2_lt64
                  have hw_lt : w.toNat < vsi.arena.length :=
                    Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) hw2_lt
                  exact ag_wp_ld32 (har_i ▸ gmem_ld_ar hw_lt hmi) rfl <|
                    ag_and <| ag_jnz_eq
                      (fun _ => ag_wp_ld32_add2 (har_i ▸ gmem_ld_ar hw2_lt hmi) <|
                        ag_search_cand_wp hElim hb hcap16' hlay hlen hlm1_mv hlo_bd hi_lt
                          ⟨hi_le, hrel_i, hlen_i, hv_i, hwv_i, hws_i, hqs_i, hsc_i, hfl_i,
                           hgarb_i, hfr_i, hhidx_i, hmi⟩
                          hw_nb hw2_lt rfl hw_orig
                          (fun fi io mf ⟨hf, vsf, h1, h2⟩ => hB2 (fi, io, hf, vsf) mf ⟨h1, h2⟩)
                          (fun r mn ⟨hj, vsj, h1⟩ => hJs2 (r, hj, vsj) mn h1))
                      (fun _ => hskip))
                (fun _ => hskip))
              (fun _ => hskip))

end LeanQbe.T.Examples.Kissat.Proofs.Gates
