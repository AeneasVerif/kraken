/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.InstCalls
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-!
# WP Soundness Proof for `kissat_vivify_instantiate` (`Proofs.Vivify.kissat_vivify_instantiate`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Internal.Sat Std.ExtHashMap open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open LeanQbe.T.FC.Ext open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Tiers open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward open LeanQbe.T.Examples.Kissat.Proofs.Common

private def InstHdrBox (hp : BitVec 64) (h : FullHdr) : Mem 64 → Prop := Eq (h.At hp)

private theorem instHdrBox_eq (hp : BitVec 64) (h : FullHdr) :
    InstHdrBox hp h = Eq (h.At hp) := rfl

private def InstArTailBox (hp : BitVec 64) (h : FullHdr) (e : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array64 (hp - 2304#64) e ⋆ ArrSet h instRestAr vs ⋆ R)

private theorem instArTail_box {hp ar_ptr : BitVec 64} {h : FullHdr} {ar : List (BitVec 32)}
    {e : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) ar_ptr ar ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h instRestAr vs ⋆ R)) m) :
    (array (t := i32) ar_ptr ar ⋆ InstArTailBox hp h e vs R) m := by
  fperm [InstArTailBox] hm

private theorem instArTail_unbox {hp ar_ptr : BitVec 64} {h : FullHdr} {ar : List (BitVec 32)}
    {e : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) ar_ptr ar ⋆ InstArTailBox hp h e vs R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) ar_ptr ar ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h instRestAr vs ⋆ R)) m := by
  fperm [InstArTailBox] hm

private abbrev InstPostQ (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (e0 : List (BitVec 64)) (R : Mem 64 → Prop)
    (Q : Post [i64]) : Prop :=
  ∀ (rr : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    VivRel F0 F_cur hp h0 vs0 e0 h' vs' ext' → (rr = 0#64 → h'.oom = 0#64) →
    h'.cur_level.toNat ≤ h0.cur_level.toNat →
    (rr = 0#64 ∨ rr = 1#64 ∨ rr = 2#64 ∨ rr = 20#64) → (rr = 20#64 → F0.Unsat) →
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
    Q (rr, ()) m'

private abbrev InstClauseBd (h : FullHdr) (vs : ArrVals) (c : Nat) : Prop :=
  c + 3 + arenaClauseSize vs.arena c < 2 * dimacsBound ∧
  c + 3 + arenaClauseSize vs.arena c ≤ vs.arena.length ∧
  2 ≤ arenaClauseSize vs.arena c ∧
  (∀ l ∈ arenaClauseLits vs.arena c, l < 2 * h.cur_vars.toNat) ∧
  (∀ k < arenaClauseSize vs.arena c,
    (vs.arena[c + 3 + k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
  (∀ k < arenaClauseSize vs.arena c,
    vs.arena[c + 3 + k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)

private abbrev InstKeptOk (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (c : Nat) (lit : BitVec 32) : Prop :=
  let kb := instKeptBv vs.arena vs.values vs.level lit c (arenaClauseSize vs.arena c)
  (cnfOfClauses F_cur).EntailsClause (cnfClause (kb.map BitVec.toNat)) ∧
  ((kb.map BitVec.toNat).map (· / 2)).Nodup ∧
  (∀ l ∈ kb.map BitVec.toNat, l < 2 * h.cur_vars.toNat) ∧
  h.cur_level.toNat - 1 ≤ kb.length ∧ kb.length < arenaClauseSize vs.arena c

private theorem wp_ld_hdr64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At p) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.load i64 (.var (p + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hsp := bytes_slice p h.toBytes off 8 (hblen.symm ▸ hoff) (hblen.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_of (loadVal_cell64 hm1) hk

private theorem wp_st_hdr64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h h' : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {v : Arg Val i64}
    {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At p) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At p) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v (.var (p + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hlen : off + 8 ≤ h.toBytes.length := hblen.symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := hblen.symm ▸ (by decide)
  have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [bytes_slice p h.toBytes off 8 hlen hfit, sep_assoc] at hm1
  have hsliceLen : ((h.toBytes.drop off).take 8).length = 8 :=
    List.length_take_of_le (by
      rw [List.length_drop, Nat.le_sub_iff_add_le
        (Nat.le_trans (Nat.le_add_right off 8) hlen), Nat.add_comm]; exact hlen)
  refine FC.C0Stepper.wp_store_bits_of Γ Q X 64 8 v (.var (p + BitVec.ofNat 64 off)) k m rfl
    (FC.C0Stepper.storeOk_of_sep hm1 hsliceLen (by decide)) (hk _ ?_)
  show (bytes p h'.toBytes ⋆ R) _
  rw [← hupd, bytes_slice_replace p h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]
  exact Mem.storeInt_sep (p + BitVec.ofNat 64 off) 8 ((h.toBytes.drop off).take 8) _ m
    ⟨hm1, hsliceLen⟩ v.val.toInt

private theorem wp_ld8 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {xs : List (BitVec 8)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i8 → Expr Val Cont [i64]}
    (hm : (array (t := i8) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) : wp Γ Q X (.load i8 (.var (a + i)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi; have hld := c0_load_array8 hm hi'
  rw [show xs[i.toNat]'hi' = xs[idx]'hi by congr 1] at hld; exact wp_load_of hld hk

private theorem wp_ld32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i32 → Expr Val Cont [i64]}
    (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) : wp Γ Q X (.load i32 (.var (a + i * 4#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have hld := c0_load_array (t := i32) hm hi' rfl (by decide)
  rw [show xs[i.toNat]'hi' = xs[idx]'hi by congr 1] at hld; exact wp_load_of hld hk

private theorem wp_st32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {v : Arg Val i32} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Expr Val Cont [i64]}
    (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (array (t := i32) a (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (a + i * 4#64)) k) m :=
  let hst := c0_store_array (t := i32) v.val hm (hidx ▸ hi) rfl (by decide)
  ⟨hst.1, hk _ (hidx ▸ hst.2)⟩

private theorem hdr_set_ni_id (h : FullHdr) : h.set_num_irred h.num_irred = h := by cases h; rfl
private theorem hdr_set_nr_id (h : FullHdr) : h.set_num_redundant h.num_redundant = h := by
  cases h; rfl
private theorem hdr_set_wus_wus (h : FullHdr) (a b : BitVec 64) :
    (h.set_wusable a).set_wusable b = h.set_wusable b := by cases h; rfl

private theorem bv32_zext64_add_toNat (c : BitVec 32) (d : Nat) {b : BitVec 64}
    (hbd : b.toNat = d) (hd : d < 2 ^ 32) :
    (BitVec.setWidth 64 c + b).toNat = c.toNat + d := by
  rw [BitVec.toNat_add, bv32_setWidth64_toNat, hbd,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add c.isLt hd) (by decide))]

private theorem inst_cref3_add_toNat (cref k : BitVec 32) :
    (BitVec.setWidth 64 cref + 3#64 + BitVec.setWidth 64 k).toNat = cref.toNat + 3 + k.toNat := by
  rw [BitVec.toNat_add, bv32_zext64_add_toNat cref 3 rfl (by decide), bv32_setWidth64_toNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add
      (Nat.add_lt_add cref.isLt (by decide : 3 < 2 ^ 32)) k.isLt) (by decide))]

private theorem inst_cref3_add_sub1_toNat (cref k : BitVec 32) :
    (BitVec.setWidth 64 cref + 3#64 + BitVec.setWidth 64 k - 1#64).toNat =
      cref.toNat + 3 + k.toNat - 1 := by
  have h := inst_cref3_add_toNat cref k
  rw [Lib.BvIndex.bv64_sub1_toNat
    (by rw [h]; exact Nat.add_pos_left (Nat.add_pos_right _ (by decide)) _), h]

private theorem inst_sub_lt_step {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem inst_eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hge : ¬a < b) : a = b :=
  Nat.le_antisymm hle (Nat.ge_of_not_lt hge)

private theorem inst_lt_2_30_of_dimacs {a b : Nat} (hab : a ≤ b) (hb : b < 2 * dimacsBound) :
    a < 2 ^ 30 ∧ a < 0x80000000 := by
  unfold dimacsBound at hb
  have h30 : a < 2 ^ 30 := Nat.lt_of_le_of_lt hab (Nat.lt_trans hb (by decide))
  exact ⟨h30, Nat.lt_trans h30 (by decide)⟩

private theorem inst_lit_bounds {l cv mv : Nat}
    (hl : l < 2 * cv) (hcv : cv ≤ mv) (hmv : mv < 2 * dimacsBound) :
    l < 2 * mv ∧ l / 2 < mv ∧ l < 2 ^ 31 := by
  unfold dimacsBound at hmv
  have h1 : l < 2 * mv := Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)
  have h2 : l / 2 < mv := Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hl) hcv
  exact ⟨h1, h2, Nat.lt_trans h1
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv (by decide : 0 < 2)) (by decide))⟩

private theorem inst_bv32_ne_ff_of_lt {x : BitVec 32} {cv mv : Nat}
    (hx : x.toNat < 2 * cv) (hcv : cv ≤ mv) (hmv : mv < 2 * dimacsBound) :
    x ≠ 0xFFFFFFFF#32 := fun heq => by
  have h31 := (inst_lit_bounds hx hcv hmv).2.2
  rw [heq] at h31; exact absurd h31 (by decide)

private theorem inst_clause_idx_bounds {c sz len : Nat} (hbd : c + 3 + sz ≤ len) (hsz : 2 ≤ sz) :
    c < len ∧ c + 1 < len ∧ c + 2 < len ∧ c + 3 < len ∧ c + 4 < len ∧ 0 < sz ∧ 1 < sz := by
  have h5 : c + 5 ≤ len :=
    Nat.le_trans (show c + 3 + 2 ≤ c + 3 + sz from Nat.add_le_add_left hsz (c + 3)) hbd
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h5,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) c) h5,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) c) h5,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) c) h5,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) c) h5,
    Nat.lt_of_lt_of_le (by decide) hsz,
    Nat.lt_of_lt_of_le (by decide) hsz⟩

private theorem inst_disj_out {F_cur : List (List Nat)} {cv al c r nsz : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv al ar)
    (hc : c ∈ arenaClauseRefs ar al) (hr : r ∈ arenaClauseRefs ar al) (hrc : r ≠ c)
    (hsz : arenaClauseSize ar c = nsz)
    (hout : ∀ i, i < c + 3 ∨ c + 3 + nsz ≤ i → ar'[i]? = ar[i]?)
    {j : Nat} (hj1 : r ≤ j) (hj2 : j < r + 3 + arenaClauseSize ar r) :
    ar'[j]? = ar[j]? := by
  have hwc := ha.refs_wf c hc; have hwr := ha.refs_wf r hr
  rcases Forward.arenaRefs_disjoint hc hr (Ne.symm hrc) with h1 | h2
  · exact hout j (Or.inr (Nat.le_trans (hsz ▸ hwc.2.2.1) (Nat.le_trans h1 hj1)))
  · exact hout j (Or.inl (Nat.lt_trans (Nat.lt_of_lt_of_le hj2 (Nat.le_trans hwr.2.2.1 h2))
      (Nat.lt_add_of_pos_right (by decide))))

private theorem inst_first_two_ne {al c : Nat} {ar : List (BitVec 32)}
    (hnd : ArenaVarsNodup al ar) (href : c ∈ arenaClauseRefs ar al)
    (hng : arenaClauseGarb ar c = false) (hbd : c + 3 + arenaClauseSize ar c ≤ ar.length)
    (hsz : 2 ≤ arenaClauseSize ar c) (hl3 : c + 3 < ar.length) (hl4 : c + 4 < ar.length) :
    ar[c + 3]'hl3 ≠ ar[c + 4]'hl4 := fun heq => by
  have hnd_v := hnd c href hng
  have h01 := inst_clause_idx_bounds hbd hsz
  have hlen : ((arenaClauseLits ar c).map (· / 2)).length = arenaClauseSize ar c := by
    unfold arenaClauseLits
    rw [List.length_map, List.length_map, List.length_take, List.length_drop,
      Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm _ (c + 3) ▸ hbd))]
  have hi0 : 0 < ((arenaClauseLits ar c).map (· / 2)).length := hlen ▸ h01.2.2.2.2.2.1
  have hi1 : 1 < ((arenaClauseLits ar c).map (· / 2)).length := hlen ▸ h01.2.2.2.2.2.2
  have hg0 : ((arenaClauseLits ar c).map (· / 2))[0]'hi0 = (ar[c + 3]'hl3).toNat / 2 := by
    simp only [arenaClauseLits, List.getElem_map, List.getElem_take, List.getElem_drop,
      Nat.add_zero]
  have hg1 : ((arenaClauseLits ar c).map (· / 2))[1]'hi1 = (ar[c + 4]'hl4).toNat / 2 := by
    simp only [arenaClauseLits, List.getElem_map, List.getElem_take, List.getElem_drop]
  exact ((List.nodup_iff_pairwise_ne.mp hnd_v |> List.pairwise_iff_getElem.mp)
    0 1 hi0 hi1 (by decide)) (by rw [hg0, hg1, heq])

private theorem inst_arrLensOk_set_flags {h : FullHdr} {vs : ArrVals} {fl : List (BitVec 32)}
    (hlen : ArrLensOk h vivFullArrs vs) (hfl : fl.length = vs.flags.length) :
    ArrLensOk h vivFullArrs { vs with flags := fl } :=
  viv_arrLensOk_with_tag hlen fun a _ => by
    cases a <;> simp only [arrset_simp] <;> first | rfl | exact hfl

private theorem inst_arrLensOk_set_glue {h : FullHdr} {vs : ArrVals} {gu : List (BitVec 32)}
    (hlen : ArrLensOk h vivFullArrs vs) (hgu : gu.length = vs.glue_used.length) :
    ArrLensOk h vivFullArrs { vs with glue_used := gu } :=
  viv_arrLensOk_with_tag hlen fun a _ => by
    cases a <;> simp only [arrset_simp] <;> first | rfl | exact hgu

private theorem inst_unowned_ar (vs : ArrVals) (ar : List (BitVec 32)) :
    ∀ a, a ∉ vivFullArrs → ({ vs with arena := ar } : ArrVals) a = vs a :=
  fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha

private theorem inst_unowned_fl_commit (vs : ArrVals) (fl : List (BitVec 32)) :
    ∀ a, a ∉ vivCommitArrs → ({ vs with flags := fl } : ArrVals) a = vs a :=
  fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha

private theorem inst_restAr_set (h : FullHdr) (vs : ArrVals) (ar : List (BitVec 32)) :
    ArrSet h instRestAr { vs with arena := ar } = ArrSet h instRestAr vs :=
  ArrSet.congr_vals fun a ha => by
    cases a <;> first | rfl | (exfalso; revert ha; decide)

private theorem inst_vs_watch3_unowned (vs : ArrVals) (wv ws wso : List (BitVec 32)) :
    ∀ a, a ∉ vivFullArrs →
      ({ vs with watch_vec := wv, watch_stk := ws, wsort := wso } : ArrVals) a = vs a :=
  fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha

private theorem inst_kp_false_lvl0 {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    {lit cl v : BitVec 32} (hdom : vals[cl.toNat]?.getD 0#8 = 0#8 ∨
      vals[cl.toNat]?.getD 0#8 = 1#8 ∨ vals[cl.toNat]?.getD 0#8 = 0xFF#8)
    (heq : v = cl) (hv : cl.toNat < vals.length) (hl : cl.toNat / 2 < lvl.length)
    (hs : (BitVec.signExtend 32 (vals[v.toNat]'(by rw [heq]; exact hv))).slt 0#32 = true)
    (hl0 : (lvl[v.toNat / 2]'(by rw [heq]; exact hl)) = 0#32) :
    instKeepPred vals lvl lit cl = false := by
  subst v
  have hv_ff := (inst_bv8_sext32_slt0_iff hdom).mp
    (by rwa [List.getElem?_eq_getElem hv, Option.getD_some])
  have hl_get : (lvl[cl.toNat / 2]?.getD 0#32).toNat = 0 := by
    rw [List.getElem?_eq_getElem hl, Option.getD_some, hl0]; rfl
  unfold instKeepPred; simp [hv_ff, hl_get]

private theorem inst_kp_true_lvl_ne {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    {lit cl v : BitVec 32} (hdom : vals[cl.toNat]?.getD 0#8 = 0#8 ∨
      vals[cl.toNat]?.getD 0#8 = 1#8 ∨ vals[cl.toNat]?.getD 0#8 = 0xFF#8)
    (hne : ¬cl = lit) (heq : v = cl) (hv : cl.toNat < vals.length)
    (hl : cl.toNat / 2 < lvl.length)
    (hs : (BitVec.signExtend 32 (vals[v.toNat]'(by rw [heq]; exact hv))).slt 0#32 = true)
    (hl_ne : ¬(lvl[v.toNat / 2]'(by rw [heq]; exact hl)) = 0#32) :
    instKeepPred vals lvl lit cl = true := by
  subst v
  have hv_ff := (inst_bv8_sext32_slt0_iff hdom).mp
    (by rwa [List.getElem?_eq_getElem hv, Option.getD_some])
  have hl_ne' : (lvl[cl.toNat / 2]?.getD 0#32).toNat ≠ 0 := by
    rw [List.getElem?_eq_getElem hl, Option.getD_some]
    intro h0; exact hl_ne (BitVec.eq_of_toNat_eq h0)
  unfold instKeepPred; simp [hne, hv_ff, hl_ne']

private theorem inst_kp_true_nslt {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    {lit cl v : BitVec 32} (hdom : vals[cl.toNat]?.getD 0#8 = 0#8 ∨
      vals[cl.toNat]?.getD 0#8 = 1#8 ∨ vals[cl.toNat]?.getD 0#8 = 0xFF#8)
    (hne : ¬cl = lit) (heq : v = cl) (hv : cl.toNat < vals.length)
    (hcf : (BitVec.signExtend 32 (vals[v.toNat]'(by rw [heq]; exact hv))).slt 0#32 = false) :
    instKeepPred vals lvl lit cl = true := by
  subst v
  have hvv := inst_bv8_sext32_slt0_iff hdom
  rw [List.getElem?_eq_getElem hv, Option.getD_some] at hvv
  have hv_nff : vals[cl.toNat]?.getD 0#8 ≠ 0xFF#8 := by
    rw [List.getElem?_eq_getElem hv, Option.getD_some]
    intro heqv; exact absurd (hcf.symm.trans (hvv.mpr heqv)) (by decide)
  unfold instKeepPred; simp [hne, hv_nff]

/-! ## 4. Extracted Sub-Expressions (`SubExpr` v2) & Branch A/B WP Sub-Proofs -/

private c0_subexpr_slice! instEntrySlice from kissat_vivify_instantiate_body at []
  cut [k_asn at [to_jnz 3, jnzF, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz 2, jnzF,
    letSkip, loadSkip, letSkip, loadSkip, letSkip 3, loadSkip, letSkip, storeSkip,
    letSkip 2, storeSkip, letSkip, storeSkip, callSkip]]
private c0_subexpr! instPostAssignSub from kissat_vivify_instantiate_body at
  [to_jnz 3, jnzF, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz 2, jnzF,
   letSkip, loadSkip, letSkip, loadSkip, letSkip 3, loadSkip, letSkip, storeSkip,
   letSkip 2, storeSkip, letSkip, storeSkip, callSkip]
private c0_subexpr! instPropTailSub from instPostAssignSub at [to_call "kissat_propagate_ignore"]
private c0_subexpr! instPostPropSub from instPropTailSub at [to_jnz 2, jnzF, to_load 2]
private c0_subexpr_slice! instPostPropSlice from instPostPropSub at []
  cut [k_bin at [to_jnz, jnzT], k_shr at [to_jnz, jnzF, to_call "kissat_unwatch_large"]]
private c0_subexpr! instBranchBinSub from instPostPropSub at [to_jnz, jnzT]
private c0_subexpr_slice! instBinLoopSub from instBranchBinSub at []
  cut [K at [body 0, to_jnz, jnzF]]
private c0_subexpr! instBinTailSub from instBranchBinSub at [body 0, to_jnz, jnzF]
private c0_subexpr! instBinDecrGarbTailSub from instBinTailSub at [to_group]
private c0_subexpr! instBranchShrinkSub from instPostPropSub at
  [to_jnz, jnzF, to_call "kissat_unwatch_large"]
private c0_subexpr_slice! instBranchShrinkSlice from instBranchShrinkSub at []
  cut [k_flt at [to_group, body 0]]
private c0_subexpr_slice! instFilterLoopSub from instBranchShrinkSub at [to_group, body 0]
  cut [K at [body 0, to_jnz, jnzF]]
private c0_subexpr! instShrinkCommitSub from instBranchShrinkSub at
  [to_group, body 0, body 0, to_jnz, jnzF]
private c0_subexpr! instShrinkTailSub from instShrinkCommitSub at
  [to_group, body 0, body 0, to_group, body 0]
private c0_subexpr! instPushTwoSub from instShrinkTailSub at
  [to_call "kissat_vivify_best_watch_slice" 2, callSkip]

private theorem inst_bin_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {hp ar_ptr val_ptr
      lvl_ptr : BitVec 64} {cref old_sz lit : BitVec 32} {h : FullHdr} {ar : List (BitVec 32)}
      {vals : List (BitVec 8)} {lvl : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {K :
      Val i32 → Val i32 → Val i32 → Expr Val Cont [i64]} (hcv : h.cur_vars.toNat ≤
      h.max_vars.toNat) (hmv : h.max_vars.toNat < 2 * dimacsBound) (har_bd : cref.toNat + 3 +
      old_sz.toNat ≤ ar.length) (_har_max : cref.toNat + 3 + old_sz.toNat < 2 * dimacsBound)
      (hvals_len : vals.length = 2 * h.max_vars.toNat) (hlvl_len : lvl.length =
      h.max_vars.toNat) (hlits_lt : ∀ k < old_sz.toNat, (ar[cref.toNat + 3 + k]?.getD
      0#32).toNat < 2 * h.cur_vars.toNat) (hdom : ∀ q < 2 * h.cur_vars.toNat, vals[q]?.getD
      0#8 = 0#8 ∨ vals[q]?.getD 0#8 = 1#8 ∨ vals[q]?.getD 0#8 = 0xFF#8) (hle2 : (instKeptBv ar
      vals lvl lit cref.toNat old_sz.toNat).length ≤ 2) (hm : (Eq (h.At hp) ⋆ array (t := i32)
      ar_ptr ar ⋆ array (t := i8) val_ptr vals ⋆ array (t := i32) lvl_ptr lvl ⋆ R) m) (hK : ∀
      (b0 b1 ki : BitVec 32), ki.toNat = old_sz.toNat → (instKeptBv ar vals lvl lit cref.toNat
      old_sz.toNat = [] → b0 = 0xFFFFFFFF#32 ∧ b1 = 0xFFFFFFFF#32) → (∀ x, instKeptBv ar vals
      lvl lit cref.toNat old_sz.toNat = [x] → b0 = x ∧ b1 = 0xFFFFFFFF#32) → (∀ x y,
      instKeptBv ar vals lvl lit cref.toNat old_sz.toNat = [x, y] → b0 = x ∧ b1 = y) → wp Γ Q
      X (K b0 b1 ki) m) : wp Γ Q X (instBinLoopSub cref val_ptr lvl_ptr lit ar_ptr old_sz K) m := by
  rw [← instHdrBox_eq] at hm
  have hx_ne : ∀ i ≤ old_sz.toNat, ∀ z ∈ instKeptBv ar vals lvl lit cref.toNat i,
      z ≠ 0xFFFFFFFF#32 := by
    intro i hi z hz; unfold instKeptBv at hz
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hz).1
    exact inst_bv32_ne_ff_of_lt (hlits_lt j (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hi)) hcv hmv
  refine wp_loop_inv (ts := [i32, i32, i32])
    (fun (b0, b1, ki, ()) mo => mo = m ∧ ki.toNat ≤ old_sz.toNat ∧
      (instKeptBv ar vals lvl lit cref.toNat ki.toNat = [] →
        b0 = 0xFFFFFFFF#32 ∧ b1 = 0xFFFFFFFF#32) ∧
      (∀ x, instKeptBv ar vals lvl lit cref.toNat ki.toNat = [x] → b0 = x ∧ b1 = 0xFFFFFFFF#32) ∧
      (∀ x y, instKeptBv ar vals lvl lit cref.toNat ki.toNat = [x, y] → b0 = x ∧ b1 = y))
    (fun (_, _, ki, ()) _ => old_sz.toNat - ki.toNat)
    (fun J hJ => hJ (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, ()) m
      ⟨rfl, Nat.zero_le _, fun _ => ⟨rfl, rfl⟩,
       fun x hx => absurd hx (by simp [instKeptBv]),
       fun x y hxy => absurd hxy (by simp [instKeptBv])⟩)
    (fun J (b0, b1, ki, ()) mo ⟨hm_eq, hki, h1, h2, h3⟩ hrec => ?_)
  subst mo
  rw [Blocks.get_here]; dsimp only [dfv]
  c0_hfast_nogrp_nobound
  · have hlt_ki : ki.toNat < old_sz.toNat := by assumption
    have har_i : cref.toNat + 3 + ki.toNat < ar.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt_ki _) har_bd
    refine wp_ld32 (by fperm hm) (inst_cref3_add_toNat cref ki) har_i ?_
    let cl := ar[cref.toNat + 3 + ki.toNat]'har_i
    have hcl_get : ar[cref.toNat + 3 + ki.toNat]?.getD 0#32 = cl := by
      rw [List.getElem?_eq_getElem har_i, Option.getD_some]
    have hcl_lt : cl.toNat < 2 * h.cur_vars.toNat := by
      have := hlits_lt ki.toNat hlt_ki; rwa [hcl_get] at this
    have hcl_b := inst_lit_bounds hcl_lt hcv hmv
    have hcl_v : cl.toNat < vals.length := hvals_len ▸ hcl_b.1
    have hcl_l2 : cl.toNat / 2 < lvl.length := hlvl_len ▸ hcl_b.2.1
    have hki1 : (ki + 1#32).toNat = ki.toNat + 1 :=
      Lib.BvIndex.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt_ki) old_sz.isLt)
    refine wp_join_group (ts := [i32, i32]) (fun (b0', b1', ()) mo => mo = m ∧
        (instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1) = [] →
          b0' = 0xFFFFFFFF#32 ∧ b1' = 0xFFFFFFFF#32) ∧
        (∀ x, instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1) = [x] →
          b0' = x ∧ b1' = 0xFFFFFFFF#32) ∧
        (∀ x y, instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1) = [x, y] →
          b0' = x ∧ b1' = y))
      (fun _ (b0', b1', ()) mo ⟨hmo_eq, hn1, hn2, hn3⟩ => by
        subst mo; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        exact hrec (b0', b1', ki + 1#32, ()) m
          (by dsimp only; rw [hki1]; exact inst_sub_lt_step hlt_ki)
          (by dsimp only; rw [hki1]; exact ⟨rfl, Nat.succ_le_of_lt hlt_ki, hn1, hn2, hn3⟩))
      (fun _ hJs => ?_)
    have hsucc := instKeptBv_succ ar vals lvl lit cref.toNat ki.toNat
    rw [hcl_get] at hsucc
    have hle_succ : (instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1)).length ≤ 2 :=
      Nat.le_trans (instKeptBv_mono_len ar vals lvl lit cref.toNat (Nat.succ_le_of_lt hlt_ki)) hle2
    c0_hfast_nogrp_nobound
    · have hcl_ne : ¬cl = lit := by assumption
      refine wp_join0 (fun mo => mo = m ∧ instKeepPred vals lvl lit cl = true)
        (fun _ mo ⟨hmo, hkp⟩ => by
          subst mo; rw [Blocks.get_here]; dsimp only
          dsimp only at hsucc; simp only [hkp, ↓reduceIte] at hsucc
          have hstep := inst_bin_step_inv (hx_ne ki.toNat hki) h1 h2 h3
            (by rw [← hsucc]; exact hle_succ)
          dsimp only at hstep
          refine wp_join_group (ts := [i32, i32]) (fun (b0', b1', ()) mo => mo = m ∧
              (instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1) = [] →
                b0' = 0xFFFFFFFF#32 ∧ b1' = 0xFFFFFFFF#32) ∧
              (∀ x, instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1) = [x] →
                b0' = x ∧ b1' = 0xFFFFFFFF#32) ∧
              (∀ x y, instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1) = [x, y] →
                b0' = x ∧ b1' = y))
            (fun _ (b0', b1', ()) mo ⟨hmo, a1, a2, a3⟩ => by
              subst mo; rw [Blocks.get_here]; exact hJs (b0', b1', ()) m ⟨rfl, a1, a2, a3⟩)
            (fun _ hJu => by
              c0_hfast_nogrp_nobound
              · have heqb : b0 = 0xFFFFFFFF#32 := by assumption
                rw [ite_eq_left heqb, ite_eq_left heqb] at hstep
                exact hJu (cl, b1, ()) m (by dsimp only; rw [hsucc]; exact ⟨rfl, hstep⟩)
              · have hneb : ¬b0 = 0xFFFFFFFF#32 := by assumption
                rw [ite_eq_right hneb, ite_eq_right hneb] at hstep
                exact hJu (b0, cl, ()) m (by dsimp only; rw [hsucc]; exact ⟨rfl, hstep⟩)))
        (fun _ hJk => ?_)
      c0_hfast_nogrp_nobound
      refine wp_ld8 (by fperm hm) (bv32_setWidth64_toNat cl) hcl_v ?_
      c0_hfast_nogrp_nobound
      · refine wp_ld32 (idx := cl.toNat / 2) (by fperm hm)
          (by rw [bv32_setWidth64_toNat]; exact bv32_lshr1_toNat cl) hcl_l2 ?_
        c0_hfast_nogrp_nobound
        · have hkp_f := inst_kp_false_lvl0 (lit := lit) (hdom cl.toNat hcl_lt) rfl hcl_v hcl_l2
            (by assumption) (by assumption)
          dsimp only at hsucc; simp only [hkp_f, Bool.false_eq_true, ↓reduceIte] at hsucc
          exact hJs (b0, b1, ()) m (by dsimp only; rw [hsucc]; exact ⟨rfl, h1, h2, h3⟩)
        · exact hJk m ⟨rfl, inst_kp_true_lvl_ne (hdom cl.toNat hcl_lt) hcl_ne rfl hcl_v hcl_l2
            (by assumption) (by assumption)⟩
      · exact hJk m ⟨rfl, inst_kp_true_nslt (hdom cl.toNat hcl_lt) hcl_ne rfl hcl_v (by assumption)⟩
    · have hcl_eq : cl = lit := by assumption
      have hkp_f : instKeepPred vals lvl lit cl = false := by simp [instKeepPred, hcl_eq]
      dsimp only at hsucc; simp only [hkp_f, Bool.false_eq_true, ↓reduceIte] at hsucc
      exact hJs (b0, b1, ()) m (by dsimp only; rw [hsucc]; exact ⟨rfl, h1, h2, h3⟩)
  · have hki_eq : ki.toNat = old_sz.toNat := inst_eq_of_le_not_lt hki (by assumption)
    rw [hki_eq] at h1 h2 h3; exact hK b0 b1 ki hki_eq h1 h2 h3

private theorem inst_bin_decr_garb_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF
      Nat} {F_cur : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
      (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec) {hp : BitVec 64}
      {h0 h3c : FullHdr} {vs0 vs3 : ArrVals} {e0 e3 : List (BitVec 64)} {cref old_sz hdr0 b0
      b1 ki : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
      (hQ' : InstPostQ F0 F_cur hp h0 vs0 e0 R Q)
      (r3c : VivRel F0 F_cur hp h0 vs0 e0 h3c vs3 e3) (hdw0 :
      DenseWatchLargeOk h0 vs0) (hoom3 : h3c.oom = 0#64) (hdm3 : h3c.dense_mode = 0#64) (href3
      : cref.toNat ∈ arenaClauseRefs vs3.arena h3c.arena_len.toNat) (hhdr0 : hdr0 =
      vs3.arena[cref.toNat]?.getD 0#32) (_hold_sz : old_sz = vs3.arena[cref.toNat + 2]?.getD
      0#32) (har_bd : cref.toNat + 3 + old_sz.toNat ≤ vs3.arena.length) (har_max : cref.toNat
      + 3 + old_sz.toNat < 2 * dimacsBound) (hlits_ar : ∀ k < old_sz.toNat, ∀ hk : cref.toNat
      + 3 + k < vs3.arena.length, vs3.arena[cref.toNat + 3 + k].toNat < 2 *
      h3c.max_vars.toNat) (_hb0 : b0 ≠ 0xFFFFFFFF#32) (_hb1 : b1 ≠ 0xFFFFFFFF#32) (hb0_lt :
      b0.toNat < 2 * h3c.cur_vars.toNat) (hb1_lt : b1.toNat < 2 * h3c.cur_vars.toNat) (hb_ent
      : (cnfOfClauses F_cur).EntailsClause (cnfClause [b0.toNat, b1.toNat])) (hm : (Eq
      ((h3c.set_arena_garbage (h3c.arena_garbage + (3#64 + BitVec.setWidth 64 old_sz))).At hp)
      ⋆ array64 (hp - 2304#64) e3 ⋆ ArrSet (h3c.set_arena_garbage (h3c.arena_garbage + (3#64 +
      BitVec.setWidth 64 old_sz))) vivFullArrs
      { vs3 with arena := vs3.arena.set cref.toNat (hdr0 ||| 524288#32) } ⋆ R) m) : wp Γ Q X
      (instBinDecrGarbTailSub hp cref h3c.arena hdr0 old_sz b0 b1 ki) m := by
  let ag' := h3c.arena_garbage + (3#64 + BitVec.setWidth 64 old_sz)
  let hag := h3c.set_arena_garbage ag'
  let ar_g := vs3.arena.set cref.toNat (hdr0 ||| 524288#32)
  let vs_g := { vs3 with arena := ar_g }
  have hb3c := r3c.bounds
  have hfl_len : vs3.flags.length = h3c.max_vars.toNat := r3c.lens .flags (by decide)
  refine wp_join_group (ts := [i32])
    (fun (_, ()) mg => ∃ (fl' : List (BitVec 32)) (ni' nr' : BitVec 64),
      fl'.length = vs3.flags.length ∧
      (Eq (((hag.set_num_irred ni').set_num_redundant nr').At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
        ArrSet ((hag.set_num_irred ni').set_num_redundant nr') vivFullArrs
          { vs_g with flags := fl' } ⋆ R) mg)
    ?_ ?_
  · intro _ (_, ()) mg ⟨fl', ni', nr', hfl', hmg⟩
    rw [Blocks.get_here]
    let h_g := (hag.set_num_irred ni').set_num_redundant nr'
    let vs_f := { vs_g with flags := fl' }
    have hb_g : DenseHdrBounds h_g :=
      viv_denseHdrBounds_of_same hb3c rfl rfl rfl rfl rfl rfl rfl rfl
    have hlen_g : ArrLensOk h_g vivFullArrs vs_f :=
      viv_arrLensOk_of_cfgEq rfl (inst_arrLensOk_set_flags (viv_arrLensOk_set_arena r3c.lens
        ((List.length_set ..).trans (r3c.lens .arena (by decide)))) hfl')
    have hcw_g : CoreWitnessInv F0 F_cur h_g { vs_f with arena := vs3.arena } :=
      viv_core_congr r3c.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hfd_g : VivFrameDecOk h_g vs_f :=
      viv_frameDecOk_congr r3c.fdec (Nat.le_refl _) rfl rfl rfl rfl rfl
    refine inst_bt_raw_call_wp hBt (Arg.imm 0) hb_g hlen_g hcw_g hfd_g hmg _
      fun h4 vs4 m4 hcfg4 hb4 hlen4 hcw4_pre hfd4 hcl4 hoom4 _ hcv4 hal4 hfr4 hwl4 hdm4 hprob4
        hfl4 htl4 hmcl4 hext4 _ _ _ _ hun4 hm4 => ?_
    have hcl4_0 : h4.cur_level = 0#64 :=
      BitVec.eq_of_toNat_eq (hcl4.trans (Nat.min_eq_right (Nat.zero_le _)))
    have har4 : vs4.arena = ar_g := hun4 .arena (by decide)
    have hcw4_ok := inst_bin_bt0_cw r3c hdw0 hdm3 hoom3 href3 hfl' hcfg4 hb4 hlen4 hcw4_pre
      hcl4_0 (hoom4.trans hoom3) hcv4 hal4 hfr4 hwl4 (hdm4.trans hdm3)
      hprob4 hfl4 htl4 hmcl4 hext4 (by unfold arenaHdr at *; rw [← hhdr0]; exact har4)
      (by rw [har4]; exact hun4)
    obtain ⟨r4, _, _, hcw4, _, _, _, hoom4', _⟩ := hcw4_ok
    refine wp_join0 (fun mj => ∃ h5 vs5, VivRel F0 F_cur hp h0 vs0 e0 h5 vs5 e3 ∧
        h5.cur_level.toNat ≤ h0.cur_level.toNat ∧
        (Eq (h5.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆ ArrSet h5 vivFullArrs vs5 ⋆ R) mj)
      ?_ ?_
    · rintro _ mj ⟨h5, vs5, r5, hcl5, hmj⟩
      rw [Blocks.get_here]; c0_hfast_nogrp_nobound
      exact hQ' 1#64 e3 h5 vs5 mj r5 (fun h => absurd h (by decide)) hcl5
        (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide)) hmj
    · intro _ hJfin
      c0_hfast_nogrp_nobound
      · have hsub_bin : addBinArrs ⊆ vivFullArrs := by decide
        have hhm4 := viv_carve_x hsub_bin vivFullArrs_nodup (by decide) hm4
        refine viv_add_bin_call_wp hBin (by decide) (List.Subset.refl _) hb4
          (viv_arrLensOk_subset hsub_bin hlen4)
          (Forward.coreWitnessInv_to_clauseTrailOk hcw4) hcl4_0 (hdm4.trans hdm3) hcw4.watches
          (by rw [hcv4]; exact hb0_lt) (by rw [hcv4]; exact hb1_lt) hb_ent hhm4
          fun br h5 vs5 m5 hcfg45 hb5 hlen5 hct5 hcl5 hdm5 hcv5 hal5 hfr5 hprob5 hfl5 htl5
            hmcl5 hextl5 hdw5 _ _ har5 hmw5 hun5 hgu23_5 _ h205 h25 hm5 => ?_
        have hm5' := viv_merge_x hsub_bin vivFullArrs_nodup (by decide) hcfg45 hun5 hm5
        have hlen5_f := viv_arrLensOk_merge hcfg45 hlen4 hlen5 hun5
        have r5 := inst_add_bin_viv_rel r4 hcfg45 hb5 hlen5_f hct5 hcl5 hdm5 hcv5 hal5 hfr5
          hprob5 hfl5 htl5 hmcl5 hextl5 hdw5 har5 (by rw [har5]; exact hmw5) hun5 hgu23_5
        c0_hfast_nogrp_nobound
        · exact hQ' 20#64 e3 h5 vs5 m5 r5 (fun h => absurd h (by decide))
            (by rw [hcl5]; exact Nat.zero_le _) (Or.inr (Or.inr (Or.inr rfl)))
            (fun _ => (h205 (by assumption)).1) hm5'
        · exact hQ' 2#64 e3 h5 vs5 m5 r5 (fun h => absurd h (by decide))
            (by rw [hcl5]; exact Nat.zero_le _) (Or.inr (Or.inr (Or.inl rfl)))
            (fun h => absurd h (by decide)) hm5'
        · exact hJfin m5 ⟨h5, vs5, r5, by rw [hcl5]; exact Nat.zero_le _, hm5'⟩
      · exact hJfin m4 ⟨h4, vs4, r4, by rw [hcl4_0]; exact Nat.zero_le _, hm4⟩
      · exact hJfin m4 ⟨h4, vs4, r4, by rw [hcl4_0]; exact Nat.zero_le _, hm4⟩
  · intro Jout hJout
    dsimp only [dfv]; c0_hfast_nogrp_nobound
    · refine wp_join0 (fun mg => ∃ nr',
        (Eq ((hag.set_num_redundant nr').At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
          ArrSet (hag.set_num_redundant nr') vivFullArrs vs_g ⋆ R) mg)
        (fun _ mg ⟨nr', hmg⟩ => by
          rw [Blocks.get_here]; c0_hfast_nogrp_nobound
          exact hJout (ki, ()) mg ⟨vs3.flags, hag.num_irred, nr', rfl,
            by rw [hdr_set_ni_id hag]; exact hmg⟩)
        (fun _ hJ => by
          c0_hfast_nogrp_nobound
          refine wp_ld_hdr64 (off := 496) (by decide) (FullHdr.slice_num_redundant hag)
            (by fperm hm) ?_; c0_hfast_nogrp_nobound
          · refine wp_ld_hdr64 (off := 496) (by decide) (FullHdr.slice_num_redundant hag)
              (by fperm hm) ?_; c0_hfast_nogrp_nobound
            refine wp_st_hdr64 (off := 496) (by decide) (FullHdr.set_num_redundant_toBytes hag _)
              (by fperm hm) fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
            exact hJ m1 ⟨hag.num_redundant - 1#64, by
              rw [← ArrSet.congr_hdr
                (show hag.CfgEq (hag.set_num_redundant (hag.num_redundant - 1#64)) from rfl)]
              dsimp only [Arg.val] at hm1; fperm hm1⟩
          · exact hJ m ⟨hag.num_redundant, by rw [hdr_set_nr_id hag]; exact hm⟩)
    · refine wp_join0 (fun mg => ∃ ni',
        (Eq ((hag.set_num_irred ni').At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
          ArrSet (hag.set_num_irred ni') vivFullArrs vs_g ⋆ R) mg)
        (fun _ mg ⟨ni', hmg⟩ => by
          rw [Blocks.get_here]; c0_hfast_nogrp_nobound
          refine wp_ld_hdr64 (off := 800) (by decide) (FullHdr.slice_flags _) (by fperm hmg) ?_
          have hhm_c := fin_viewF (fin_viewA hmg)
          have hlits_g : ∀ k < old_sz.toNat, ∀ hk : cref.toNat + 3 + k < ar_g.length,
              ar_g[cref.toNat + 3 + k].toNat < 2 * h3c.max_vars.toNat := by
            intro k hk hka
            have hne : cref.toNat ≠ cref.toNat + 3 + k :=
              Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide))
                (Nat.le_add_right _ k))
            have := hlits_ar k hk ((List.length_set ..) ▸ hka)
            dsimp only [ar_g]; rwa [List.getElem_set_ne hne]
          refine inst_flags_loop_i32_wp hfl_len hb3c.max_vars_lt
            ((List.length_set ..).symm ▸ har_bd) har_max hlits_g (by fperm hhm_c)
            fun k_out fl' m' hfl' hmo => ?_
          have hm_f := fin_foldAF (h := hag.set_num_irred ni') (vs := vs_g) (by fperm hmo)
          have hnr_eq : (hag.set_num_irred ni').set_num_redundant hag.num_redundant =
              hag.set_num_irred ni' := hdr_set_nr_id _
          exact hJout (k_out, ()) m' ⟨fl', ni', hag.num_redundant, hfl',
            by rw [hnr_eq]; exact hm_f⟩)
        (fun _ hJ => by
          c0_hfast_nogrp_nobound
          refine wp_ld_hdr64 (off := 488) (by decide) (FullHdr.slice_num_irred hag) (by fperm hm) ?_
          c0_hfast_nogrp_nobound
          · refine wp_ld_hdr64 (off := 488) (by decide) (FullHdr.slice_num_irred hag)
              (by fperm hm) ?_; c0_hfast_nogrp_nobound
            refine wp_st_hdr64 (off := 488) (by decide) (FullHdr.set_num_irred_toBytes hag _)
              (by fperm hm) fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
            exact hJ m1 ⟨hag.num_irred - 1#64, by
              rw [← ArrSet.congr_hdr
                (show hag.CfgEq (hag.set_num_irred (hag.num_irred - 1#64)) from rfl)]
              dsimp only [Arg.val] at hm1; fperm hm1⟩
          · exact hJ m ⟨hag.num_irred, by rw [hdr_set_ni_id hag]; exact hm⟩)

private theorem inst_filter_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {hp ar_ptr val_ptr
    lvl_ptr : BitVec 64} {cref old_sz lit : BitVec 32} {h : FullHdr} {ar : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {K : Val
    i32 → Val i32 → Expr Val Cont [i64]} (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (_hmv :
    h.max_vars.toNat < 2 * dimacsBound) (har_bd : cref.toNat + 3 + old_sz.toNat ≤ ar.length)
    (_har_max : cref.toNat + 3 + old_sz.toNat < 2 * dimacsBound) (hvals_len : vals.length = 2 *
    h.max_vars.toNat) (hlvl_len : lvl.length = h.max_vars.toNat) (hlits_lt : ∀ k < old_sz.toNat,
    (ar[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) (hdom : ∀ q < 2 *
    h.cur_vars.toNat, vals[q]?.getD 0#8 = 0#8 ∨ vals[q]?.getD 0#8 = 1#8 ∨ vals[q]?.getD 0#8 =
    0xFF#8) (hm : (Eq (h.At hp) ⋆ array (t := i32) ar_ptr ar ⋆ array (t := i8) val_ptr vals ⋆
    array (t := i32) lvl_ptr lvl ⋆ R) m)
    (hK : ∀ (new_sz ki : BitVec 32) (arC : List (BitVec 32)) (m' : Mem 64),
      let keptBv := instKeptBv ar vals lvl lit cref.toNat old_sz.toNat
      new_sz.toNat = keptBv.length → arC.length = ar.length →
      (∀ j < new_sz.toNat, arC[cref.toNat + 3 + j]? = keptBv[j]?) →
      (∀ i, i < cref.toNat + 3 ∨ cref.toNat + 3 + new_sz.toNat ≤ i → arC[i]? = ar[i]?) →
      (Eq (h.At hp) ⋆ array (t := i32) ar_ptr arC ⋆ array (t := i8) val_ptr vals ⋆
        array (t := i32) lvl_ptr lvl ⋆ R) m' →
      wp Γ Q X (K new_sz ki) m') :
    wp Γ Q X (instFilterLoopSub cref val_ptr lvl_ptr lit ar_ptr old_sz K) m := by
  rw [← instHdrBox_eq] at hm
  refine wp_loop_inv (ts := [i32, i32])
    (fun (nsz, ki, ()) mo => ∃ arC : List (BitVec 32), ki.toNat ≤ old_sz.toNat ∧
      nsz.toNat ≤ ki.toNat ∧ nsz.toNat = (instKeptBv ar vals lvl lit cref.toNat ki.toNat).length ∧
      arC.length = ar.length ∧ (∀ j < nsz.toNat, arC[cref.toNat + 3 + j]? =
        (instKeptBv ar vals lvl lit cref.toNat ki.toNat)[j]?) ∧
      (∀ i, i < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ i → arC[i]? = ar[i]?) ∧
      (InstHdrBox hp h ⋆ array (t := i32) ar_ptr arC ⋆ array (t := i8) val_ptr vals ⋆
        array (t := i32) lvl_ptr lvl ⋆ R) mo)
    (fun (_, ki, ()) _ => old_sz.toNat - ki.toNat) (fun J hJ => hJ (0#32, 0#32, ()) m
      ⟨ar, Nat.zero_le _, Nat.zero_le _, rfl, rfl,
       fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, hm⟩)
    (fun J (nsz, ki, ()) mo ⟨arC, hki, hnsz_ki, hnsz_len, harC_len, hin, hout, hmo⟩ hrec => ?_)
  rw [Blocks.get_here]; dsimp only [dfv]
  c0_hfast_nogrp_nobound
  · have hlt_ki : ki.toNat < old_sz.toNat := by assumption
    have har_i_orig : cref.toNat + 3 + ki.toNat < ar.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt_ki _) har_bd
    have har_i : cref.toNat + 3 + ki.toNat < arC.length := harC_len.symm ▸ har_i_orig
    have hcl_eq : arC[cref.toNat + 3 + ki.toNat]'har_i =
        ar[cref.toNat + 3 + ki.toNat]'har_i_orig := by
      have := hout (cref.toNat + 3 + ki.toNat) (Or.inr (Nat.add_le_add_left hnsz_ki _))
      rw [List.getElem?_eq_getElem har_i, List.getElem?_eq_getElem har_i_orig] at this
      exact Option.some.inj this
    refine wp_ld32 (by fperm hmo) (inst_cref3_add_toNat cref ki) har_i ?_
    rw [hcl_eq]
    let cl := ar[cref.toNat + 3 + ki.toNat]'har_i_orig
    have hcl_get : ar[cref.toNat + 3 + ki.toNat]?.getD 0#32 = cl := by
      rw [List.getElem?_eq_getElem har_i_orig, Option.getD_some]
    have hcl_lt : cl.toNat < 2 * h.cur_vars.toNat := by
      have := hlits_lt ki.toNat hlt_ki; rwa [hcl_get] at this
    have hcl_b := inst_lit_bounds hcl_lt hcv _hmv
    have hcl_v : cl.toNat < vals.length := hvals_len ▸ hcl_b.1
    have hcl_l2 : cl.toNat / 2 < lvl.length := hlvl_len ▸ hcl_b.2.1
    have hki1 : (ki + 1#32).toNat = ki.toNat + 1 :=
      Lib.BvIndex.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt_ki) old_sz.isLt)
    refine wp_join_group (ts := [i32])
      (fun (nsz', ()) mo' => ∃ arC' : List (BitVec 32), nsz'.toNat ≤ ki.toNat + 1 ∧
        nsz'.toNat = (instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1)).length ∧
        arC'.length = ar.length ∧ (∀ j < nsz'.toNat, arC'[cref.toNat + 3 + j]? =
          (instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1))[j]?) ∧
        (∀ i, i < cref.toNat + 3 ∨ cref.toNat + 3 + nsz'.toNat ≤ i → arC'[i]? = ar[i]?) ∧
        (InstHdrBox hp h ⋆ array (t := i32) ar_ptr arC' ⋆ array (t := i8) val_ptr vals ⋆
          array (t := i32) lvl_ptr lvl ⋆ R) mo')
      (fun _ (nsz', ()) mo' ⟨arC', hnk, hnlen, harC'_len, hin', hout', hmo'⟩ => by
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        exact hrec (nsz', ki + 1#32, ()) mo'
          (by dsimp only; rw [hki1]; exact inst_sub_lt_step hlt_ki)
          (by dsimp only; rw [hki1]; exact
            ⟨arC', Nat.succ_le_of_lt hlt_ki, hnk, hnlen, harC'_len, hin', hout', hmo'⟩))
      (fun _ hJs => ?_)
    have hsucc := instKeptBv_succ ar vals lvl lit cref.toNat ki.toNat
    rw [hcl_get] at hsucc
    c0_hfast_nogrp_nobound
    · have hcl_ne : ¬cl = lit := by assumption
      refine wp_join0 (fun mo' =>
          (InstHdrBox hp h ⋆ array (t := i32) ar_ptr arC ⋆ array (t := i8) val_ptr vals ⋆
            array (t := i32) lvl_ptr lvl ⋆ R) mo' ∧ instKeepPred vals lvl lit cl = true)
        (fun _ mo' ⟨hmo', hkp⟩ => by
          rw [Blocks.get_here]; dsimp only
          have hidx_ar : cref.toNat + 3 + nsz.toNat < arC.length :=
            Nat.lt_of_le_of_lt (Nat.add_le_add_left hnsz_ki _) har_i
          have hnsz1 : (nsz + 1 : BitVec 32).toNat = nsz.toNat + 1 :=
            Lib.BvIndex.bv32_add1_toNat
              (Nat.lt_of_le_of_lt (Nat.add_le_add_right hnsz_ki 1)
                (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt_ki) old_sz.isLt))
          dsimp only at hsucc; simp only [hkp, ↓reduceIte] at hsucc
          c0_hfast_nogrp_nobound
          refine wp_st32 (by fperm hmo') (inst_cref3_add_toNat cref nsz) hidx_ar fun m1 hm1 => ?_
          c0_hfast_nogrp_nobound
          let arC' := arC.set (cref.toNat + 3 + nsz.toNat) cl
          refine hJs (nsz + 1, ()) m1 ⟨arC',
            by rw [hnsz1]; exact Nat.add_le_add_right hnsz_ki 1,
            by rw [hnsz1, hsucc, List.length_append, List.length_singleton, hnsz_len],
            (List.length_set ..).trans harC_len, fun j hj => ?_, fun i hi => ?_,
            by dsimp only [arC', cl, Arg.val] at hm1 ⊢; fperm hm1⟩
          · rw [hnsz1] at hj
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
            · rw [hsucc, List.getElem?_append_right (Nat.le_of_eq hnsz_len.symm),
                ← hnsz_len, Nat.sub_self]
              dsimp only [arC']; rw [List.getElem?_set_self hidx_ar]; rfl
            · rw [hsucc, List.getElem?_append_left (hnsz_len ▸ hj')]
              dsimp only [arC']
              rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hj' _)), hin j hj']
          · rw [hnsz1] at hi; dsimp only [arC']
            rcases hi with h1 | h2
            · rw [List.getElem?_set_ne
                (Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))), hout i (Or.inl h1)]
            · have hgt : cref.toNat + 3 + nsz.toNat < i :=
                Nat.lt_of_succ_le (by rwa [← Nat.add_assoc] at h2)
              rw [List.getElem?_set_ne (Nat.ne_of_lt hgt), hout i (Or.inr (Nat.le_of_lt hgt))])
        (fun _ hJk => ?_)
      c0_hfast_nogrp_nobound
      refine wp_ld8 (by fperm hmo) (bv32_setWidth64_toNat cl) hcl_v ?_
      c0_hfast_nogrp_nobound
      · refine wp_ld32 (idx := cl.toNat / 2) (by fperm hmo)
          (by rw [bv32_setWidth64_toNat]; exact bv32_lshr1_toNat cl) hcl_l2 ?_
        c0_hfast_nogrp_nobound
        · have hkp_f := inst_kp_false_lvl0 (lit := lit) (hdom cl.toNat hcl_lt) rfl hcl_v hcl_l2
            (by assumption) (by assumption)
          dsimp only at hsucc; simp only [hkp_f, Bool.false_eq_true, ↓reduceIte] at hsucc
          exact hJs (nsz, ()) mo (by dsimp only; rw [hsucc]; exact
            ⟨arC, Nat.le_succ_of_le hnsz_ki, hnsz_len, harC_len, hin, hout, hmo⟩)
        · exact hJk mo ⟨hmo, inst_kp_true_lvl_ne (hdom cl.toNat hcl_lt) hcl_ne rfl hcl_v hcl_l2
            (by assumption) (by assumption)⟩
      · exact hJk mo ⟨hmo,
          inst_kp_true_nslt (hdom cl.toNat hcl_lt) hcl_ne rfl hcl_v (by assumption)⟩
    · have hcl_eq'' : cl = lit := by assumption
      have hkp_f : instKeepPred vals lvl lit cl = false := by unfold instKeepPred; simp [hcl_eq'']
      dsimp only at hsucc; simp only [hkp_f, Bool.false_eq_true, ↓reduceIte] at hsucc
      exact hJs (nsz, ()) mo (by dsimp only; rw [hsucc]; exact
        ⟨arC, Nat.le_succ_of_le hnsz_ki, hnsz_len, harC_len, hin, hout, hmo⟩)
  · have hki_eq : ki.toNat = old_sz.toNat := inst_eq_of_le_not_lt hki (by assumption)
    rw [hki_eq] at hnsz_len hin; rw [instHdrBox_eq] at hmo
    exact hK nsz ki arC mo hnsz_len harC_len hin hout hmo

private theorem inst_push_two_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat} {F_cur
      : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) (hPush :
      Γ.Has "kissat_push_watch" pushWatchSpec) {hp : BitVec 64} {h0 h5 : FullHdr} {vs0 vs7 :
      ArrVals} {e0 e3 : List (BitVec 64)} {cref : BitVec 32} {R : Mem 64 → Prop} {m7 : Mem 64}
      (hQ' : InstPostQ F0 F_cur hp h0 vs0 e0 R Q) (r7 : VivRel F0 F_cur hp h0 vs0 e0 h5 vs7
      e3) (hdw0 : DenseWatchLargeOk h0 vs0) (hb5 : DenseHdrBounds h5) (hlen7 : ArrLensOk h5
      vivFullArrs vs7) (ha7 : ArenaClausesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat
      vs7.arena) (hnd7 : ArenaVarsNodup h5.arena_len.toNat vs7.arena) (hdm5' : h5.dense_mode =
      0#64) (hoom5' : h5.oom = 0#64) (hcl5_le : h5.cur_level.toNat ≤ h0.cur_level.toNat)
      (href7 : cref.toNat ∈ arenaClauseRefs vs7.arena h5.arena_len.toNat) (hgarb7 :
      arenaClauseGarb vs7.arena cref.toNat = false) (_hsz7_ge2 : 2 ≤ arenaClauseSize vs7.arena
      cref.toNat) (habs5 : ∀ l < 2 * h5.cur_vars.toNat, ∀ pr ∈ arenaWatchLargePairs
      vs7.watch_stk (watchOff vs7.watch_vec l) (watchSize vs7.watch_vec l), pr.2 ≠ cref) (hmw7
      : ModeWatchesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat h5.wlen.toNat h5.dense_mode
      vs7.arena vs7.watch_vec vs7.watch_stk) (hm7 : (Eq (h5.At hp) ⋆ array64 (hp - 2304#64) e3
      ⋆ ArrSet h5 vivFullArrs vs7 ⋆ R) m7) : wp Γ Q X (instPushTwoSub hp cref h5.arena) m7 := by
  have hwf7 := ha7.refs_wf cref.toNat href7
  have hal7_len : vs7.arena.length = h5.arena_cap.toNat := hlen7 .arena (by decide)
  have hal7 : h5.arena_len.toNat ≤ vs7.arena.length := hal7_len ▸ hb5.arena_len_le
  have hbd7 : cref.toNat + 3 + arenaClauseSize vs7.arena cref.toNat ≤ vs7.arena.length :=
    Nat.le_trans hwf7.2.2.1 (Nat.le_trans hwf7.2.2.2.1 hal7)
  have hc_bds := inst_clause_idx_bounds hbd7 _hsz7_ge2
  have hl3 := hc_bds.2.2.2.1; have hl4 := hc_bds.2.2.2.2.1
  let l0 := vs7.arena[cref.toNat + 3]'hl3
  let l1 := vs7.arena[cref.toNat + 4]'hl4
  have hl0_lt : l0.toNat < 2 * h5.cur_vars.toNat := ha7.lits_lt cref.toNat href7 hgarb7 _
    ((arenaClauseLits_mem_iff hbd7).mpr
      ⟨0, hc_bds.2.2.2.2.2.1, by rw [List.getElem?_eq_getElem hl3]; rfl⟩)
  have hl1_lt : l1.toNat < 2 * h5.cur_vars.toNat := ha7.lits_lt cref.toNat href7 hgarb7 _
    ((arenaClauseLits_mem_iff hbd7).mpr
      ⟨1, hc_bds.2.2.2.2.2.2, by rw [List.getElem?_eq_getElem hl4]; rfl⟩)
  have hl0_ne : l0 ≠ l1 := inst_first_two_ne hnd7 href7 hgarb7 hbd7 _hsz7_ge2 hl3 hl4
  have hhm7 := inst_view_ar hm7
  dsimp only [instPushTwoSub]; c0_hfast_nogrp_nobound
  refine wp_ld32 (by fperm hhm7) (bv32_zext64_add_toNat cref 3 rfl (by decide)) hl3 ?_
  c0_hfast_nogrp_nobound
  refine wp_ld32 (by fperm hhm7) (bv32_zext64_add_toNat cref 4 rfl (by decide)) hl4 ?_
  have hhm7' : (Eq (h5.At hp) ⋆ ArrSet h5 vivFullArrs vs7 ⋆
      (array64 (hp - 2304#64) e3 ⋆ R)) m7 := by fperm hm7
  have hsub_pw : [.watch_vec, .watch_stk, .wsort] ⊆ vivFullArrs := by decide
  have hbits1 := inst_bv32_lt_2_31_bits (inst_lit_bounds hl1_lt hb5.cur_vars_le hb5.max_vars_lt).2.2
  have hcref_lt : cref.toNat < 0x80000000 :=
    (inst_lt_2_30_of_dimacs (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 3)
      (Nat.le_add_right _ _)) (Nat.le_trans hwf7.2.2.1
      (Nat.le_trans hwf7.2.2.2.1 hb5.arena_len_le))) hb5.arena_cap_lt).2
  have hcref_ne : cref ≠ 0xFFFFFFFF#32 := fun heq => by
    rw [heq] at hcref_lt; exact absurd hcref_lt (by decide)
  have hmw7_w : WatchesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat h5.wlen.toNat vs7.arena
      vs7.watch_vec vs7.watch_stk := by
    simp only [ModeWatchesInv, hdm5', ↓reduceIte] at hmw7; exact hmw7
  refine wp_join0 (fun mo => ∃ ho vo, VivRel F0 F_cur hp h0 vs0 e0 ho vo e3 ∧
      ho.cur_level.toNat ≤ h0.cur_level.toNat ∧
      (Eq (ho.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆ ArrSet ho vivFullArrs vo ⋆ R) mo)
    (fun _ mo ⟨ho, vo, ro, hclo, hmo⟩ => by
      rw [Blocks.get_here]; c0_hfast_nogrp_nobound
      refine wp_st_hdr64 (off := 760) (by decide) (FullHdr.set_oom_toBytes ho _) (by fperm hmo)
        fun mo' hmo' => ?_
      exact inst_oom_ret2_wp hBt hQ' ro hclo
        (by rw [← ArrSet.congr_hdr (show ho.CfgEq (ho.set_oom 1#64) from rfl)]
            dsimp only [Arg.val] at hmo'; fperm hmo'))
    (fun _ hJoom => by
      c0_hfast_nogrp_nobound
      refine viv_push_watch_one_wp hPush vivFullArrs_nodup hsub_pw hb5 hlen7
        hbits1.2.2 hbits1.2.1 hcref_ne hcref_lt href7 hmw7_w hhm7'
        fun ok1 wlen8 wus8 wv8 ws8 wso8 m8 hcfg78 hb8 hlen8 hwat8 hpw1 hm8 => ?_
      let h8 := (h5.set_wlen wlen8).set_wusable wus8
      let vs8 := { vs7 with watch_vec := wv8, watch_stk := ws8, wsort := wso8 }
      have hm8' : (Eq (h8.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
          ArrSet h8 vivFullArrs vs8 ⋆ R) m8 := by fperm hm8
      c0_hfast_nogrp_nobound
      · have hok1 : ok1 = true := by assumption
        rw [hok1] at hpw1
        have hbits0 :=
          inst_bv32_lt_2_31_bits (inst_lit_bounds hl0_lt hb5.cur_vars_le hb5.max_vars_lt).2.2
        have href8 : cref.toNat ∈ arenaClauseRefs vs8.arena h8.arena_len.toNat := href7
        refine viv_push_watch_one_wp hPush vivFullArrs_nodup hsub_pw hb8 hlen8
          hbits0.2.2 hbits0.2.1 hcref_ne hcref_lt href8 hwat8 hm8
          fun ok2 wlen9 wus9 wv9 ws9 wso9 m9 hcfg89 hb9 hlen9 hwat9 hpw2 hm9 => ?_
        let h9 := (h8.set_wlen wlen9).set_wusable wus9
        let vs9 := { vs8 with watch_vec := wv9, watch_stk := ws9, wsort := wso9 }
        have hm9' : (Eq (h9.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
            ArrSet h9 vivFullArrs vs9 ⋆ R) m9 := by fperm hm9
        c0_hfast_nogrp_nobound
        · have hok2 : ok2 = true := by assumption
          rw [hok2] at hpw2
          have r9 := inst_push_two_rel r7 hdw0 hdm5' hoom5' href7 hgarb7 habs5
            hl0_lt hl1_lt (by rw [List.getElem?_eq_getElem hl3, Option.getD_some])
            (by rw [List.getElem?_eq_getElem hl4, Option.getD_some]) hl0_ne hwat8
            rfl rfl hpw1 hb8 hlen8 rfl rfl hpw2 hwat9 hb9 hlen9
          exact hQ' 1#64 e3 h9 vs9 m9 r9.1 (fun h => absurd h (by decide))
            (by rw [r9.2]; exact hcl5_le) (Or.inr (Or.inl rfl))
            (fun h => absurd h (by decide)) hm9'
        · have hnok2 : ok2 = false := by assumption
          rw [hnok2] at hpw2
          have hdw8 : DenseWatchLargeOk h5 vs7 → DenseWatchLargeOk h8 vs8 :=
            fun hdw5 => viv_denseWatchLargeOk_push_one_ok
              (fun pr hmem heq => habs5 _ hl0_lt pr hmem heq)
              hdw5 hdm5' hdm5' rfl rfl hoom5' hoom5' rfl rfl href7 hl0_lt
              (by rw [hbits1.1]; exact hl1_lt) hbits1.2.1
              (Or.inl (by rw [List.getElem?_eq_getElem hl3, Option.getD_some])) hmw7_w hpw1
          have hdw9 : DenseWatchLargeOk h5 vs7 → DenseWatchLargeOk h9 vs9 :=
            fun hdw5 => inst_denseWatchLargeOk_push_false (hdw8 hdw5) hdm5' hdm5'
              rfl rfl (fun _ => hoom5') rfl hl1_lt hpw2
          have hcfg79 : h5.CfgEq h9 := FullHdr.CfgEq.trans hcfg78 hcfg89
          have hmv79 : h9.max_vars = h5.max_vars := congrArg FullHdrCfg.max_vars hcfg79
          have hcw9 := inst_cw_with_watches (h := h5) (h' := h9) (B := vs9)
            r7.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by simp only [ModeWatchesInv, show h9.dense_mode = 0#64 from hdm5', ↓reduceIte]
                exact hwat9)
          have r9 : VivRel F0 F_cur hp h0 vs0 e0 h9 vs9 e3 :=
            r7.trans ⟨hcfg79, r7.m6, vivM6Rel_refl e3, hb9,
              viv_capBounds_of_cfgEq hcfg79 r7.cap, hlen9, hcw9,
              viv_frameDecOk_congr r7.fdec (Nat.le_refl _) rfl rfl rfl rfl rfl,
              r7.nodup, by rw [hmv79]; exact r7.lm, by rw [hmv79]; exact r7.mrk,
              hdm5', rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, hdw9, rfl,
              rfl, fun a ha =>
                (inst_vs_watch3_unowned vs8 wv9 ws9 wso9 a ha).trans
                  (inst_vs_watch3_unowned vs7 wv8 ws8 wso8 a ha), rfl⟩
          exact hJoom m9 ⟨h9, vs9, r9, hcl5_le, hm9'⟩
      · have hnok1 : ok1 = false := by assumption
        rw [hnok1] at hpw1
        have hdw8 : DenseWatchLargeOk h5 vs7 → DenseWatchLargeOk h8 vs8 := fun hdw5 =>
          inst_denseWatchLargeOk_push_false hdw5 hdm5' hdm5' rfl rfl
            (fun _ => hoom5') rfl hl0_lt hpw1
        have hmv78 : h8.max_vars = h5.max_vars := congrArg FullHdrCfg.max_vars hcfg78
        have hcw8 := inst_cw_with_watches (h := h5) (h' := h8) (B := vs8) r7.core rfl
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by simp only [ModeWatchesInv, show h8.dense_mode = 0#64 from hdm5', ↓reduceIte]
              exact hwat8)
        have r8 : VivRel F0 F_cur hp h0 vs0 e0 h8 vs8 e3 :=
          r7.trans ⟨hcfg78, r7.m6, vivM6Rel_refl e3, hb8,
            viv_capBounds_of_cfgEq hcfg78 r7.cap, hlen8, hcw8,
            viv_frameDecOk_congr r7.fdec (Nat.le_refl _) rfl rfl rfl rfl rfl,
            r7.nodup, by rw [hmv78]; exact r7.lm, by rw [hmv78]; exact r7.mrk, hdm5',
            rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, hdw8, rfl, rfl,
            inst_vs_watch3_unowned vs7 wv8 ws8 wso8, rfl⟩
        exact hJoom m8 ⟨h8, vs8, r8, hcl5_le, hm8'⟩)

private theorem inst_shrink_post_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat} {F_cur
    : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) (hUnreason :
    Γ.Has "kissat_vivify_unreason" vivUnreasonSpec) (hBestWatchSlice : Γ.Has
    "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec) (hPush : Γ.Has "kissat_push_watch"
    pushWatchSpec) {hp : BitVec 64} {h0 h_uw : FullHdr} {vs0 vs_uw : ArrVals} {e0 e3 : List
    (BitVec 64)} {cref new_sz : BitVec 32} {ar_fin fl' gu' : List (BitVec 32)} {R : Mem 64 →
    Prop} {m : Mem 64} (hQ' : InstPostQ F0 F_cur hp h0 vs0 e0 R Q)
    (r_uw : VivRel F0 F_cur hp h0 vs0 e0 h_uw vs_uw e3)
    (hdw0 : DenseWatchLargeOk h0 vs0) (hfl' : fl'.length = vs_uw.flags.length) (hgu' :
    gu'.length = 64) (hgu23_eq : gu'[23]? = vs_uw.glue_used[23]?) (hdm_uw : h_uw.dense_mode =
    0#64) (hoom_uw : h_uw.oom = 0#64) (hcl_le0 : h_uw.cur_level.toNat ≤ h0.cur_level.toNat)
    (href_uw : cref.toNat ∈ arenaClauseRefs vs_uw.arena h_uw.arena_len.toNat) (habs : ∀ l < 2 *
    h_uw.cur_vars.toNat, ∀ pr ∈ arenaWatchLargePairs vs_uw.watch_stk (watchOff vs_uw.watch_vec
    l) (watchSize vs_uw.watch_vec l), pr.2 ≠ cref) (hsz3 : 3 ≤ new_sz.toNat) (hsz_lt :
    new_sz.toNat < arenaClauseSize vs_uw.arena cref.toNat) (hsz_mv : new_sz.toNat ≤
    h_uw.max_vars.toNat) (nhdr : BitVec 32) (hhdr_eq : ar_fin[cref.toNat]? = some nhdr)
    (hbits : let mid := if arenaHdr vs_uw.arena cref.toNat &&& 8388608#32 = 0#32
               then arenaHdr vs_uw.arena cref.toNat ||| 8388608#32
               else arenaHdr vs_uw.arena cref.toNat
             nhdr &&& 524288#32 = mid &&& 524288#32 ∧ nhdr &&& 8388608#32 = mid &&& 8388608#32 ∧
               nhdr &&& 4194304#32 = mid &&& 4194304#32 ∧
               nhdr &&& 2097152#32 = mid &&& 2097152#32 ∧
               nhdr &&& 16777216#32 = mid &&& 16777216#32)
    (hpos' : ar_fin[cref.toNat + 1]? = some 2#32) (hsz' : ar_fin[cref.toNat + 2]? = some new_sz)
    (hshrk0 : arenaHdr vs_uw.arena cref.toNat &&& 8388608#32 = 0#32 →
      ar_fin[cref.toNat + 3 + arenaClauseSize vs_uw.arena cref.toNat - 1]? = some 4294967295#32 ∧
      ∀ i, cref.toNat + 3 + new_sz.toNat ≤ i →
        i < cref.toNat + 3 + arenaClauseSize vs_uw.arena cref.toNat - 1 →
        ar_fin[i]?.getD 4294967295#32 ≠ 4294967295#32)
    (hshrk1 : arenaHdr vs_uw.arena cref.toNat &&& 8388608#32 ≠ 0#32 →
      ∀ i, cref.toNat + 3 + new_sz.toNat ≤ i →
        i < cref.toNat + 3 + arenaClauseSize vs_uw.arena cref.toNat →
        ar_fin[i]?.getD 4294967295#32 ≠ 4294967295#32)
    (har_len : ar_fin.length = vs_uw.arena.length)
    (hout : ∀ i, i < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs_uw.arena cref.toNat ≤ i →
      ar_fin[i]? = vs_uw.arena[i]?)
    (hlits_lt : ∀ l ∈ arenaClauseLits ar_fin cref.toNat, l < 2 * h_uw.cur_vars.toNat)
    (hlits_nd : (List.map (· / 2) (arenaClauseLits ar_fin cref.toNat)).Nodup)
    (hlits_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar_fin cref.toNat)))
    (hgarb_fin : arenaClauseGarb ar_fin cref.toNat = false)
    (hm : (Eq (h_uw.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
      ArrSet h_uw vivFullArrs { vs_uw with arena := ar_fin, flags := fl', glue_used := gu' } ⋆
      R) m) :
    wp Γ Q X (instShrinkTailSub hp cref h_uw.arena new_sz) m := by
  let vs_in := { vs_uw with arena := ar_fin, flags := fl', glue_used := gu' }
  have hb_uw := r_uw.bounds
  have hlen_in : ArrLensOk h_uw vivFullArrs vs_in :=
    inst_arrLensOk_set_glue (inst_arrLensOk_set_flags
      (viv_arrLensOk_set_arena r_uw.lens (har_len.trans (r_uw.lens .arena (by decide)))) hfl')
      (hgu'.trans (r_uw.lens .glue_used (by decide)).symm)
  have hcw_in : CoreWitnessInv F0 F_cur h_uw { vs_in with arena := vs_uw.arena } :=
    viv_core_congr r_uw.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  dsimp only [instShrinkTailSub]
  c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (off := 160) (by decide) (FullHdr.slice_cur_level h_uw) (by fperm hm) ?_
  c0_hfast_nogrp_nobound
  refine inst_bt_raw_call_wp hBt _ hb_uw hlen_in hcw_in r_uw.fdec hm _
    fun h4 vs4 m4 hcfg4 hb4 hlen4 hcw4_pre hfd4 hcl4 hoom4 _ hcv4 hal4 hfr4 hwl4 hdm4 hprob4
      hfl4 htl4 hmcl4 hext4 _ _ _ _ hun4 hm4 => ?_
  have hcl4_le : h4.cur_level.toNat ≤ h_uw.cur_level.toNat := by
    rw [hcl4]; exact Nat.min_le_left _ _
  refine inst_unreason_raw_call_wp hUnreason hb4 hlen4 hcw4_pre hfd4 hm4 _
    fun h5 vs5 m5 hcfg45 hb5 hlen5 hcw5_pre hfd5 hna5 hcl5_le hdm5 hcv5 hal5 hfr5 hwl5
      hprob5 hfl5 htl5 hmcl5 hext5 hoom5 hinc5 hun5 hm5 => ?_
  have hcl5_le0 : h5.cur_level.toNat ≤ h0.cur_level.toNat :=
    Nat.le_trans hcl5_le (Nat.le_trans hcl4_le hcl_le0)
  have hcfg_uw5 := FullHdr.CfgEq.trans hcfg4 hcfg45
  have hun_tot : ∀ a : ArrayFieldTag, a ∉ vivUnreasonArrs → vs5.get a = vs_in.get a :=
    fun a ha => (hun5 a ha).trans (hun4 a ha)
  have hpost5 := inst_shrink_post_unreason r_uw hdw0 hdm_uw hoom_uw href_uw habs hsz3 hsz_lt
    nhdr hhdr_eq hbits hpos' hsz' hshrk0 hshrk1 har_len hout hlits_lt hlits_nd hlits_ent
    hgarb_fin hcfg_uw5 hb5 hlen5 hcw5_pre hfd5 hna5 (hdm5.trans hdm4) (hcv5.trans hcv4)
    (hal5.trans hal4) (hfr5.trans hfr4) (hwl5.trans hwl4) (hprob5.trans hprob4)
    (hfl5.trans hfl4) (htl5.trans htl4) (hmcl5.trans hmcl4) (hext5.trans hext4)
    (hoom5.trans hoom4) hgu23_eq hun_tot
  obtain ⟨r5, ha5, hnd5, habs5, hdm5', hoom5', href5, hgarb5⟩ := hpost5
  have hsz5_eq : arenaClauseSize vs5.arena cref.toNat = new_sz.toNat := by
    have har5 : vs5.arena = ar_fin := hun_tot .arena (by decide)
    unfold arenaClauseSize; rw [har5, hsz', Option.getD_some]
  have hal5 : h5.arena_len.toNat ≤ vs5.arena.length :=
    (hlen5 .arena (by decide)) ▸ hb5.arena_len_le
  have hlits5_lt : ∀ k < new_sz.toNat,
      (vs5.arena[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h5.cur_vars.toNat := by
    intro k hk
    have hwf5 := ha5.refs_wf cref.toNat href5
    have hbd5 : cref.toNat + 3 + arenaClauseSize vs5.arena cref.toNat ≤ vs5.arena.length :=
      Nat.le_trans hwf5.2.2.1 (Nat.le_trans hwf5.2.2.2.1 hal5)
    exact ha5.lits_lt cref.toNat href5 hgarb5 _
      ((arenaClauseLits_mem_iff hbd5).mpr ⟨k, by rw [hsz5_eq]; exact hk, rfl⟩)
  have hmv5 : h5.max_vars = h_uw.max_vars := congrArg FullHdrCfg.max_vars hcfg_uw5
  have har5_ptr : h5.arena = h_uw.arena := congrArg FullHdrCfg.arena hcfg_uw5
  c0_hfast_nogrp_nobound
  rw [← har5_ptr]
  refine inst_bws_call_wp hBestWatchSlice 0#32 hb5 hlen5 ha5 hnd5 href5 hgarb5
    hsz5_eq (Nat.lt_of_lt_of_le (by decide : 0 < 3) hsz3) (by rw [hmv5]; exact hsz_mv)
    hlits5_lt hm5 _ fun ar6 m6 har6_len ha6 hnd6 hrefs6 hperm6 hout6 hm6 => ?_
  let vs6 := { vs5 with arena := ar6 }
  have href6 : cref.toNat ∈ arenaClauseRefs vs6.arena h5.arena_len.toNat :=
    hrefs6.symm ▸ href5
  have hgarb6 : arenaClauseGarb vs6.arena cref.toNat = false := by
    unfold arenaClauseGarb arenaHdr
    rw [hout6 cref.toNat (Or.inl (Nat.lt_add_of_pos_right (by decide)))]; exact hgarb5
  have hsz6_eq : arenaClauseSize vs6.arena cref.toNat = new_sz.toNat := by
    unfold arenaClauseSize
    rw [show vs6.arena[cref.toNat + 2]? = vs5.arena[cref.toNat + 2]? from
      hout6 _ (Or.inl (Nat.add_lt_add_left (by decide) _))]
    exact hsz5_eq
  have hlits6_lt : ∀ k < new_sz.toNat,
      (vs6.arena[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h5.cur_vars.toNat := by
    intro k hk
    have hwf6 := ha6.refs_wf cref.toNat href6
    have hbd6 : cref.toNat + 3 + arenaClauseSize vs6.arena cref.toNat ≤ vs6.arena.length :=
      Nat.le_trans hwf6.2.2.1 (Nat.le_trans hwf6.2.2.2.1 (har6_len.symm ▸ hal5))
    exact ha6.lits_lt cref.toNat href6 hgarb6 _
      ((arenaClauseLits_mem_iff hbd6).mpr ⟨k, by rw [hsz6_eq]; exact hk, rfl⟩)
  have hlen6 : ArrLensOk h5 vivFullArrs vs6 := viv_arrLensOk_set_arena hlen5
    (har6_len.trans (hlen5 .arena (by decide)))
  c0_hfast_nogrp_nobound
  refine inst_bws_call_wp hBestWatchSlice 1#32 hb5 hlen6 ha6 hnd6 href6 hgarb6
    hsz6_eq (Nat.lt_of_lt_of_le (by decide : 1 < 3) hsz3) (by rw [hmv5]; exact hsz_mv)
    hlits6_lt hm6 _ fun ar7 m7 har7_len ha7 hnd7 hrefs7 hperm7 hout7 hm7 => ?_
  let vs7 := { vs6 with arena := ar7 }
  have href7 : cref.toNat ∈ arenaClauseRefs vs7.arena h5.arena_len.toNat :=
    hrefs7.symm ▸ href6
  have hout67 : ∀ i, i < cref.toNat + 3 ∨ cref.toNat + 3 + new_sz.toNat ≤ i →
      ar7[i]? = vs5.arena[i]? := fun i hi => (hout7 i hi).trans (hout6 i hi)
  have hgarb7 : arenaClauseGarb vs7.arena cref.toNat = false := by
    unfold arenaClauseGarb arenaHdr
    rw [hout67 cref.toNat (Or.inl (Nat.lt_add_of_pos_right (by decide)))]; exact hgarb5
  have hsz7_eq : arenaClauseSize vs7.arena cref.toNat = new_sz.toNat := by
    unfold arenaClauseSize
    rw [show vs7.arena[cref.toNat + 2]? = vs5.arena[cref.toNat + 2]? from
      hout67 _ (Or.inl (Nat.add_lt_add_left (by decide) _))]
    exact hsz5_eq
  have hlen7 : ArrLensOk h5 vivFullArrs vs7 := viv_arrLensOk_set_arena hlen6
    (har7_len.trans (hlen6 .arena (by decide)))
  have hmw7 : ModeWatchesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat
      h5.wlen.toNat h5.dense_mode vs7.arena vs7.watch_vec vs7.watch_stk :=
    viv_modeWatchesInv_with_refs r5.core.watches hdm5' (hrefs7.trans hrefs6)
  have hdisj : ∀ r ∈ arenaClauseRefs vs5.arena h5.arena_len.toNat, r ≠ cref.toNat →
      ∀ j, r ≤ j → j < r + 3 + arenaClauseSize vs5.arena r → ar7[j]? = vs5.arena[j]? :=
    fun r hr hrc _ hj1 hj2 => inst_disj_out ha5 href5 hr hrc hsz5_eq hout67 hj1 hj2
  have hcw7 := viv_cw_update_arena_watches (h' := h5) (vs' := vs7) r5.core
    (fun idx hidx => hna5 idx hidx)
    rfl rfl rfl rfl (fun hi => r5.core.inconsistent_sound hi)
    rfl rfl rfl rfl rfl rfl (hrefs7.trans hrefs6) (fun r hr hrc => by
      have hwf_r := ha5.refs_wf r hr
      have heq := hdisj r hr hrc
      have hsz_r : arenaClauseSize ar7 r = arenaClauseSize vs5.arena r := by
        unfold arenaClauseSize
        rw [heq (r + 2) (Nat.le_add_right r 2)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) r) (Nat.le_add_right _ _))]
      have hg_r : arenaClauseGarb ar7 r = arenaClauseGarb vs5.arena r := by
        unfold arenaClauseGarb arenaHdr
        rw [heq r (Nat.le_refl r)
          (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ _))]
      have hbd0 : r + 3 + arenaClauseSize vs5.arena r ≤ vs5.arena.length :=
        Nat.le_trans hwf_r.2.2.1 (Nat.le_trans hwf_r.2.2.2.1 hal5)
      have hbd1 : r + 3 + arenaClauseSize ar7 r ≤ ar7.length := by
        rw [hsz_r, har7_len, har6_len]; exact hbd0
      exact ⟨arenaClauseLits_eq_of_hold hbd0 hbd1 hsz_r (fun j hj =>
        heq (r + 3 + j) (Nat.le_trans (Nat.le_add_right r 3) (Nat.le_add_right _ j))
          (Nat.add_lt_add_left hj (r + 3))), hg_r⟩)
    ha7 hmw7 (by
      intro r hr hng
      rw [hrefs7, hrefs6] at hr
      have hhdr3 : ∀ d < 3, ar7[r + d]? = vs5.arena[r + d]? := fun d hd => by
        by_cases hrc : r = cref.toNat
        · subst hrc; exact hout67 _ (Or.inl (Nat.add_lt_add_left hd _))
        · exact hdisj r hr hrc (r + d) (Nat.le_add_right r d)
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd r) (Nat.le_add_right _ _))
      have h0 := hhdr3 0 (by decide)
      rw [Nat.add_zero] at h0
      rw [hhdr3 1 (by decide), hhdr3 2 (by decide)]
      exact r5.core.srch_ok r hr (by
        change ((ar7[r]?.getD 0#32 &&& 524288#32) != 0#32) = false at hng
        rwa [h0] at hng))
  have hdw7 : DenseWatchLargeOk h5 vs5 → DenseWatchLargeOk h5 vs7 := fun hdw5 => by
    refine inst_denseWatchLargeOk_of_absent_other hdw5 rfl rfl rfl
      (fun ho => ho) rfl rfl (hrefs7.trans hrefs6)
      (fun l hl pr hmem heq => habs5 l hl pr hmem (BitVec.eq_of_toNat_eq heq))
      fun r hr hrc => ?_
    have hwf_r := ha5.refs_wf r hr
    have hbd_r := Nat.add_le_add_left hwf_r.2.1 (r + 3)
    have heq := hdisj r hr hrc
    refine ⟨?_,
      by dsimp only [vs7]; rw [heq (r + 3) (Nat.le_add_right r 3)
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hbd_r)],
      by dsimp only [vs7]; rw [heq (r + 4) (Nat.le_add_right r 4)
        (Nat.lt_of_lt_of_le (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left (by decide) r)
          hbd_r)]⟩
    unfold arenaClauseGarb arenaHdr
    rw [heq r (Nat.le_refl r)
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ _))]
  have r7 : VivRel F0 F_cur hp h0 vs0 e0 h5 vs7 e3 :=
    r5.trans ⟨FullHdr.CfgEq.refl h5, r5.m6, vivM6Rel_refl e3, hb5,
      r5.cap, hlen7, hcw7, r5.fdec, hnd7, r5.lm, r5.mrk, r5.dm, rfl, rfl,
      Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, hdw7, hrefs7.trans hrefs6, rfl,
      inst_unowned_ar vs5 ar7, rfl⟩
  exact inst_push_two_wp hBt hPush hQ' r7 hdw0 hb5 hlen7 ha7 hnd7 hdm5' hoom5'
    hcl5_le0 href7 hgarb7 (by rw [hsz7_eq]; exact Nat.le_trans (by decide) hsz3) habs5 hmw7 hm7

/-! ## 5. Top-Level Proof `kissat_vivify_instantiate_wp` -/

private noncomputable def instBranchBinExpr (hp ar_ptr vals_ptr lvl_ptr : BitVec 64)
    (cref lit old_sz hdr0 : BitVec 32) : Expr Val Cont [i64] :=
  instBinLoopSub cref vals_ptr lvl_ptr lit ar_ptr old_sz
    (instBinTailSub hp cref ar_ptr hdr0 old_sz)

private theorem inst_branch_bin_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
      {F_cur : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) (hBin
      : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec) {hp : BitVec 64} {h0 h3
      : FullHdr} {vs0 vs3 : ArrVals} {e0 e3 : List (BitVec 64)} {cref lit hdr0 old_sz : BitVec
      32} {tmp0 : List (BitVec 32)} {R : Mem 64 → Prop} {m3 : Mem 64}
      (hQ' : InstPostQ F0 F_cur hp h0 vs0 e0 R Q) (r3 : VivRel F0 F_cur hp h0 vs0 e0 h3 vs3 e3)
      (hdw : DenseWatchLargeOk h0 vs0) (hoom3 : h3.oom = 0#64)
      (href3 : cref.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat)
      (hcref_lt3 : cref.toNat < vs3.arena.length)
      (hcref2_lt3 : cref.toNat + 2 < vs3.arena.length)
      (hhdr0_eq : hdr0 = vs3.arena[cref.toNat]'hcref_lt3)
      (hold_sz_eq : old_sz = vs3.arena[cref.toNat + 2]'hcref2_lt3)
      (hbd_c : InstClauseBd h3 vs3 cref.toNat)
      (hkept : InstKeptOk F_cur h3 vs3 cref.toNat lit)
      (hkept_sub : h3.cur_level.toNat ≤ tmp0.length →
        ∀ l ∈ (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat
          (arenaClauseSize vs3.arena cref.toNat)).map BitVec.toNat,
          l ∈ (tmp0.take (h3.cur_level.toNat - 1)).map BitVec.toNat)
      (htm0 : h3.cur_level.toNat ≤ tmp0.length) (hcl3_3 : h3.cur_level = 3#64)
      (hm_ar3 : (Eq ((h3.set_viv_cnt (h3.viv_cnt + 1#64)).At hp) ⋆
        array (t := i32) h3.arena vs3.arena ⋆
        (array64 (hp - 2304#64) e3 ⋆ ArrSet h3 instRestAr vs3 ⋆ R)) m3) :
      wp Γ Q X (instBranchBinExpr hp h3.arena h3.values h3.level cref lit old_sz hdr0) m3 := by
  unfold instBranchBinExpr
  let h3c := h3.set_viv_cnt (h3.viv_cnt + 1#64)
  have r3c : VivRel F0 F_cur hp h0 vs0 e0 h3c vs3 e3 := viv_rel_viv_cnt r3
  have hb3c := r3c.bounds
  have hhdr0_get : vs3.arena[cref.toNat]?.getD 0#32 = hdr0 := by
    rw [hhdr0_eq, List.getElem?_eq_getElem hcref_lt3, Option.getD_some]
  have hold_sz_get : vs3.arena[cref.toNat + 2]?.getD 0#32 = old_sz := by
    rw [hold_sz_eq, List.getElem?_eq_getElem hcref2_lt3, Option.getD_some]
  have hold_sz_nat : old_sz.toNat = arenaClauseSize vs3.arena cref.toNat := by
    unfold arenaClauseSize; rw [hold_sz_get]
  have hkept_len2 : (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat
      old_sz.toNat).length = 2 := by
    have h2_le : 2 ≤ (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat
        (arenaClauseSize vs3.arena cref.toNat)).length := by
      have := hkept.2.2.2.1; rw [hcl3_3] at this; exact this
    have h_le2 := instKeptBv_len_le_two hkept.2.1 fun l hl => by
      simpa [hcl3_3] using hkept_sub htm0 l hl
    rw [hold_sz_nat]; exact Nat.le_antisymm h_le2 h2_le
  have hm3v := inst_view3 (inst_fold_ar hm_ar3)
  rw [show h3.arena = h3c.arena by rfl, show h3.values = h3c.values by rfl,
    show h3.level = h3c.level by rfl] at hm3v ⊢
  refine inst_bin_loop_wp (cref := cref) (old_sz := old_sz) (lit := lit)
    (K := instBinTailSub hp cref h3c.arena hdr0 old_sz) hb3c.cur_vars_le hb3c.max_vars_lt
    (by rw [hold_sz_nat]; exact hbd_c.2.1) (by rw [hold_sz_nat]; exact hbd_c.1)
    (show vs3.values.length = 2 * h3c.max_vars.toNat from r3c.lens .values (by decide))
    (show vs3.level.length = h3c.max_vars.toNat from r3c.lens .level (by decide))
    (fun k hk => by rw [hold_sz_nat] at hk; exact hbd_c.2.2.2.2.1 k hk)
    r3c.core.vals_domain (by rw [hkept_len2]; exact Nat.le_refl 2) hm3v
    fun b0 b1 ki hki h1 h2 h3_fn => ?_
  have hpair := inst_bin_pair_eq hkept_len2 h3_fn
  rw [hold_sz_nat] at hpair
  have hb0_lt : b0.toNat < 2 * h3.cur_vars.toNat := hkept.2.2.1 _ (by rw [hpair]; simp)
  have hb1_lt : b1.toNat < 2 * h3.cur_vars.toNat := hkept.2.2.1 _ (by rw [hpair]; simp)
  have hb0_ne := inst_bv32_ne_ff_of_lt hb0_lt r3.bounds.cur_vars_le r3.bounds.max_vars_lt
  have hb1_ne := inst_bv32_ne_ff_of_lt hb1_lt r3.bounds.cur_vars_le r3.bounds.max_vars_lt
  clear hm3v
  rw [show h3.arena = h3c.arena from rfl] at hm_ar3
  dsimp only [instBinTailSub]
  c0_hfast_nogrp_nobound
  refine wp_st32 (by fperm hm_ar3) (bv32_setWidth64_toNat cref) hcref_lt3
    fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (off := 472) (by decide) (FullHdr.slice_arena_garbage h3c) (by fperm hm1) ?_
  c0_hfast_nogrp_nobound
  refine wp_st_hdr64 (off := 472) (by decide) (FullHdr.set_arena_garbage_toBytes h3c _)
    (by fperm hm1) fun m2 hm2 => ?_; c0_hfast_nogrp_nobound
  refine inst_bin_decr_garb_tail_wp hBt hBin hQ' r3c hdw hoom3 r3c.dm href3
    hhdr0_get.symm hold_sz_get.symm (by rw [hold_sz_nat]; exact hbd_c.2.1)
    (by rw [hold_sz_nat]; exact hbd_c.1) (fun k hk hka => by
      rw [hold_sz_nat] at hk; have hlt := hbd_c.2.2.2.2.1 k hk
      rw [List.getElem?_eq_getElem hka, Option.getD_some] at hlt
      exact (inst_lit_bounds hlt hb3c.cur_vars_le hb3c.max_vars_lt).1)
    hb0_ne hb1_ne hb0_lt hb1_lt
    (by have := hkept.1; rw [hpair] at this; exact this) (inst_fold_ar ?_)
  rw [show (h3c.set_arena_garbage (h3c.arena_garbage +
      (3#64 + BitVec.setWidth 64 old_sz))).arena = h3c.arena from rfl]
  rw [← BitVec.add_assoc]; dsimp only [Arg.val] at hm2
  rw [ArrSet.congr_hdr (show h3.CfgEq (h3c.set_arena_garbage
    (h3c.arena_garbage + 3#64 + BitVec.setWidth 64 old_sz)) from rfl)] at hm2
  fperm [instRestAr] hm2

private theorem inst_shrink_ar_fin_ok {F_cur : List (List Nat)} {h3 : FullHdr} {vs3 : ArrVals}
    {cref lit hdr0 old_sz new_sz : BitVec 32} {arC : List (BitVec 32)}
    (hhdr0_get : vs3.arena[cref.toNat]?.getD 0#32 = hdr0)
    (hold_sz_nat : old_sz.toNat = arenaClauseSize vs3.arena cref.toNat)
    (hcref_lt3 : cref.toNat < vs3.arena.length)
    (hng3 : arenaClauseGarb vs3.arena cref.toNat = false)
    (hbd_c : InstClauseBd h3 vs3 cref.toNat)
    (hkept : InstKeptOk F_cur h3 vs3 cref.toNat lit)
    (hnsz_len : new_sz.toNat = (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat
      old_sz.toNat).length) (harC_len : arC.length = vs3.arena.length) (hin : ∀ j < new_sz.toNat,
    arC[cref.toNat + 3 + j]? = (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat
    old_sz.toNat)[j]?) (hout_c : ∀ i, i < cref.toNat + 3 ∨ cref.toNat + 3 + new_sz.toNat ≤ i →
    arC[i]? = vs3.arena[i]?)
    (hnsz_ge3 : 3 ≤ new_sz.toNat) :
    let ar2 := (arC.set (cref.toNat + 2) new_sz).set (cref.toNat + 1) 2#32
    let nh0 := if hdr0 &&& 4194304#32 ≠ 0#32 ∧ new_sz.toNat ≤ (hdr0 &&& 524287#32).toNat
      then (hdr0 &&& ~~~524287#32) ||| ((new_sz - 1#32) &&& 524287#32) else hdr0
    let nh1 := if nh0 &&& 8388608#32 = 0#32 then nh0 ||| 8388608#32 else nh0
    ∀ (ar_s : List (BitVec 32)), ar_s.length = vs3.arena.length →
      (nh0 &&& 8388608#32 = 0#32 →
        ar_s = ar2.set (cref.toNat + 3 + old_sz.toNat - 1) 4294967295#32) →
      (nh0 &&& 8388608#32 ≠ 0#32 → ar_s = ar2) →
      let ar_fin := ar_s.set cref.toNat nh1
      let mid := if arenaHdr vs3.arena cref.toNat &&& 8388608#32 = 0#32
                 then arenaHdr vs3.arena cref.toNat ||| 8388608#32
                 else arenaHdr vs3.arena cref.toNat
      ar_fin.length = vs3.arena.length ∧ ar_fin[cref.toNat]? = some nh1 ∧
        (nh1 &&& 524288#32 = mid &&& 524288#32 ∧ nh1 &&& 8388608#32 = mid &&& 8388608#32 ∧
         nh1 &&& 4194304#32 = mid &&& 4194304#32 ∧ nh1 &&& 2097152#32 = mid &&& 2097152#32 ∧
         nh1 &&& 16777216#32 = mid &&& 16777216#32) ∧
        ar_fin[cref.toNat + 1]? = some 2#32 ∧ ar_fin[cref.toNat + 2]? = some new_sz ∧
        (arenaHdr vs3.arena cref.toNat &&& 8388608#32 = 0#32 →
          ar_fin[cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat - 1]? =
            some 4294967295#32 ∧
          ∀ i, cref.toNat + 3 + new_sz.toNat ≤ i →
            i < cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat - 1 →
            ar_fin[i]?.getD 4294967295#32 ≠ 4294967295#32) ∧
        (arenaHdr vs3.arena cref.toNat &&& 8388608#32 ≠ 0#32 →
          ∀ i, cref.toNat + 3 + new_sz.toNat ≤ i →
            i < cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat →
            ar_fin[i]?.getD 4294967295#32 ≠ 4294967295#32) ∧
        (∀ i, i < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ i →
          ar_fin[i]? = vs3.arena[i]?) ∧
        (∀ l ∈ arenaClauseLits ar_fin cref.toNat, l < 2 * h3.cur_vars.toNat) ∧
        (List.map (· / 2) (arenaClauseLits ar_fin cref.toNat)).Nodup ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar_fin cref.toNat)) ∧
        arenaClauseGarb ar_fin cref.toNat = false := by
  intro ar2 nh0 nh1 ar_s hars_len hs0 hs1 ar_fin mid
  let keptBv := instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat old_sz.toNat
  have hnew_lt_old : new_sz.toNat < old_sz.toNat := by
    have := hkept.2.2.2.2; rw [← hold_sz_nat] at this; rw [hnsz_len]; exact this
  have hbd_osz : cref.toNat + 3 + old_sz.toNat ≤ vs3.arena.length := hold_sz_nat ▸ hbd_c.2.1
  have hosz_gt3 : 3 < old_sz.toNat := Nat.lt_of_le_of_lt hnsz_ge3 hnew_lt_old
  have hosz_ge1 : 1 ≤ old_sz.toNat := Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_of_lt hosz_gt3)
  have hend_eq : cref.toNat + 3 + old_sz.toNat - 1 = cref.toNat + 3 + (old_sz.toNat - 1) :=
    Nat.add_sub_assoc hosz_ge1 (cref.toNat + 3)
  have hnsz_le_p : new_sz.toNat ≤ old_sz.toNat - 1 := Nat.le_sub_one_of_lt hnew_lt_old
  have hp_lt_osz : old_sz.toNat - 1 < old_sz.toNat :=
    Nat.sub_lt (Nat.lt_trans (by decide : 0 < 3) hosz_gt3) (by decide)
  have hc_bds := inst_clause_idx_bounds hbd_osz (hold_sz_nat ▸ hbd_c.2.2.1)
  have har2_len : ar2.length = vs3.arena.length := by simp [ar2, harC_len]
  have hcref2_lt : cref.toNat + 2 < arC.length := harC_len.symm ▸ hc_bds.2.2.1
  have hcref1_lt : cref.toNat + 1 < (arC.set (cref.toNat + 2) new_sz).length :=
    (List.length_set ..).symm ▸ (harC_len.symm ▸ hc_bds.2.1)
  have hcref_ars : cref.toNat < ar_s.length := hars_len.symm ▸ hcref_lt3
  have hc_ne1 : cref.toNat ≠ cref.toNat + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
  have hc_ne2 : cref.toNat ≠ cref.toNat + 2 :=
    Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide))
  have hc1_ne2 : cref.toNat + 1 ≠ cref.toNat + 2 :=
    Nat.ne_of_lt (Nat.add_lt_add_left (by decide) _)
  have hc_lt_end : cref.toNat + 2 < cref.toNat + 3 + old_sz.toNat - 1 :=
    hend_eq.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) (Nat.le_add_right _ _)
  have hend_ne_c : cref.toNat ≠ cref.toNat + 3 + old_sz.toNat - 1 :=
    Nat.ne_of_lt (Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) hc_lt_end)
  have hend_ne_c1 : cref.toNat + 3 + old_sz.toNat - 1 ≠ cref.toNat + 1 :=
    Nat.ne_of_gt (Nat.lt_trans (Nat.add_lt_add_left (by decide) _) hc_lt_end)
  have hend_ne_c2 : cref.toNat + 3 + old_sz.toNat - 1 ≠ cref.toNat + 2 := Nat.ne_of_gt hc_lt_end
  have har2_pos : ar2[cref.toNat + 1]? = some 2#32 := by
    dsimp only [ar2]; rw [List.getElem?_set_self hcref1_lt]
  have har2_sz : ar2[cref.toNat + 2]? = some new_sz := by
    dsimp only [ar2]; rw [List.getElem?_set_ne hc1_ne2, List.getElem?_set_self hcref2_lt]
  have har2_in : ∀ j < new_sz.toNat, ar2[cref.toNat + 3 + j]? = keptBv[j]? := fun j hj => by
    dsimp only [ar2]
    rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (by decide) _) (Nat.le_add_right _ j))),
      List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (by decide) _) (Nat.le_add_right _ j))), hin j hj]
  have har2_out : ∀ i, i < cref.toNat + 1 ∨ (i ≠ cref.toNat + 1 ∧ i ≠ cref.toNat + 2 ∧
      (i < cref.toNat + 3 ∨ cref.toNat + 3 + new_sz.toNat ≤ i)) →
      ar2[i]? = vs3.arena[i]? := fun i hi => by
    dsimp only [ar2]; rcases hi with h1 | ⟨hn1, hn2, h34⟩
    · rw [List.getElem?_set_ne (Nat.ne_of_gt h1),
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans h1 (Nat.add_lt_add_left (by decide) _))),
        hout_c i (Or.inl (Nat.lt_trans h1 (Nat.add_lt_add_left (by decide) _)))]
    · rw [List.getElem?_set_ne hn1.symm, List.getElem?_set_ne hn2.symm, hout_c i h34]
  have har_fin_len : ar_fin.length = vs3.arena.length := by simp [ar_fin, hars_len]
  have hbits := viv_bv32_glue_shrk_bits hdr0 new_sz
  have hgl_iff : nh0 &&& 8388608#32 = 0#32 ↔ hdr0 &&& 8388608#32 = 0#32 := hbits.2.2.2.2.2
  have hhdr_fin : ar_fin[cref.toNat]? = some nh1 := by
    dsimp only [ar_fin]; rw [List.getElem?_set_self hcref_ars]
  have hpos_fin : ar_fin[cref.toNat + 1]? = some 2#32 := by
    dsimp only [ar_fin]; rw [List.getElem?_set_ne hc_ne1]
    by_cases h8 : nh0 &&& 8388608#32 = 0#32
    · rw [hs0 h8, List.getElem?_set_ne hend_ne_c1]; exact har2_pos
    · rw [hs1 h8]; exact har2_pos
  have hsz_fin : ar_fin[cref.toNat + 2]? = some new_sz := by
    dsimp only [ar_fin]; rw [List.getElem?_set_ne hc_ne2]
    by_cases h8 : nh0 &&& 8388608#32 = 0#32
    · rw [hs0 h8, List.getElem?_set_ne hend_ne_c2]; exact har2_sz
    · rw [hs1 h8]; exact har2_sz
  have hshrk0_fin : arenaHdr vs3.arena cref.toNat &&& 8388608#32 = 0#32 →
      ar_fin[cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat - 1]? = some 4294967295#32 ∧
      ∀ i, cref.toNat + 3 + new_sz.toNat ≤ i →
        i < cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat - 1 →
        ar_fin[i]?.getD 4294967295#32 ≠ 4294967295#32 := by
    intro h8
    have h8' : hdr0 &&& 8388608#32 = 0#32 := by simpa only [arenaHdr, hhdr0_get] using h8
    have hs_eq := hs0 (hgl_iff.mpr h8')
    have hidx_lt : cref.toNat + 3 + old_sz.toNat - 1 < ar2.length :=
      har2_len.symm ▸ (hend_eq.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hp_lt_osz _) hbd_osz)
    rw [← hold_sz_nat]
    refine ⟨?_, fun i hi1 hi2 => ?_⟩
    · dsimp only [ar_fin]
      rw [List.getElem?_set_ne hend_ne_c, hs_eq, List.getElem?_set_self hidx_lt]
    · have hc3_le : cref.toNat + 3 ≤ i := Nat.le_trans (Nat.le_add_right _ _) hi1
      have hi2' : i < cref.toNat + 3 + old_sz.toNat := Nat.lt_of_lt_of_le hi2 (Nat.sub_le _ 1)
      dsimp only [ar_fin]
      rw [List.getElem?_set_ne
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hc3_le)),
        hs_eq, List.getElem?_set_ne (Nat.ne_of_gt hi2),
        har2_out i (Or.inr
          ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hc3_le),
           Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hc3_le),
           Or.inr hi1⟩)]
      have hki := hbd_c.2.2.2.2.2 (i - (cref.toNat + 3))
        (by rw [← hold_sz_nat]; exact Nat.sub_lt_left_of_lt_add hc3_le hi2')
      simpa only [Nat.add_sub_of_le hc3_le] using hki
  have hshrk1_fin : arenaHdr vs3.arena cref.toNat &&& 8388608#32 ≠ 0#32 →
      ∀ i, cref.toNat + 3 + new_sz.toNat ≤ i →
        i < cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat →
        ar_fin[i]?.getD 4294967295#32 ≠ 4294967295#32 := by
    intro h8 i hi1 hi2
    have h8' : hdr0 &&& 8388608#32 ≠ 0#32 := by simpa only [arenaHdr, hhdr0_get] using h8
    have hn8 : nh0 &&& 8388608#32 ≠ 0#32 := fun h => h8' (hgl_iff.mp h)
    have hc3_le : cref.toNat + 3 ≤ i := Nat.le_trans (Nat.le_add_right _ _) hi1
    rw [← hold_sz_nat] at hi2
    dsimp only [ar_fin]
    rw [List.getElem?_set_ne
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hc3_le)),
      hs1 hn8, har2_out i (Or.inr
        ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hc3_le),
         Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hc3_le),
         Or.inr hi1⟩)]
    have hki := hbd_c.2.2.2.2.2 (i - (cref.toNat + 3))
      (by rw [← hold_sz_nat]; exact Nat.sub_lt_left_of_lt_add hc3_le hi2)
    simpa only [Nat.add_sub_of_le hc3_le] using hki
  have hout_fin : ∀ i, i < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ i →
      ar_fin[i]? = vs3.arena[i]? := by
    intro i hi
    rw [← hold_sz_nat] at hi
    have hne_c : cref.toNat ≠ i := by
      rcases hi with h1 | h2
      · exact Nat.ne_of_gt h1
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ _)) h2)
    have hne_end : cref.toNat + 3 + old_sz.toNat - 1 ≠ i := by
      rcases hi with h1 | h2
      · exact Nat.ne_of_gt (Nat.lt_trans h1
          (Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) hc_lt_end))
      · exact Nat.ne_of_lt
          (Nat.lt_of_lt_of_le (hend_eq.symm ▸ Nat.add_lt_add_left hp_lt_osz _) h2)
    have hout2 : i < cref.toNat + 1 ∨ (i ≠ cref.toNat + 1 ∧ i ≠ cref.toNat + 2 ∧
        (i < cref.toNat + 3 ∨ cref.toNat + 3 + new_sz.toNat ≤ i)) := by
      rcases hi with h1 | h2
      · exact Or.inl (Nat.lt_trans h1 (Nat.lt_succ_self _))
      · have hc3_le : cref.toNat + 3 ≤ i := Nat.le_trans (Nat.le_add_right _ _) h2
        exact Or.inr
          ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hc3_le),
           Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hc3_le),
           Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hnew_lt_old) _) h2)⟩
    dsimp only [ar_fin]
    rw [List.getElem?_set_ne hne_c]; by_cases h8 : nh0 &&& 8388608#32 = 0#32
    · rw [hs0 h8, List.getElem?_set_ne hne_end]; exact har2_out i hout2
    · rw [hs1 h8]; exact har2_out i hout2
  have hlits_fin_eq : arenaClauseLits ar_fin cref.toNat = keptBv.map BitVec.toNat := by
    unfold arenaClauseLits
    have hsz_e : arenaClauseSize ar_fin cref.toNat = new_sz.toNat := by
      unfold arenaClauseSize; rw [hsz_fin, Option.getD_some]
    rw [hsz_e]
    refine List.ext_getElem? fun j => ?_; by_cases hj : j < new_sz.toNat
    · rw [List.getElem?_map, List.getElem?_take_of_lt hj, List.getElem?_drop, List.getElem?_map]
      have h_in_fin : ar_fin[cref.toNat + 3 + j]? = keptBv[j]? := by
        dsimp only [ar_fin]
        rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
            (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ j)))]
        by_cases h8 : nh0 &&& 8388608#32 = 0#32
        · rw [hs0 h8, List.getElem?_set_ne (hend_eq ▸ Nat.ne_of_gt
            (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hj hnsz_le_p) _))]; exact har2_in j hj
        · rw [hs1 h8]; exact har2_in j hj
      rw [h_in_fin]
    · rw [List.getElem?_map,
        List.getElem?_eq_none (Nat.le_trans (List.length_take_le _ _) (Nat.ge_of_not_lt hj)),
        Option.map_none, List.getElem?_map,
        List.getElem?_eq_none (hnsz_len ▸ Nat.ge_of_not_lt hj), Option.map_none]
  have hgarb_fin : arenaClauseGarb ar_fin cref.toNat = false := by
    unfold arenaClauseGarb arenaHdr
    rw [hhdr_fin, Option.getD_some]
    have h524 : nh1 &&& 524288#32 = arenaHdr vs3.arena cref.toNat &&& 524288#32 := by
      have h1 : nh1 &&& 524288#32 = mid &&& 524288#32 := by
        simpa only [nh1, nh0, BitVec.le_def, mid, arenaHdr, hhdr0_get] using hbits.1
      rw [h1]; dsimp only [mid]
      by_cases hm8 : arenaHdr vs3.arena cref.toNat &&& 8388608#32 = 0#32 <;>
        simp only [hm8, ↓reduceIte]
      exact (viv_bv32_bit_disj _ 524288#32 8388608#32 (by decide)).1
    rw [h524]; exact hng3
  have hbits' : nh1 &&& 524288#32 = mid &&& 524288#32 ∧
      nh1 &&& 8388608#32 = mid &&& 8388608#32 ∧ nh1 &&& 4194304#32 = mid &&& 4194304#32 ∧
      nh1 &&& 2097152#32 = mid &&& 2097152#32 ∧ nh1 &&& 16777216#32 = mid &&& 16777216#32 := by
    simpa only [nh1, nh0, BitVec.le_def, mid, arenaHdr, hhdr0_get] using ⟨hbits.1, hbits.2.1,
      hbits.2.2.1, hbits.2.2.2.1, hbits.2.2.2.2.1⟩
  have hkv : keptBv = instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat
      (arenaClauseSize vs3.arena cref.toNat) := by
    dsimp only [keptBv]; rw [hold_sz_nat]
  refine ⟨har_fin_len, hhdr_fin, hbits', hpos_fin, hsz_fin, hshrk0_fin, hshrk1_fin, hout_fin,
    ?_, ?_, ?_, hgarb_fin⟩
  · rw [hlits_fin_eq, hkv]; exact hkept.2.2.1
  · rw [hlits_fin_eq, hkv]; exact hkept.2.1
  · rw [hlits_fin_eq, hkv]; exact hkept.1

private theorem inst_shrink_unwatch_elim_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF
    Nat} {F_cur : List (List Nat)} (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec) {hp :
    BitVec 64} {h0 h3 : FullHdr} {vs0 vs3 : ArrVals} {e0 e3 : List (BitVec 64)} {cref hdr0
    old_sz l0 : BitVec 32} {R : Mem 64 → Prop} {m3 : Mem 64} {K : Expr Val Cont [i64]} (r3c :
    VivRel F0 F_cur hp h0 vs0 e0 (h3.set_viv_cnt (h3.viv_cnt + 1#64)) vs3 e3) (hdw :
    DenseWatchLargeOk h0 vs0) (hoom3 : h3.oom = 0#64) (href3 : cref.toNat ∈ arenaClauseRefs
    vs3.arena h3.arena_len.toNat) (hng3 : arenaClauseGarb vs3.arena cref.toNat = false)
    (hcref3_lt3 : cref.toNat + 3 < vs3.arena.length) (hl0_eq : l0 = vs3.arena[cref.toNat +
    3]'hcref3_lt3) (hold_sz_nat : old_sz.toNat = arenaClauseSize vs3.arena cref.toNat)
    (hbd_c : InstClauseBd h3 vs3 cref.toNat) (hm_ar3 : (Eq ((h3.set_viv_cnt (h3.viv_cnt +
    1#64)).At hp) ⋆ array (t := i32) h3.arena vs3.arena ⋆ (array64 (hp - 2304#64) e3 ⋆ ArrSet h3
    instRestAr vs3 ⋆ R)) m3)
    (hK : ∀ (wus4 : BitVec 64) (wv4 ws4 fl0' : List (BitVec 32)) (m4' : Mem 64),
      let h3c := h3.set_viv_cnt (h3.viv_cnt + 1#64)
      let h_uw := h3c.set_wusable wus4
      let vs_uw' := { vs3 with watch_vec := wv4, watch_stk := ws4, flags := fl0' }
      h3c.CfgEq h_uw → DenseHdrBounds h_uw →
      ArrLensOk h_uw vivFullArrs { vs3 with watch_vec := wv4, watch_stk := ws4 } →
      ModeWatchesInv F_cur h_uw.cur_vars.toNat h_uw.arena_len.toNat h_uw.wlen.toNat h_uw.dense_mode
        vs3.arena wv4 ws4 →
      (DenseWatchLargeOk h_uw { vs3 with watch_vec := wv4, watch_stk := ws4 } ∧
        ∀ l < 2 * h_uw.cur_vars.toNat, ∀ pr ∈ arenaWatchLargePairs ws4 (watchOff wv4 l)
          (watchSize wv4 l), pr.2 ≠ cref) →
      fl0'.length = vs3.flags.length →
      (Eq (h_uw.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆ ArrSet h_uw vivFullArrs vs_uw' ⋆ R) m4' →
      wp Γ Q X K m4') :
    wp Γ Q X (instBranchShrinkSlice hp cref h3.arena hdr0 old_sz l0 K) m3 := by
  let h3c := h3.set_viv_cnt (h3.viv_cnt + 1#64)
  have hb3c := r3c.bounds
  have hm_pre := inst_fold_ar hm_ar3
  clear hm_ar3
  have hc_bds := inst_clause_idx_bounds hbd_c.2.1 hbd_c.2.2.1
  have h3_4_lt : cref.toNat + 4 < vs3.arena.length := hc_bds.2.2.2.2.1
  have hal30 : h3c.arena_len.toNat < 2 ^ 30 :=
    (inst_lt_2_30_of_dimacs hb3c.arena_len_le hb3c.arena_cap_lt).1
  have hcr30 : (cref &&& 0xC0000000#32) = 0#32 :=
    viv_bv32_bit30_31_zero_of_lt (inst_lt_2_30_of_dimacs (Nat.le_refl _)
      (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_add_right _ _)) hbd_c.1)).1
  have hl0_lt3 : l0.toNat < 2 * h3c.cur_vars.toNat := by
    rw [hl0_eq]
    exact r3c.core.arena.lits_lt cref.toNat href3 hng3 _
      ((arenaClauseLits_mem_iff hbd_c.2.1).mpr ⟨0, hc_bds.2.2.2.2.2.1, by
        rw [List.getElem?_eq_getElem hcref3_lt3]; rfl⟩)
  have hl1_lt3 : (vs3.arena[cref.toNat + 4]'h3_4_lt).toNat < 2 * h3c.cur_vars.toNat :=
    r3c.core.arena.lits_lt cref.toNat href3 hng3 _
      ((arenaClauseLits_mem_iff hbd_c.2.1).mpr ⟨1, hc_bds.2.2.2.2.2.2, by
        rw [List.getElem?_eq_getElem h3_4_lt]; rfl⟩)
  have hwat0 : WatchesInv F_cur h3c.cur_vars.toNat h3c.arena_len.toNat h3c.wlen.toNat
      vs3.arena vs3.watch_vec vs3.watch_stk := by
    simpa [ModeWatchesInv, r3c.dm] using r3c.core.watches
  rw [ArrSet.congr_hdr (show h3.CfgEq h3c from rfl)] at hm_pre
  refine viv_unwatch_one_wp hUnw vivFullArrs_nodup (by decide) hb3c r3c.lens
    r3c.core.watches (by fperm hm_pre)
    fun wus1 wv1 ws1 m1 _ hb1 hlen1 hwat1 hsub1_fn habs1_fn hm1 => ?_
  let h_u1 := h3c.set_wusable wus1
  let vs_u1 := { vs3 with watch_vec := wv1, watch_stk := ws1 }
  have hm1' : (Eq (h_u1.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
      ArrSet h_u1 vivFullArrs vs_u1 ⋆ R) m1 := by fperm hm1
  have hm1_ar := inst_view_ar hm1'
  clear hm1' hm1
  rw [show h3.arena = h_u1.arena from rfl]
  c0_hfast_nogrp_nobound
  refine wp_ld32 (by fperm hm1_ar) (bv32_zext64_add_toNat cref 4 rfl (by decide)) h3_4_lt ?_
  have hm1_full := inst_fold_ar hm1_ar; clear hm1_ar
  refine viv_unwatch_one_wp hUnw vivFullArrs_nodup (by decide) hb1 hlen1 hwat1
    (by fperm hm1_full)
    fun wus4 wv4 ws4 m4 _ hb_uw hlen_uw hmw_uw hsub2_fn habs2_fn hm4 => ?_
  let h_uw := h3c.set_wusable wus4
  let vs_uw := { vs3 with watch_vec := wv4, watch_stk := ws4 }
  rw [hdr_set_wus_wus h3c wus1 wus4] at hb_uw hlen_uw hmw_uw hm4
  change ArrLensOk h_uw vivFullArrs vs_uw at hlen_uw
  change (Eq (h_uw.At hp) ⋆ ArrSet h_uw vivFullArrs vs_uw ⋆
    (array64 (hp - 2304#64) e3 ⋆ R)) m4 at hm4
  have hdw4_ok : DenseWatchLargeOk h_uw vs_uw ∧ ∀ l < 2 * h_uw.cur_vars.toNat,
        ∀ pr ∈ arenaWatchLargePairs vs_uw.watch_stk (watchOff vs_uw.watch_vec l)
          (watchSize vs_uw.watch_vec l), pr.2 ≠ cref := by
    have hdw3 := r3c.dw hdw
    have hsub1 := hsub1_fn r3c.dm F_cur h3c.arena_len.toNat vs3.arena hal30 hwat0
    have habs1 := habs1_fn hl0_lt3 hcr30 r3c.dm F_cur h3c.arena_len.toNat vs3.arena
      hal30 hwat0 (hdw3 r3c.dm _ hl0_lt3).1
    have hdm_u1 : h_u1.dense_mode = 0#64 := r3c.dm
    have hwat1' : WatchesInv F_cur h_u1.cur_vars.toNat h_u1.arena_len.toNat
        h_u1.wlen.toNat vs_u1.arena vs_u1.watch_vec vs_u1.watch_stk := by
      dsimp only [ModeWatchesInv, h_u1, h3c] at hwat1
      rwa [ite_eq_left hdm_u1] at hwat1
    have hsub2 := hsub2_fn hdm_u1 F_cur h_u1.arena_len.toNat vs_u1.arena hal30 hwat1'
    have habs2 := habs2_fn hl1_lt3 hcr30 hdm_u1 F_cur h_u1.arena_len.toNat vs_u1.arena
      hal30 hwat1' ((hsub1 _ hl1_lt3).map _ |>.nodup (hdw3 r3c.dm _ hl1_lt3).1)
    exact viv_denseWatchLargeOk_unwatch_two (h2 := h_uw) (vs2 := vs_uw)
      hdw3 r3c.dm hoom3 hng3 hl0_lt3 hl1_lt3
      (by rw [hl0_eq, List.getElem?_eq_getElem hcref3_lt3, Option.getD_some])
      (by rw [List.getElem?_eq_getElem h3_4_lt, Option.getD_some])
      hsub1 habs1 hsub2 habs2 rfl rfl rfl r3c.dm
  have hsub_cm : vivCommitArrs ⊆ vivFullArrs := by decide
  have hm4' : (Eq (h_uw.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
      ArrSet h_uw vivFullArrs vs_uw ⋆ R) m4 := by fperm hm4
  have hmc4 := viv_carve_x hsub_cm vivFullArrs_nodup (by decide) hm4'
  have hlen_uwc := viv_arrLensOk_subset hsub_cm hlen_uw
  refine viv_commit_elim_c_if_wp hb_uw hlen_uwc rfl
    (by rw [hold_sz_nat]; exact hbd_c.2.1) (by rw [hold_sz_nat]; exact hbd_c.1)
    (fun k hk hk_lt => by
      rw [hold_sz_nat] at hk
      have hk_lt2 := hbd_c.2.2.2.2.1 k hk
      rw [List.getElem?_eq_getElem hk_lt, Option.getD_some] at hk_lt2
      exact (inst_lit_bounds hk_lt2 hb3c.cur_vars_le hb3c.max_vars_lt).1)
    hmc4 fun fl0' m4' hfl0' hm4' => ?_
  exact hK wus4 wv4 ws4 fl0' m4' rfl hb_uw hlen_uw
    hmw_uw hdw4_ok hfl0' (viv_merge_x hsub_cm vivFullArrs_nodup vivCommitArrs_nodup
      rfl (inst_unowned_fl_commit vs_uw fl0') hm4')

private noncomputable def instBranchShrinkExpr (hp ar_ptr vals_ptr lvl_ptr : BitVec 64)
    (cref lit hdr0 old_sz l0 : BitVec 32) : Expr Val Cont [i64] :=
  instBranchShrinkSlice hp cref ar_ptr hdr0 old_sz l0
    (instFilterLoopSub cref vals_ptr lvl_ptr lit ar_ptr old_sz
      (instShrinkCommitSub hp cref ar_ptr hdr0 old_sz))

private theorem inst_branch_shrink_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
      {F_cur : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) (hUnw
      : Γ.Has "kissat_unwatch_large" unwatchLargeSpec) (hMarkAdded : Γ.Has
      "kissat_mark_added_literal" Limits.markAddedLiteralSpec) (hUnreason : Γ.Has
      "kissat_vivify_unreason" vivUnreasonSpec) (hBestWatchSlice : Γ.Has
      "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec) (hPush : Γ.Has
      "kissat_push_watch" pushWatchSpec) {hp : BitVec 64} {h0 h3 : FullHdr} {vs0 vs3 :
      ArrVals} {e0 e3 : List (BitVec 64)} {cref lit hdr0 old_sz l0 : BitVec 32} {R : Mem 64 →
      Prop} {m3 : Mem 64} (hQ' : InstPostQ F0 F_cur hp h0 vs0 e0 R Q)
      (r3 : VivRel F0 F_cur hp h0 vs0 e0 h3 vs3 e3) (hdw : DenseWatchLargeOk h0 vs0)
      (hoom3 : h3.oom = 0#64) (href3 : cref.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat)
      (hng3 : arenaClauseGarb vs3.arena cref.toNat = false)
      (hcref_lt3 : cref.toNat < vs3.arena.length)
      (hcref2_lt3 : cref.toNat + 2 < vs3.arena.length)
      (hcref3_lt3 : cref.toNat + 3 < vs3.arena.length)
      (hhdr0_eq : hdr0 = vs3.arena[cref.toNat]'hcref_lt3)
      (hold_sz_eq : old_sz = vs3.arena[cref.toNat + 2]'hcref2_lt3)
      (hl0_eq : l0 = vs3.arena[cref.toNat + 3]'hcref3_lt3)
      (hbd_c : InstClauseBd h3 vs3 cref.toNat) (hkept : InstKeptOk F_cur h3 vs3 cref.toNat lit)
      (hcl3_ge4 : 4 ≤ h3.cur_level.toNat) (hdm3 : h3.dense_mode = 0#64)
      (hcl3_le : h3.cur_level.toNat ≤ h0.cur_level.toNat)
      (hm_ar3 : (Eq ((h3.set_viv_cnt (h3.viv_cnt + 1#64)).At hp) ⋆
        array (t := i32) h3.arena vs3.arena ⋆
        (array64 (hp - 2304#64) e3 ⋆ ArrSet h3 instRestAr vs3 ⋆ R)) m3) :
      wp Γ Q X (instBranchShrinkExpr hp h3.arena h3.values h3.level cref lit hdr0 old_sz l0)
        m3 := by
  unfold instBranchShrinkExpr
  let h3c := h3.set_viv_cnt (h3.viv_cnt + 1#64)
  have r3c : VivRel F0 F_cur hp h0 vs0 e0 h3c vs3 e3 := viv_rel_viv_cnt r3
  have hb3c := r3c.bounds
  have hhdr0_get : vs3.arena[cref.toNat]?.getD 0#32 = hdr0 := by
    rw [hhdr0_eq, List.getElem?_eq_getElem hcref_lt3, Option.getD_some]
  have hold_sz_get : vs3.arena[cref.toNat + 2]?.getD 0#32 = old_sz := by
    rw [hold_sz_eq, List.getElem?_eq_getElem hcref2_lt3, Option.getD_some]
  have hold_sz_nat : old_sz.toNat = arenaClauseSize vs3.arena cref.toNat := by
    unfold arenaClauseSize; rw [hold_sz_get]
  refine inst_shrink_unwatch_elim_wp hUnw r3c hdw hoom3 href3 hng3 hcref3_lt3 hl0_eq
    hold_sz_nat hbd_c hm_ar3 fun wus4 wv4 ws4 fl0' m4' hcfg_full_uw hb_uw hlen_uw hmw_uw hdw4_ok
      hfl0' hm_uw_full => ?_
  let h_uw := h3c.set_wusable wus4
  let vs_uw' := { vs3 with watch_vec := wv4, watch_stk := ws4, flags := fl0' }
  have r_uw : VivRel F0 F_cur hp h0 vs0 e0 h_uw vs_uw' e3 :=
    inst_uw_rel r3c hdw4_ok.1 hb_uw (viv_arrLensOk_subset (by decide) hlen_uw) hmw_uw hfl0'
  have hm3_uw := inst_view3 hm_uw_full
  clear hm_uw_full
  refine inst_filter_loop_wp (cref := cref) (old_sz := old_sz) (lit := lit)
    (K := instShrinkCommitSub hp cref h3.arena hdr0 old_sz)
    hb_uw.cur_vars_le hb_uw.max_vars_lt
    (by dsimp only [vs_uw']; rw [hold_sz_nat]; exact hbd_c.2.1)
    (by rw [hold_sz_nat]; exact hbd_c.1)
    (r_uw.lens .values (by decide)) (r_uw.lens .level (by decide))
    (fun k hk => by dsimp only [vs_uw']; rw [hold_sz_nat] at hk; exact hbd_c.2.2.2.2.1 k hk)
    r_uw.core.vals_domain hm3_uw fun new_sz ki arC mC hnsz_len harC_len hin hout_c hmC => ?_
  let keptBv := instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat old_sz.toNat
  change new_sz.toNat = keptBv.length at hnsz_len
  change ∀ j < new_sz.toNat, arC[cref.toNat + 3 + j]? = keptBv[j]? at hin
  have hnsz_ge3 : 3 ≤ new_sz.toNat := by
    rw [hnsz_len]; dsimp only [keptBv]; rw [hold_sz_nat]
    exact Nat.le_trans (Nat.le_sub_of_add_le hcl3_ge4) hkept.2.2.2.1
  have hnsz_lt : new_sz.toNat < old_sz.toNat := by
    rw [hnsz_len]; dsimp only [keptBv]; rw [hold_sz_nat]; exact hkept.2.2.2.2
  have hnsz_mv : new_sz.toNat ≤ h_uw.max_vars.toNat := by
    rw [hnsz_len]; dsimp only [keptBv]; rw [hold_sz_nat]
    exact Nat.le_trans (inst_nodup_div2_len_le hkept.2.1 hkept.2.2.1) hb_uw.cur_vars_le
  have hm_ar0 := inst_view_ar (inst_fold3 (by
    change (Eq (h_uw.At hp) ⋆ array (t := i32) h_uw.arena arC ⋆
      array (t := i8) h_uw.values ({ vs_uw' with arena := arC }).values ⋆
      array (t := i32) h_uw.level ({ vs_uw' with arena := arC }).level ⋆
      (array64 (hp - 2304#64) e3 ⋆ ArrSet h_uw instRest3 { vs_uw' with arena := arC } ⋆ R)) mC
    exact hmC))
  rw [show h_uw.arena = h3.arena from rfl, inst_restAr_set h_uw vs_uw' arC] at hm_ar0
  have hm_ar := instArTail_box hm_ar0
  clear hm_ar0 hmC
  dsimp only [instShrinkCommitSub]
  c0_hfast_nogrp_nobound
  refine wp_st32 hm_ar (bv32_zext64_add_toNat cref 2 rfl (by decide))
    (by rw [harC_len]; exact hcref2_lt3) fun m1 hm1 => ?_
  c0_hfast_nogrp_nobound
  refine wp_st32 hm1 (bv32_zext64_add_toNat cref 1 rfl (by decide))
    (by rw [List.length_set, harC_len]; exact (inst_clause_idx_bounds hbd_c.2.1 hbd_c.2.2.1).2.1)
    fun m_ar2 hm2 => ?_
  dsimp only [Arg.val] at hm2
  let ar2 := (arC.set (cref.toNat + 2) new_sz).set (cref.toNat + 1) 2#32
  have har2_len : ar2.length = vs3.arena.length := by simp [ar2, harC_len]
  have hm_ar2 : (array (t := i32) h3.arena ar2 ⋆ InstArTailBox hp h_uw e3 vs_uw' R) m_ar2 := hm2
  let nh0_ref : BitVec 32 :=
    if hdr0 &&& 4194304#32 ≠ 0#32 ∧ new_sz.toNat ≤ (hdr0 &&& 524287#32).toNat
    then (hdr0 &&& ~~~524287#32) ||| ((new_sz - 1#32) &&& 524287#32) else hdr0
  refine wp_join_group (ts := [i32]) (fun (nh0, ()) mo => nh0 = nh0_ref ∧
      (array (t := i32) h3.arena ar2 ⋆ InstArTailBox hp h_uw e3 vs_uw' R) mo) ?_ ?_
  · intro _ (nh0, ()) mo ⟨hnh0, hmo⟩
    subst hnh0; rw [Blocks.get_here]; dsimp only [dfv]
    let nh1_ref : BitVec 32 :=
      if nh0_ref &&& 8388608#32 = 0#32 then nh0_ref ||| 8388608#32 else nh0_ref
    refine wp_join_group (ts := [i32])
      (fun (nh1, ()) mo => ∃ ar_s : List (BitVec 32), nh1 = nh1_ref ∧
        ar_s.length = vs3.arena.length ∧ (nh0_ref &&& 8388608#32 = 0#32 →
          ar_s = ar2.set (cref.toNat + 3 + old_sz.toNat - 1) 4294967295#32) ∧
        (nh0_ref &&& 8388608#32 ≠ 0#32 → ar_s = ar2) ∧
        (array (t := i32) h3.arena ar_s ⋆ InstArTailBox hp h_uw e3 vs_uw' R) mo) ?_ ?_
    · intro _ (nh1, ()) mo ⟨ar_s, hnh1, hars_len, hs0, hs1, hmo⟩
      subst hnh1; rw [Blocks.get_here]; dsimp only [dfv]
      have hcref_ars : cref.toNat < ar_s.length := by rw [hars_len]; exact hcref_lt3
      c0_hfast_nogrp_nobound
      refine wp_st32 hmo (bv32_setWidth64_toNat cref) hcref_ars fun m_s hm_s => ?_
      dsimp only [Arg.val] at hm_s
      obtain ⟨har_fin_len, hhdr_fin, hbits, hpos_fin, hsz_fin, hshrk0_fin, hshrk1_fin,
        hout_fin, hlits_lt, hlits_nd, hlits_ent, hgarb_fin⟩ :=
        inst_shrink_ar_fin_ok hhdr0_get hold_sz_nat hcref_lt3 hng3 hbd_c hkept hnsz_len
          harC_len hin hout_c hnsz_ge3 ar_s hars_len hs0 hs1
      have har_ptr_uw : h_uw.arena = h3.arena := rfl
      have hm_s' : (Eq (h_uw.At hp) ⋆ array (t := i32) h_uw.arena (ar_s.set cref.toNat nh1_ref) ⋆
          (array64 (hp - 2304#64) e3 ⋆ ArrSet h_uw instRestAr vs_uw' ⋆ R)) m_s := by
        rw [har_ptr_uw]; exact instArTail_unbox hm_s
      have hm_fin := inst_fold_ar hm_s'
      let vs_fin : ArrVals := { vs_uw' with arena := ar_s.set cref.toNat nh1_ref }
      have hm_fin' : (Eq (h_uw.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
          ArrSet h_uw vivFullArrs vs_fin ⋆ R) m_s := hm_fin
      refine inst_mark_added_loop_wp hMarkAdded (h := h_uw) (vs := vs_fin)
        (cref := cref) (new_sz := new_sz) hb_uw
        (viv_arrLensOk_set_arena r_uw.lens (har_fin_len.trans (r_uw.lens .arena (by decide))))
        (by dsimp only [vs_fin]; rw [List.length_set, hars_len]
            exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hnsz_lt) _)
              (hold_sz_nat ▸ hbd_c.2.1))
        (Nat.lt_trans (Nat.add_lt_add_left hnsz_lt _) (hold_sz_nat ▸ hbd_c.1)) hm_fin' _
        fun fl'' gu'' m'' hfl'' hgu'' hgu23'' hm'' => ?_
      rw [← har_ptr_uw]
      exact inst_shrink_post_wp hBt hUnreason hBestWatchSlice hPush hQ' r_uw hdw
        hfl'' hgu'' hgu23'' hdm3 hoom3 hcl3_le href3
        hdw4_ok.2 hnsz_ge3 (by rw [← hold_sz_nat]; exact hnsz_lt)
        hnsz_mv nh1_ref hhdr_fin hbits hpos_fin hsz_fin hshrk0_fin hshrk1_fin
        har_fin_len hout_fin hlits_lt hlits_nd hlits_ent hgarb_fin hm''
    · intro _Js hJs; c0_hfast_nogrp_nobound
      · have h8 : nh0_ref &&& 8388608#32 = 0#32 := by assumption
        have hosz_gt3 : 3 < old_sz.toNat := Nat.lt_of_le_of_lt hnsz_ge3 hnsz_lt
        have hidx_lt : cref.toNat + 3 + old_sz.toNat - 1 < ar2.length := by
          rw [har2_len, Nat.add_sub_assoc
            (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_of_lt hosz_gt3)) (cref.toNat + 3)]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left
            (Nat.sub_lt (Nat.lt_trans (by decide : 0 < 3) hosz_gt3) (by decide)) _)
            (hold_sz_nat ▸ hbd_c.2.1)
        refine wp_st32 hmo (inst_cref3_add_sub1_toNat cref old_sz) hidx_lt fun m_p hm_p => ?_
        c0_hfast_nogrp_nobound
        exact hJs (nh0_ref ||| 8388608#32, ()) m_p
          ⟨ar2.set (cref.toNat + 3 + old_sz.toNat - 1) 4294967295#32,
            (ite_eq_left h8).symm, (List.length_set ..).trans har2_len,
            fun _ => rfl, fun h => absurd h8 h, hm_p⟩
      · have h8 : nh0_ref &&& 8388608#32 ≠ 0#32 := by assumption
        exact hJs (nh0_ref, ()) mo ⟨ar2, (ite_eq_right h8).symm,
          har2_len, fun h => absurd h h8, fun _ => rfl, hmo⟩
  · intro Jg hJg; c0_hfast_nogrp_nobound
    · have hred : hdr0 &&& 4194304#32 ≠ 0#32 := by assumption
      refine wp_join_group (ts := [i32]) (fun (x, ()) mo => x = nh0_ref ∧
          (array (t := i32) h3.arena ar2 ⋆ InstArTailBox hp h_uw e3 vs_uw' R) mo)
        (fun _ (x, ()) mo ⟨hx, hmo⟩ => by rw [Blocks.get_here]; exact hJg (x, ()) mo ⟨hx, hmo⟩)
        (fun _ hJi => by
          c0_hfast_nogrp_nobound
          · have hle' : new_sz.toNat ≤ (hdr0 &&& 524287#32).toNat := by assumption
            exact hJi (_, ()) m_ar2 ⟨(ite_eq_left ⟨hred, hle'⟩).symm, hm_ar2⟩
          · have hlt' : ¬new_sz.toNat ≤ (hdr0 &&& 524287#32).toNat := by assumption
            exact hJi (hdr0, ()) m_ar2 ⟨(ite_eq_right (fun h => hlt' h.2)).symm, hm_ar2⟩)
    · have hnr0 : hdr0 &&& 4194304#32 = 0#32 := by assumption
      exact hJg (hdr0, ()) m_ar2 ⟨(ite_eq_right (fun h => h.1 hnr0)).symm, hm_ar2⟩

private theorem inst_bd_c_of_cb {F_cur : List (List Nat)} {h3 : FullHdr} {vs3 : ArrVals} {cref
      : Nat} (ha : ArenaClausesInv F_cur h3.cur_vars.toNat h3.arena_len.toNat vs3.arena) (hb :
      DenseHdrBounds h3) (hal : h3.arena_len.toNat ≤ vs3.arena.length) (href : cref ∈
      arenaClauseRefs vs3.arena h3.arena_len.toNat) (hng : arenaClauseGarb vs3.arena cref =
      false) : InstClauseBd h3 vs3 cref := by
  have hal_bd := Nat.lt_of_le_of_lt hb.arena_len_le hb.arena_cap_lt
  have hcb := viv_arena_clause_bounds ha hal hal_bd
    (Nat.lt_of_le_of_lt hb.cur_vars_le hb.max_vars_lt) href hng
  exact ⟨Nat.lt_of_le_of_lt hcb.1 hal_bd, Nat.le_trans hcb.1 hal,
    Nat.le_trans (by decide : 2 ≤ 3) hcb.2.1,
    ha.lits_lt cref href hng, hcb.2.2.2.2.2.2.1, fun k hk => by
      have h0 := hcb.2.2.2.2.2.2.2.1 k hk
      have hlt : cref + 3 + k < vs3.arena.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_trans hcb.1 hal)
      rw [List.getElem?_eq_getElem hlt, Option.getD_some] at h0 ⊢; exact h0⟩

private noncomputable def instPostPropExpr (hp ar_ptr vals_ptr lvl_ptr hdr_ptr : BitVec 64)
    (cref lit : BitVec 32) : Expr Val Cont [i64] :=
  instPostPropSlice hp cref ar_ptr hdr_ptr
    (fun hdr0 old_sz => instBranchBinExpr hp ar_ptr vals_ptr lvl_ptr cref lit old_sz hdr0)
    (fun hdr0 old_sz l0 => instBranchShrinkExpr hp ar_ptr vals_ptr lvl_ptr cref lit hdr0 old_sz l0)

private theorem inst_post_prop_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat} {F_cur
      : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) (hUnw :
      Γ.Has "kissat_unwatch_large" unwatchLargeSpec) (hBin : Γ.Has
      "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec) (hMarkAdded : Γ.Has
      "kissat_mark_added_literal" Limits.markAddedLiteralSpec) (hUnreason : Γ.Has
      "kissat_vivify_unreason" vivUnreasonSpec) (hBestWatchSlice : Γ.Has
      "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec) (hPush : Γ.Has
      "kissat_push_watch" pushWatchSpec) {hp vals_ptr lvl_ptr : BitVec 64} {h0 h3 : FullHdr}
      {vs0 vs3 : ArrVals} {e0 e3 : List (BitVec 64)} {cref lit : BitVec 32} {tmp0 : List
      (BitVec 32)} {R : Mem 64 → Prop} {m3 : Mem 64} (hQ' : InstPostQ F0 F_cur hp h0 vs0 e0 R Q)
      (r3 : VivRel F0 F_cur hp h0 vs0 e0 h3 vs3 e3) (hdw : DenseWatchLargeOk h0 vs0) (hoom3 :
      h3.oom = 0#64) (href3 : cref.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat) (hng3
      : arenaClauseGarb vs3.arena cref.toNat = false) (hcref_lt3 : cref.toNat <
      vs3.arena.length) (hcref2_lt3 : cref.toNat + 2 < vs3.arena.length) (hcref3_lt3 :
      cref.toNat + 3 < vs3.arena.length) (hval_ptr : vals_ptr = h3.values) (hlvl_ptr : lvl_ptr
      = h3.level) (hbd_c : InstClauseBd h3 vs3 cref.toNat)
      (hkept : InstKeptOk F_cur h3 vs3 cref.toNat lit)
      (hkept_sub : h3.cur_level.toNat ≤ tmp0.length →
        ∀ l ∈ (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat
          (arenaClauseSize vs3.arena cref.toNat)).map BitVec.toNat,
          l ∈ (tmp0.take (h3.cur_level.toNat - 1)).map BitVec.toNat)
      (htm0 : h3.cur_level.toNat ≤ tmp0.length) (hcl3_ge3 : 3 ≤ h3.cur_level.toNat)
      (hcl3_le : h3.cur_level.toNat ≤ h0.cur_level.toNat)
      (hm_ar3 : (Eq (h3.At hp) ⋆ array (t := i32) h3.arena vs3.arena ⋆
        (array64 (hp - 2304#64) e3 ⋆ ArrSet h3 instRestAr vs3 ⋆ R)) m3) :
      wp Γ Q X (instPostPropExpr hp h3.arena vals_ptr lvl_ptr
        (h3.arena + BitVec.setWidth 64 cref * 4) cref lit) m3 := by
  subst hval_ptr; subst hlvl_ptr
  dsimp only [instPostPropExpr, instPostPropSlice]
  refine wp_ld32 (by fperm hm_ar3) (bv32_setWidth64_toNat cref) hcref_lt3 ?_
  c0_hfast_nogrp_nobound
  refine wp_ld32 (by fperm hm_ar3) (bv32_zext64_add_toNat cref 2 rfl (by decide)) hcref2_lt3 ?_
  c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (off := 1056) (by decide) (FullHdr.slice_viv_cnt h3) (by fperm hm_ar3) ?_
  c0_hfast_nogrp_nobound
  refine wp_st_hdr64 (off := 1056) (by decide) (FullHdr.set_viv_cnt_toBytes h3 _)
    (by fperm hm_ar3) fun m' hm' => ?_; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (off := 160) (by decide) (FullHdr.slice_cur_level _) hm' ?_
  c0_hfast_nogrp_nobound
  · have hcl3c_3 : (h3.set_viv_cnt (h3.viv_cnt + 1#64)).cur_level = 3#64 := by assumption
    refine inst_branch_bin_wp hBt hBin hQ' r3 hdw hoom3 href3 hcref_lt3 hcref2_lt3
      (lit := lit) (hdr0 := vs3.arena[cref.toNat]'hcref_lt3)
      (old_sz := vs3.arena[cref.toNat + 2]'hcref2_lt3) (m3 := m')
      rfl rfl hbd_c hkept hkept_sub htm0 hcl3c_3 ?_
    dsimp only [Arg.val] at hm'; fperm hm'
  · have hcl3c_ne3 : ¬(h3.set_viv_cnt (h3.viv_cnt + 1#64)).cur_level = 3#64 := by assumption
    have hcl3_ge4 : 4 ≤ h3.cur_level.toNat := by
      rcases Nat.eq_or_lt_of_le hcl3_ge3 with h3eq | hgt3
      · exact absurd (BitVec.eq_of_toNat_eq h3eq.symm) hcl3c_ne3
      · exact hgt3
    refine wp_ld32 (by fperm hm') (bv32_zext64_add_toNat cref 3 rfl (by decide)) hcref3_lt3 ?_
    refine inst_branch_shrink_wp hBt hUnw hMarkAdded hUnreason
      hBestWatchSlice hPush hQ' r3 hdw hoom3 href3 hng3
      hcref_lt3 hcref2_lt3 hcref3_lt3
      (lit := lit) (hdr0 := vs3.arena[cref.toNat]'hcref_lt3)
      (old_sz := vs3.arena[cref.toNat + 2]'hcref2_lt3)
      (l0 := vs3.arena[cref.toNat + 3]'hcref3_lt3) (m3 := m')
      rfl rfl rfl hbd_c hkept hcl3_ge4 r3.dm hcl3_le ?_
    dsimp only [Arg.val] at hm'; fperm hm'

private theorem inst_prop_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat} {F_cur
      : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) (hProp :
      Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec) (hUnw : Γ.Has "kissat_unwatch_large"
      unwatchLargeSpec) (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
      (hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec) (hUnreason
      : Γ.Has "kissat_vivify_unreason" vivUnreasonSpec) (hBestWatchSlice : Γ.Has
      "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec) (hPush : Γ.Has
      "kissat_push_watch" pushWatchSpec) {hp vals_ptr lvl_ptr : BitVec 64} {h0 h2 : FullHdr}
      {vs0 vs2 : ArrVals} {e0 e2 : List (BitVec 64)} {cref sz lit : BitVec 32} {tmp0 : List
      (BitVec 32)} {R : Mem 64 → Prop} {m2 : Mem 64} (hQ' : InstPostQ F0 F_cur hp h0 vs0 e0 R Q)
      (r2' : VivRel F0 F_cur hp h0 vs0 e0 h2 vs2 e2) (hdw : DenseWatchLargeOk h0 vs0) (hoom2 :
      h2.oom = 0#64) (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat) (hng2
      : arenaClauseGarb vs2.arena cref.toNat = false) (hval_ptr : vals_ptr = h2.cfg.values)
      (hlvl_ptr : lvl_ptr = h2.cfg.level) (hcl2 : h2.cur_level.toNat = sz.toNat) (hsz_ge : 3 ≤
      sz.toNat) (hcl2_le : sz.toNat ≤ h0.cur_level.toNat) (htm0 : sz.toNat ≤ tmp0.length)
      (hfdec_top2 : vs2.frame_dec[sz.toNat]?.getD 0#32 = lit) (hlit_mem2 : lit.toNat ∈
      arenaClauseLits vs2.arena cref.toNat) (har_sub_2 : ∀ l ∈ arenaClauseLits vs2.arena
      cref.toNat, l ∈ (tmp0.take sz.toNat).map BitVec.toNat ∨ vs2.values[l]?.getD 0#8 = 255#8
      ∧ (vs2.level[l / 2]?.getD 0#32).toNat = 0) (htmp_top : tmp0[sz.toNat - 1]? = some lit)
      (hfdec_mem2 : ∀ L, 1 ≤ L → L < sz.toNat → (vs2.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈
      arenaClauseLits vs2.arena cref.toNat) (hm2 : (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) e2
      ⋆ ArrSet h2 vivFullArrs vs2 ⋆ R) m2) : wp Γ Q X (instPropTailSub hp cref vals_ptr lvl_ptr
      lit (BitVec.setWidth 64 cref)) m2 := by
  refine viv_rel_prop_call hProp _ r2' hdw (by fperm hm2) _
    fun pr e3 h3 vs3 m3 r3 hvp hign hm3 => ?_
  have hcl3 : h3.cur_level.toNat = sz.toNat := by
    rw [show h3.cur_level = h2.cur_level from hvp.cur_level]; exact hcl2
  have hcl3_le : h3.cur_level.toNat ≤ h0.cur_level.toNat := hcl3.symm ▸ hcl2_le
  have hcl3_ge3 : 3 ≤ h3.cur_level.toNat := hcl3.symm ▸ hsz_ge
  c0_hfast_nogrp_nobound
  · refine inst_bt_rel_call_wp hBt _ r3 hm3 _ fun h4 vs4 m4 r4 hcl4 _ _ _ hm4 => ?_
    c0_hfast_nogrp_nobound
    exact hQ' 2#64 e3 h4 vs4 m4 r4 (fun h => absurd h (by decide))
      (by rw [hcl4]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.zero_le _))
      (Or.inr (Or.inr (Or.inl rfl))) (fun h => absurd h (by decide)) hm4
  · have hoom3 : h3.oom = 0#64 := by
      rcases hvp.ret with rfl | rfl | rfl
      · exact (hvp.on_0 rfl).2.2 hoom2
      · exact (hvp.on_1 rfl).1
      · exact absurd rfl (by assumption)
    refine wp_join_group (ts := [i64])
      (fun (btl, ()) mo => btl.toNat ≤ h3.cur_level.toNat ∧
        (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆ ArrSet h3 vivFullArrs vs3 ⋆ R) mo)
      (fun _ (btl, ()) mo ⟨_, hmo⟩ => by
        rw [Blocks.get_here]
        refine inst_bt_rel_call_wp hBt _ r3 hmo _ fun h4 vs4 m4 r4 hcl4 hoom4 _ _ hm4 => ?_
        c0_hfast_nogrp_nobound
        exact hQ' 0#64 e3 h4 vs4 m4 r4 (fun _ => hoom4.trans hoom3)
          (by rw [hcl4]; exact Nat.le_trans (Nat.min_le_left _ _) hcl3_le)
          (Or.inl rfl) (fun h => absurd h (by decide)) hm4)
      (fun _ hJs => ?_)
    c0_hfast_nogrp_nobound
    refine wp_ld_hdr64 (off := 160) (by decide) (FullHdr.slice_cur_level h3) (by fperm hm3) ?_
    c0_hfast_nogrp_nobound
    · refine wp_ld_hdr64 (off := 160) (by decide) (FullHdr.slice_cur_level h3) (by fperm hm3) ?_
      c0_hfast_nogrp_nobound
      refine hJs (h3.cur_level - 2#64, ()) m3 ⟨?_, hm3⟩
      have h2le : (2#64 : BitVec 64).toNat ≤ h3.cur_level.toNat := by assumption
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h2le)]; exact Nat.sub_le _ _
    · exact hJs (0#64, ()) m3 ⟨Nat.zero_le _, hm3⟩
  · have hpr1 : pr = 1#64 := by assumption
    have hon1 := hvp.on_1 hpr1
    have hoom3 : h3.oom = 0#64 := hon1.1
    have hconf3 : VivConflictOk F_cur h3 vs3 := hon1.2
    have hal3_len : vs3.arena.length = h3.arena_cap.toNat := r3.lens .arena (by decide)
    have hal3 : h3.arena_len.toNat ≤ vs3.arena.length := hal3_len ▸ r3.bounds.arena_len_le
    have href3 : cref.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat :=
      Eq.mpr (congrArg (cref.toNat ∈ ·) r3.refs)
        (Eq.mp (congrArg (cref.toNat ∈ ·) r2'.refs) href2)
    have hperm_cref := hvp.arena_perm.2 cref.toNat href2
    have hng3 : arenaClauseGarb vs3.arena cref.toNat = false := hperm_cref.2.1.trans hng2
    have hfdec_3 : vs3.frame_dec = vs2.frame_dec := hvp.unowned .frame_dec (by decide)
    have hfdec_top : vs3.frame_dec[h3.cur_level.toNat]?.getD 0#32 = lit := by
      rw [hfdec_3, hcl3]; exact hfdec_top2
    have hlit_mem3 : lit.toNat ∈ arenaClauseLits vs3.arena cref.toNat := by
      rw [hperm_cref.2.2.mem_iff]; exact hlit_mem2
    have har_sub3 : ∀ l ∈ arenaClauseLits vs3.arena cref.toNat,
        l ∈ (tmp0.take h3.cur_level.toNat).map BitVec.toNat ∨
        vs3.values[l]?.getD 0#8 = 255#8 ∧ (vs3.level[l / 2]?.getD 0#32).toNat = 0 := by
      intro l hl
      rw [hperm_cref.2.2.mem_iff] at hl
      rcases har_sub_2 l hl with hmem | ⟨hv0, hl0⟩
      · left; rwa [hcl3]
      · right
        have hll : l < 2 * h3.cur_vars.toNat := by
          rw [hvp.hdr.cur_vars]; exact r2'.core.arena.lits_lt cref.toNat href2 hng2 l hl
        exact inst_prop_lvl0_pres hvp (by rw [hvp.hdr.cur_vars] at hll; exact hll) hv0 hl0
    have hfdec_mem3 : ∀ L, 1 ≤ L → L < h3.cur_level.toNat →
        (vs3.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈ arenaClauseLits vs3.arena cref.toNat := by
      intro L h1L hL
      rw [hfdec_3, hperm_cref.2.2.mem_iff]
      exact hfdec_mem2 L h1L (by rw [hcl3] at hL; exact hL)
    have hkept := instKeptBv_props r3.core r3.nodup r3.fdec hconf3 hal3 href3 hng3
      hcl3_ge3 hfdec_top hlit_mem3 har_sub3
      (fun hl => by
        have hlt_tm : h3.cur_level.toNat - 1 < tmp0.length :=
          Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hcl3_ge3)
            (by decide)) hl
        rw [← Option.some_inj, ← List.getElem?_eq_getElem hlt_tm, hcl3]; exact htmp_top)
      hfdec_mem3
    have hbd_c := inst_bd_c_of_cb r3.core.arena r3.bounds hal3 href3 hng3
    have hc_bds := inst_clause_idx_bounds hbd_c.2.1 hbd_c.2.2.1
    have hval3 : vals_ptr = h3.values := by
      rw [hval_ptr, show h2.cfg.values = h3.cfg.values from
        (congrArg FullHdrCfg.values hvp.hdr.cfg).symm]
    have hlvl3 : lvl_ptr = h3.level := by
      rw [hlvl_ptr, show h2.cfg.level = h3.cfg.level from
        (congrArg FullHdrCfg.level hvp.hdr.cfg).symm]
    refine wp_ld_hdr64 (off := 112) (by decide) (FullHdr.slice_arena h3) (by fperm hm3) ?_
    c0_hfast_nogrp_nobound
    have hm_ar3 := inst_view_ar (hA := h3) hm3; clear hm3
    exact inst_post_prop_wp hBt hUnw hBin hMarkAdded hUnreason hBestWatchSlice hPush hQ'
      r3 hdw hoom3 href3 hng3 hc_bds.1 hc_bds.2.2.1 hc_bds.2.2.2.1 hval3 hlvl3
      hbd_c ⟨hkept.1, hkept.2.1, hkept.2.2.1, hkept.2.2.2.1, hkept.2.2.2.2.1⟩ hkept.2.2.2.2.2
      (by rw [hcl3]; exact htm0) hcl3_ge3 hcl3_le hm_ar3

private theorem inst_post_assign_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
      {F_cur : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
      (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec) (hUnw : Γ.Has
      "kissat_unwatch_large" unwatchLargeSpec) (hBin : Γ.Has "kissat_new_binary_clause_impl"
      Spec.Clause.addBinSpec) (hMarkAdded : Γ.Has "kissat_mark_added_literal"
      Limits.markAddedLiteralSpec) (hUnreason : Γ.Has "kissat_vivify_unreason"
      vivUnreasonSpec) (hBestWatchSlice : Γ.Has "kissat_vivify_best_watch_slice"
      vivBestWatchSliceSpec) (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) {hp : BitVec
      64} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {e0 e2 : List (BitVec 64)} {cref sz lit :
      BitVec 32} {R : Mem 64 → Prop} {m2 : Mem 64} (hQ' : InstPostQ F0 F_cur hp h0 vs0 e0 R Q)
      (r2 : VivRel F0 F_cur hp h0 vs0 e0 h2 vs2 e2) (hdw : DenseWatchLargeOk h0 vs0) (hoom2 :
      h2.oom = 0#64) (href : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) (hng2
      : arenaClauseGarb vs2.arena cref.toNat = false) (hval_ptr : h0.values = h2.cfg.values)
      (hlvl_ptr : h0.level = h2.cfg.level) (hcl2 : h2.cur_level.toNat = sz.toNat) (hsz_ge : 3
      ≤ sz.toNat) (hcl2_le : sz.toNat ≤ h0.cur_level.toNat) (htm0 : sz.toNat ≤
      vs0.tmp_lits.length) (hfdec_top2 : vs2.frame_dec[sz.toNat]?.getD 0#32 = lit) (hlit_mem2
      : lit.toNat ∈ arenaClauseLits vs2.arena cref.toNat) (har_sub_2 : ∀ l ∈ arenaClauseLits
      vs2.arena cref.toNat, l ∈ (vs0.tmp_lits.take sz.toNat).map BitVec.toNat ∨
      vs2.values[l]?.getD 0#8 = 255#8 ∧ (vs2.level[l / 2]?.getD 0#32).toNat = 0) (htmp_top :
      vs0.tmp_lits[sz.toNat - 1]? = some lit) (hfdec_mem2 : ∀ L, 1 ≤ L → L < sz.toNat →
      (vs2.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈ arenaClauseLits vs2.arena cref.toNat) (hm2 :
      (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) e2 ⋆ ArrSet h2 vivFullArrs vs2 ⋆ R) m2) : wp Γ Q
      X (instPostAssignSub hp cref h0.values h0.level lit) m2 := by
  dsimp only [instPostAssignSub]
  c0_hfast_nogrp_nobound
  refine wp_st_hdr64 (off := 528) (by decide) (FullHdr.set_confl_type_toBytes h2 _) (by fperm hm2)
    fun m2a hm2a => ?_; c0_hfast_nogrp_nobound
  refine wp_st_hdr64 (off := 176) (by decide) (FullHdr.set_confl_ref_toBytes _ _) hm2a
    fun m2' hm2' => ?_; c0_hfast_nogrp_nobound
  have r2' := viv_rel_confl_hdr (a := 0#64) (b := 4294967295#64) r2
  exact inst_prop_tail_wp hBt hProp hUnw hBin hMarkAdded hUnreason
    hBestWatchSlice hPush hQ' (tmp0 := vs0.tmp_lits) (m2 := m2') r2' hdw
    hoom2 (Eq.mpr (congrArg (cref.toNat ∈ ·) r2'.refs) href)
    hng2 hval_ptr hlvl_ptr hcl2 hsz_ge hcl2_le htm0 hfdec_top2 hlit_mem2 har_sub_2 htmp_top
    hfdec_mem2 (by
      rw [← ArrSet.congr_hdr
        (show h2.CfgEq ((h2.set_confl_type 0#64).set_confl_ref 4294967295#64) from rfl)]
      dsimp only [Arg.val] at hm2'; fperm hm2')

private theorem inst_assign_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
      {F_cur : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
      (hAssign : Γ.Has "kissat_assign" Backtrack.assignSpec) (hProp : Γ.Has
      "kissat_propagate_ignore" vivPropIgnoreSpec) (hUnw : Γ.Has "kissat_unwatch_large"
      unwatchLargeSpec) (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
      (hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec) (hUnreason
      : Γ.Has "kissat_vivify_unreason" vivUnreasonSpec) (hBestWatchSlice : Γ.Has
      "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec) (hPush : Γ.Has
      "kissat_push_watch" pushWatchSpec) {hp : BitVec 64} {h0 h1 : FullHdr} {vs0 vs1 :
      ArrVals} {ext : List (BitVec 64)} {cref sz lit : BitVec 32} {R : Mem 64 → Prop} {m1 :
      Mem 64} (hQ' : InstPostQ F0 F_cur hp h0 vs0 ext R Q) (r1 : VivRel F0 F_cur hp h0 vs0 ext
      h1 vs1 ext) (hdw : DenseWatchLargeOk h0 vs0) (hw : CoreWitnessInv F0 F_cur h0 vs0)
      (hsz_ge : 3 ≤ sz.toNat) (hcl1' : h1.cur_level.toNat = sz.toNat - 1) (hnl1 :
      h1.cur_level.toNat + 1 ≤ h1.max_vars.toNat) (hft1 : vs1.frame_trail.length =
      h1.max_vars.toNat + 1) (hfd1_len : vs1.frame_dec.length = h1.max_vars.toNat + 1)
      (hidx : (h1.cur_level + 1#64).toNat = h1.cur_level.toNat + 1) (hoom1' : h1.oom = 0#64)
      (hcv1 : h1.cur_vars = h0.cur_vars) (href : cref.toNat ∈ arenaClauseRefs vs0.arena
      h0.arena_len.toNat) (hng : arenaClauseGarb vs0.arena cref.toNat = false) (har1 :
      vs1.arena = vs0.arena) (hfd1 : vs1.frame_dec = vs0.frame_dec)
      (hlit1 : lit.toNat < 2 * h1.cur_vars.toNat) (hlit_mem : lit.toNat ∈
      arenaClauseLits vs0.arena cref.toNat) (hval0 : vs1.values[lit.toNat]?.getD 0#8 = 0#8)
      (hlvl0_1 : ∀ l, l < 2 * h0.cur_vars.toNat → vs0.values[l]?.getD 0#8 = 255#8 →
      (vs0.level[l / 2]?.getD 0#32).toNat = 0 → vs1.values[l]?.getD 0#8 = 255#8 ∧ (vs1.level[l
      / 2]?.getD 0#32).toNat = 0) (har_sub : ∀ l ∈ arenaClauseLits vs0.arena cref.toNat, l ∈
      (vs0.tmp_lits.take sz.toNat).map BitVec.toNat ∨ vs0.values[l]?.getD 0#8 = 255#8 ∧
      (vs0.level[l / 2]?.getD 0#32).toNat = 0) (hfdec_mem0 : ∀ L, 1 ≤ L → L <
      h0.cur_level.toNat → (vs0.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈ arenaClauseLits
      vs0.arena cref.toNat) (htmp_top : vs0.tmp_lits[sz.toNat - 1]? = some lit) (hsz_le_cl :
      sz.toNat ≤ h0.cur_level.toNat) (htmp_len : sz.toNat ≤ vs0.tmp_lits.length) (hm2 : (Eq
      (h1.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h1 vivFullArrs vs1 ⋆ R) m1) : wp Γ Q X
      (Expr.store (Arg.var (t := i32) (BitVec.setWidth 32 h1.trail_end)) (Arg.var
      (h1.frame_trail + (h1.cur_level + 1#64) * 4#64)) (dfv (OpCode.mul i64) (Arg.var
      (h1.cur_level + 1#64), Arg.imm 4, ()) fun p => dfv (OpCode.add i64) (Arg.var
      h1.frame_dec, Arg.var p.fst, ()) fun p => Expr.store (Arg.var (t := i32) lit) (Arg.var
      p.fst) (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p => Expr.store (Arg.var
      (t := i64) (h1.cur_level + 1#64)) (Arg.var p.fst) (Expr.call "kissat_assign"
      (as := [i64, i32, i32]) (bs := []) (Arg.var hp, Arg.var lit, Arg.imm 4294967295, ()) fun
      _ => instPostAssignSub hp cref h0.values h0.level lit)))) m1 := by
  have hm3 := viv_frame_carve hm2
  have hcl_lt_m1 : (h1.cur_level + 1#64).toNat < h1.max_vars.toNat + 1 :=
    hidx.symm ▸ Nat.lt_succ_of_le hnl1
  have hcl1_add1 : h1.cur_level.toNat + 1 = sz.toNat :=
    hcl1' ▸ Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 3) hsz_ge)
  refine wp_st32 (by fperm hm3) rfl (hft1.symm ▸ hcl_lt_m1) fun ma hma => ?_
  dsimp only [dfv]; c0_hfast_nogrp_nobound
  refine wp_st32 (by fperm hma) rfl (hfd1_len.symm ▸ hcl_lt_m1) fun mb hmb => ?_
  c0_hfast_nogrp_nobound
  refine wp_st_hdr64 (off := 160) (by decide) (FullHdr.set_cur_level_toBytes h1 _) (by fperm hmb)
    fun mc hmc => ?_
  have har_sub_1 : ∀ l ∈ arenaClauseLits vs1.arena cref.toNat,
      l ∈ (vs0.tmp_lits.take sz.toNat).map BitVec.toNat ∨
      vs1.values[l]?.getD 0#8 = 255#8 ∧ (vs1.level[l / 2]?.getD 0#32).toNat = 0 := by
    intro l hl; rw [har1] at hl; rcases har_sub l hl with hmem | ⟨hv0, hl0⟩
    · exact Or.inl hmem
    · exact Or.inr (hlvl0_1 l (hw.arena.lits_lt cref.toNat href hng l hl) hv0 hl0)
  let vs1a : ArrVals :=
    { vs1 with
      frame_trail :=
        vs1.frame_trail.set (h1.cur_level + 1#64).toNat (BitVec.setWidth 32 h1.trail_end),
      frame_dec := vs1.frame_dec.set (h1.cur_level + 1#64).toNat lit }
  let av := assignVals (h1.set_cur_level (h1.cur_level + 1#64)) vs1a lit 0xFFFFFFFF#32
  have hlvl0_asn : ∀ l ∈ arenaClauseLits vs1.arena cref.toNat,
      l ∈ (vs0.tmp_lits.take sz.toNat).map BitVec.toNat ∨
      av.values[l]?.getD 0#8 = 255#8 ∧ (av.level[l / 2]?.getD 0#32).toNat = 0 := by
    intro l hl; rcases har_sub_1 l hl with hmem | ⟨hv0, hl0⟩
    · exact Or.inl hmem
    · right
      have hll : l < 2 * h1.cur_vars.toNat := by
        rw [hcv1]; rw [har1] at hl; exact hw.arena.lits_lt cref.toNat href hng l hl
      exact inst_assign_lvl0_pres r1.core hlit1 hval0 l hll hv0 hl0
  refine viv_rel_assign_call (R := R) hAssign (Arg.var (t := i32) lit) (Arg.imm 4294967295)
    r1 rfl hlit1 hval0 ?_ _ fun m2 r2 hnl2 hm2 => ?_
  · rw [hidx]
    exact viv_frame_merge (h := h1) (vs := vs1) rfl
      (by dsimp only [Arg.val] at hmc; rw [hidx] at hmc; fperm hmc)
  · exact inst_post_assign_wp hBt hProp hUnw hBin hMarkAdded hUnreason
      hBestWatchSlice hPush hQ' r2 hdw hoom1' href
      (by dsimp only [assignVals, vs1a]; rw [har1]; exact hng)
      (congrArg FullHdrCfg.values r2.cfg).symm
      (congrArg FullHdrCfg.level r2.cfg).symm
      (by change (h1.cur_level + 1#64).toNat = sz.toNat; rw [hidx]; exact hcl1_add1)
      hsz_ge hsz_le_cl htmp_len
      (by
        dsimp only [assignVals, vs1a]
        rw [← hcl1_add1, ← hidx, List.getElem?_set_self (hfd1_len.symm ▸ hcl_lt_m1),
          Option.getD_some]; rfl)
      (by dsimp only [assignVals, vs1a]; rw [har1]; exact hlit_mem)
      hlvl0_asn htmp_top
      (fun L h1L hL => by
        dsimp only [assignVals, vs1a]
        rw [List.getElem?_set_ne (Nat.ne_of_gt (by rw [hidx, hcl1_add1]; exact hL)), hfd1, har1]
        exact hfdec_mem0 L h1L (Nat.lt_of_lt_of_le hL hsz_le_cl))
      hm2

private theorem inst_body_decomp (hp : Val i64) (cref sz : Val i32) :
    kissat_vivify_instantiate_body Val Cont (hp, cref, sz, ()) =
    instEntrySlice hp sz (fun vals_ptr lvl_ptr lit =>
      instPostAssignSub hp cref vals_ptr lvl_ptr lit) := rfl

public theorem kissat_vivify_instantiate_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hAssign : Γ.Has "kissat_assign" Backtrack.assignSpec)
    (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
    (hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec)
    (hUnreason : Γ.Has "kissat_vivify_unreason" vivUnreasonSpec)
    (hBestWatchSlice : Γ.Has "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) :
    ∀ a m Q X, vivInstSpec a m Q X → Func.wp Γ kissat_vivify_instantiate_body a m Q X := by
  rintro ⟨hp, cref, sz, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, ext, h, vs, R, hm6, hbd, hcap, hlen, hw, hfd, hnd, hdw, hlm, hmrk, hdm, hoom0,
      href, hng, hsize, hsz, hnd_tmp, htmp_sub, har_sub, hdec, hm, hQ⟩
  have r0 : VivRel F0 F_cur hp h vs ext h vs ext :=
    VivRel.refl hm6 hbd hcap hlen hw hfd hnd hlm hmrk hdm
  have hQ' : InstPostQ F0 F_cur hp h vs ext R Q :=
    fun rr ext' h' vs' m' rel hoom' hcl' hr h20 hm' =>
      hQ rr ext' h' vs' m' rel.cfg rel.m6 rel.m6_rel rel.bounds rel.lens rel.core rel.fdec
        rel.nodup rel.lm rel.mrk rel.dm rel.cv rel.prob rel.fuel hcl' rel.alen rel.fred rel.tl
        rel.mcl rel.extl hoom' rel.dw rel.refs rel.rr rel.unowned rel.gu23 hr h20 hm'
  clear hQ
  have hret0_init : Q (0#64, ()) m :=
    hQ' 0#64 ext h vs m r0 (fun _ => hoom0) (Nat.le_refl _) (Or.inl rfl)
      (fun h => absurd h (by decide)) hm
  refine LeanQbe.T.FC.Ext.func_wp_eq (inst_body_decomp hp cref sz) ?_
  dsimp only [instEntrySlice]
  c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (off := 160) (by decide) (FullHdr.slice_cur_level h) (by fperm hm) ?_
  c0_hfast_nogrp_nobound
  · exact hret0_init
  · refine wp_ld_hdr64 (off := 160) (by decide) (FullHdr.slice_cur_level h) (by fperm hm) ?_
    c0_hfast_nogrp_nobound
    · exact hret0_init
    · exact hret0_init
    · have hcl_gt2 : ¬h.cur_level.toNat ≤ (2#64 : BitVec 64).toNat := by assumption
      have h1 : h.cur_level = BitVec.setWidth 64 sz := by assumption
      have hcur_eq : h.cur_level.toNat = sz.toNat := by
        rw [h1, bv32_setWidth64_toNat]
      have hgt2 : 2 < h.cur_level.toNat := Nat.gt_of_not_le hcl_gt2
      have hsz_ge : 3 ≤ sz.toNat := hcur_eq ▸ hgt2
      have hsz_pos : 0 < sz.toNat := Nat.lt_of_lt_of_le (by decide : 0 < 3) hsz_ge
      have hsz_m1_lt : sz.toNat - 1 < sz.toNat := Nat.sub_lt hsz_pos (by decide)
      have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
      have hsz_mv : sz.toNat ≤ h.max_vars.toNat :=
        hcur_eq ▸ Nat.le_trans hw.cur_level_le (Nat.le_trans hbd.trail_end_le hbd.cur_vars_le)
      have hsz1 : (sz - 1#32).toNat = sz.toNat - 1 := Lib.BvIndex.bv32_sub1_toNat hsz_pos
      have hlast_lt : sz.toNat - 1 < vs.tmp_lits.length :=
        htmp_len.symm ▸ Nat.lt_of_lt_of_le hsz_m1_lt hsz_mv
      let lit : BitVec 32 := vs.tmp_lits[sz.toNat - 1]'hlast_lt
      have hlit_mem : lit.toNat ∈ arenaClauseLits vs.arena cref.toNat := by
        apply htmp_sub; rw [List.mem_map]; refine ⟨lit, ?_, rfl⟩
        have htk : (vs.tmp_lits.take sz.toNat)[sz.toNat - 1]? = some lit := by
          rw [List.getElem?_take_of_lt hsz_m1_lt, List.getElem?_eq_getElem hlast_lt]
        exact List.mem_of_getElem? htk
      have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat :=
        hw.arena.lits_lt cref.toNat href hng _ hlit_mem
      have hlit_b := inst_lit_bounds hlit_lt hbd.cur_vars_le hbd.max_vars_lt
      have hlit_v : lit.toNat < vs.values.length :=
        (hlen .values (by decide)).symm ▸ hlit_b.1
      have hlit_l : (lit >>> 1#32).toNat < vs.level.length :=
        (hlen .level (by decide)).symm ▸ (bv32_lshr1_toNat lit).symm ▸ hlit_b.2.1
      have hlit_r : (lit >>> 1#32).toNat < vs.reason.length :=
        (hlen .reason (by decide)).symm ▸ (bv32_lshr1_toNat lit).symm ▸ hlit_b.2.1
      have hfdec_mem0 := inst_dec_neg_mem_of_hdec hw hfd (hdec hcur_eq)
      have hm1 := inst_view4 hm; clear hm
      refine wp_ld_hdr64 (off := 136) (by decide) (FullHdr.slice_tmp_lits h) (by fperm hm1) ?_
      c0_hfast_nogrp_nobound
      refine wp_ld_hdr64 (off := 64) (by decide) (FullHdr.slice_values h) (by fperm hm1) ?_
      c0_hfast_nogrp_nobound
      refine wp_ld_hdr64 (off := 80) (by decide) (FullHdr.slice_level h) (by fperm hm1) ?_
      c0_hfast_nogrp_nobound
      refine wp_ld_hdr64 (off := 88) (by decide) (FullHdr.slice_reason h) (by fperm hm1) ?_
      c0_hfast_nogrp_nobound
      refine wp_ld32 (by fperm hm1)
        (by rw [bv32_setWidth64_toNat]; exact hsz1) hlast_lt ?_
      c0_hfast_nogrp_nobound
      refine wp_ld8 (by fperm hm1) (bv32_setWidth64_toNat lit) hlit_v ?_
      c0_hfast_nogrp_nobound
      · refine wp_ld32 (by fperm hm1) (bv32_setWidth64_toNat _) hlit_l ?_
        c0_hfast_nogrp_nobound
        refine wp_ld_hdr64 (off := 160) (by decide) (FullHdr.slice_cur_level h) (by fperm hm1) ?_
        c0_hfast_nogrp_nobound
        · refine wp_ld32 (by fperm hm1) (bv32_setWidth64_toNat _) hlit_r ?_
          c0_hfast_nogrp_nobound
          · refine wp_ld_hdr64 (off := 160) (by decide) (FullHdr.slice_cur_level h)
              (by fperm hm1) ?_; c0_hfast_nogrp_nobound
            have hbv_target : (h.cur_level - 1#64).toNat = sz.toNat - 1 := by
              rw [Lib.BvIndex.bv64_sub1_toNat (Nat.lt_trans (by decide : 0 < 2) hgt2), hcur_eq]
            refine inst_bt_rel_call_wp hBt _ r0 (inst_fold4 hm1) _
              fun h1 vs1 m1 r1 hcl1 hoom1 hlvl0_1 hun1 hm1' => ?_
            have hoom1' : h1.oom = 0#64 := hoom1.trans hoom0
            have hcl1' : h1.cur_level.toNat = sz.toNat - 1 := by
              dsimp only [Arg.val] at hcl1
              rw [hcl1, show (h.cur_level - 1 : BitVec 64).toNat =
                (h.cur_level - 1#64).toNat from rfl, hbv_target, hcur_eq,
                Nat.min_eq_right (Nat.sub_le _ _)]
            have hcl1_le : h1.cur_level.toNat ≤ h.cur_level.toNat :=
              hcl1' ▸ hcur_eq.symm ▸ Nat.sub_le _ _
            have har1 : vs1.arena = vs.arena := hun1 .arena (by decide)
            have hfd1 : vs1.frame_dec = vs.frame_dec := hun1 .frame_dec (by decide)
            rw [← ArrSet.congr_hdr r1.cfg] at hm1'; have hm2 := inst_view4 hm1'; clear hm1'
            have hmv1 : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars r1.cfg
            have hcv1 : h1.cur_vars = h.cur_vars := r1.cv
            have hv1 : vs1.values.length = 2 * h.max_vars.toNat := by
              rw [← hmv1]; exact r1.lens .values (by decide)
            have hlit_v1 : lit.toNat < vs1.values.length := hv1.symm ▸ hlit_b.1
            have hret0 : ∀ m', (Eq (h1.At hp) ⋆ array (t := i32) h.tmp_lits vs1.tmp_lits ⋆
                array (t := i8) h.values vs1.values ⋆ array (t := i32) h.level vs1.level ⋆
                array (t := i32) h.reason vs1.reason ⋆
                (array64 (hp - 2304#64) ext ⋆ ArrSet h instRest4 vs1 ⋆ R)) m' →
                Q (0#64, ()) m' := fun m' hm' => by
              have hf := inst_fold4 hm'; rw [ArrSet.congr_hdr r1.cfg] at hf
              exact hQ' 0#64 ext h1 vs1 m' r1 (fun _ => hoom1') hcl1_le (Or.inl rfl)
                (fun h => absurd h (by decide)) hf
            c0_hfast_nogrp_nobound
            refine wp_ld8 (by fperm hm2) (bv32_setWidth64_toNat lit) hlit_v1 ?_
            c0_hfast_nogrp_nobound
            · exact hret0 m1 hm2
            · refine wp_ld_hdr64 (off := 160) (by decide) (FullHdr.slice_cur_level h1)
                (by fperm hm2) ?_; c0_hfast_nogrp_nobound
              refine wp_ld_hdr64 (off := 768) (by decide) (FullHdr.slice_max_vars h1)
                (by fperm hm2) ?_; c0_hfast_nogrp_nobound
              · exact hret0 m1 hm2
              · have hnl1 : h1.cur_level.toNat + 1 ≤ h1.max_vars.toNat := by
                  rw [hcl1', hmv1, Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 3) hsz_ge)]
                  exact hsz_mv
                have hft1 : vs1.frame_trail.length = h1.max_vars.toNat + 1 :=
                  r1.lens .frame_trail (by decide)
                have hfd1_len : vs1.frame_dec.length = h1.max_vars.toNat + 1 :=
                  r1.lens .frame_dec (by decide)
                have hidx : (h1.cur_level + 1#64).toNat = h1.cur_level.toNat + 1 :=
                  Lib.BvIndex.bv64_add1_toNat (Nat.lt_of_le_of_lt hnl1
                    (Nat.lt_trans r1.bounds.max_vars_lt (by unfold dimacsBound; decide)))
                have hlit1 : lit.toNat < 2 * h1.cur_vars.toNat := by rw [hcv1]; exact hlit_lt
                have hval0 : vs1.values[lit.toNat]?.getD 0#8 = 0#8 := by
                  rw [List.getElem?_eq_getElem hlit_v1, Option.getD_some]
                  have hse : BitVec.signExtend 32 (vs1.values[lit.toNat]'hlit_v1) = 0#32 := ‹_›
                  ext i hi
                  have h1 := congrArg (fun x : BitVec 32 => x[i]'(Nat.lt_trans hi (by decide))) hse
                  simpa [BitVec.getElem_signExtend, hi] using h1
                refine wp_ld_hdr64 (off := 832) (by decide) (FullHdr.slice_frame_trail h1)
                  (by fperm hm2) ?_; c0_hfast_nogrp_nobound
                refine wp_ld_hdr64 (off := 840) (by decide) (FullHdr.slice_frame_dec h1)
                  (by fperm hm2) ?_; c0_hfast_nogrp_nobound
                refine wp_ld_hdr64 (off := 144) (by decide) (FullHdr.slice_trail_end h1)
                  (by fperm hm2) ?_; c0_hfast_nogrp_nobound
                have hf := inst_fold4 hm2; rw [ArrSet.congr_hdr r1.cfg] at hf; clear hm2
                exact inst_assign_tail_wp (X := X) hBt hAssign hProp hUnw hBin hMarkAdded hUnreason
                  hBestWatchSlice hPush hQ' r1 hdw hw hsz_ge hcl1' hnl1 hft1 hfd1_len hidx
                  hoom1' hcv1 href hng har1 hfd1 hlit1 hlit_mem hval0 hlvl0_1 har_sub
                  hfdec_mem0 (List.getElem?_eq_getElem hlast_lt) (Nat.le_of_eq hcur_eq.symm)
                  (htmp_len.symm ▸ hsz_mv) hf
          · exact hret0_init
        · exact hret0_init
      · exact hret0_init
