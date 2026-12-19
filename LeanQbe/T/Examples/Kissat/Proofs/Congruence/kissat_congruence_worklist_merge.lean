/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistInit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Logic.TailrecLoopLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

/-! ## 0. Pure Arithmetic, Address, Heap & Head-Step Micro-Kit -/

private theorem wm_d {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem wm_ite_pos {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_of_eq_true _ _ (eq_true h)
private theorem wm_ite_neg {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_of_eq_false _ _ (eq_false h)
private theorem wm_le_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h
private theorem wm_add_lt_le {a b c d : Nat} (h1 : b < c) (h2 : a + c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 a) h2
private theorem wm_add_ne_add {c a b : Nat} (h : a ≠ b) : c + a ≠ c + b :=
  fun he => h (Nat.add_left_cancel he)
private theorem wm_ne_of_out {lo hi k idx : Nat} (h1 : lo ≤ k) (h2 : k < hi)
    (h : idx < lo ∨ hi ≤ idx) : k ≠ idx :=
  h.elim (fun ha => Nat.ne_of_gt (Nat.lt_of_lt_of_le ha h1))
    (fun hb => Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 hb))

private theorem wm_lay_chains {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    (co + 12 ≤ q_off ∧ q_off + occ_bkt ≤ inq_off ∧
     inq_off + congInqWords h.cur_vars.toNat ≤ tail_off ∧
     tail_off + occ_bkt ≤ bkt_off ∧ bkt_off + occ_bkt ≤ ht_off ∧
     ht_off + ht_sz ≤ h.scratch_cap.toNat) ∧
    (0 < occ_bkt ∧ (∃ p, 1 ≤ p ∧ p ≤ 22 ∧ occ_bkt = 2 ^ p) ∧
     (scr[co + 4]?.getD 0#32).toNat < occ_bkt ∧ (scr[co + 5]?.getD 0#32).toNat ≤ occ_bkt) := by
  rcases hlay with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ho_pos, _, hpow, _,
    hcq, hqi, hit, htb, hbh, hhc, hqh, hql, _⟩
  exact ⟨⟨hcq, hqi, hit, htb, hbh, hhc⟩, ho_pos, hpow, hqh, hql⟩

private theorem wm_bv32_setWidth64_eq (x : BitVec 32) :
    BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Common.bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (wm_d rfl))])
private theorem wm_bv32_shl_mask31 (x : BitVec 32) :
    (1#32 : BitVec 32) <<< ((x &&& 31#32).toNat % 32) = 1#32 <<< (x &&& 31#32) := by
  have hlt : (x &&& 31#32).toNat < 32 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (wm_d rfl)
  rw [Nat.mod_eq_of_lt hlt]; rfl

private theorem wm_addr_mul4 (base x : BitVec 64) :
    base + x * 4#64 = base + BitVec.ofNat 64 (i32.bytes * x.toNat) := by
  congr 1; exact (Common.bv64_mul4_eq x).symm
private theorem wm_addr_add64 (base a b : BitVec 64) :
    base + (a + b) * 4#64 = base + BitVec.ofNat 64 (i32.bytes * (a.toNat + b.toNat)) := by
  congr 1; change (a + b) * 4#64 = BitVec.ofNat 64 (4 * (a.toNat + b.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.mul_comm]
  rfl
private theorem wm_addr_off_zext (base : BitVec 64) (off : Nat) (x : BitVec 32) :
    base + (BitVec.ofNat 64 off + x.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (off + x.toNat)) := by
  congr 1
  change (BitVec.ofNat 64 off + x.setWidth 64) * 4#64 = BitVec.ofNat 64 (4 * (off + x.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, wm_bv32_setWidth64_eq, BitVec.mul_comm]
private theorem wm_addr_u8_zext (base : BitVec 64) (x : BitVec 32) :
    base + x.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * x.toNat) := by
  congr 1; change x.setWidth 64 = BitVec.ofNat 64 (1 * x.toNat)
  rw [Nat.one_mul, wm_bv32_setWidth64_eq]

private theorem wm_sep2_in {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by rw [sep_comm A B, sep_assoc] at h; exact h
private theorem wm_sep2_out {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by rw [← sep_assoc, sep_comm B A] at h; exact h
private theorem wm_svt_scr_in {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (B ⋆ (A ⋆ (C ⋆ (D ⋆ E)))) m := by
  rw [sep_assoc (A ⋆ B ⋆ C) D E, sep_assoc (A ⋆ B) C (D ⋆ E)] at h; exact wm_sep2_in h
private theorem wm_svt_scr_out {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ (C ⋆ (D ⋆ E)))) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E) m := by
  rw [sep_assoc (A ⋆ B ⋆ C) D E, sep_assoc (A ⋆ B) C (D ⋆ E)]; exact wm_sep2_out h
private theorem wm_svt_val_in {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ (C ⋆ D))) m) : (C ⋆ (B ⋆ (A ⋆ D))) m := by
  rw [sep_comm A (C ⋆ D), sep_assoc C D A, ← sep_assoc B C, sep_comm B C,
    sep_assoc C B, sep_comm D A] at h; exact h

private theorem wm_pack_scr_in {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.scratch_buf scr' ⋆ (Eq (h.At hp) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R))) m) :
    EvHeap h hp (vs.set .scratch_buf scr') R m := by
  have hself := wl_set_res_sz_self h
  have hp := wl_pack_set_scr (h := h) (rs' := h.res_sz) (hself.symm ▸ wm_sep2_out hm)
  rwa [hself] at hp

/-! ### Shared Computable IR Builders & State Predicates -/

section IrBuilders
variable {V : Ty → Type} {L : List Ty → Type}

private def wmHdr (hp : V i64) (off : BitVec 64) (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.add i64, (.var hp, (.imm off, ()))⟩ fun p => .load i64 (.var p.fst) k
private def wmAdd4 (base a : V i64) (b : BitVec 64) (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.add i64, (.var a, (.imm b, ()))⟩ fun p1 =>
  .let_ ⟨.mul i64, (.var p1.fst, (.imm 4, ()))⟩ fun p2 =>
  .let_ ⟨.add i64, (.var base, (.var p2.fst, ()))⟩ fun p3 => k p3.fst
private def wmOff4 (base off : V i64) (x : V i32) (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.zext 32 64, (.var x, ())⟩ fun p1 =>
  .let_ ⟨.add i64, (.var off, (.var p1.fst, ()))⟩ fun p2 =>
  .let_ ⟨.mul i64, (.var p2.fst, (.imm 4, ()))⟩ fun p3 =>
  .let_ ⟨.add i64, (.var base, (.var p3.fst, ()))⟩ fun p4 => k p4.fst
private def wmLdCtrlZ (scr co : V i64) (k : BitVec 64)
    (cont : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  wmAdd4 scr co k fun a => .load i32 (.var a) fun ld =>
  .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun z => cont z.fst
private def wmGuard2 (hp tk tlim : V i64) (Jexit : L []) (e : Expr V L [i64]) : Expr V L [i64] :=
  wmHdr hp 1024 fun ld => .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld, (.imm 0, ()))⟩ fun c1 =>
  .jnz (.var c1.fst) (.let_ ⟨.cmp .ult i64 .bool rfl, (.var tk, (.var tlim, ()))⟩ fun c2 =>
    .jnz (.var c2.fst) e (.jump Jexit ())) (.jump Jexit ())
private def wmStMode (scr co : V i64) (v10 v11 : Arg V i32) (Js : L []) : Expr V L [i64] :=
  wmAdd4 scr co 10 fun a => .store (t := i32) v10 (.var a)
    (wmAdd4 scr co 11 fun b => .store (t := i32) v11 (.var b) (.jump Js ()))
private def wmFlipPair (flip lit32 rep32 : V i32)
    (k : Tup V [i32] → Tup V [i32] → Expr V L [i64]) : Expr V L [i64] :=
  .group (fun _ => .cons (fun (p11 : Tup V [i32]) =>
    .group (fun _ => .cons (fun (p12 : Tup V [i32]) => k p11 p12) .nil) fun Js2 =>
    .let_ ⟨.cmp .eq i32 .bool rfl, (.var flip, (.imm 0, ()))⟩ fun p =>
    .jnz (.var p.fst) (.jump Js2.fst (.var rep32, ()))
      (.let_ ⟨.xor i32, (.var rep32, (.imm 1, ()))⟩ fun q => .jump Js2.fst (.var q.fst, ())))
    .nil) fun Js1 =>
  .let_ ⟨.cmp .eq i32 .bool rfl, (.var flip, (.imm 0, ()))⟩ fun p =>
  .jnz (.var p.fst) (.jump Js1.fst (.var lit32, ()))
    (.let_ ⟨.xor i32, (.var lit32, (.imm 1, ()))⟩ fun q => .jump Js1.fst (.var q.fst, ()))
private def wmBktPop (scr bktOff tailOff : V i64) (occBkt litP : V i32)
    (k : Tup V [i32] → V i32 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.sub i32, (.var occBkt, (.imm 1, ()))⟩ fun p14 =>
  .let_ ⟨.and i32, (.var litP, (.var p14.fst, ()))⟩ fun p15 =>
  wmOff4 scr bktOff p15.fst fun a1 => .load i32 (.var a1) fun ld =>
  wmOff4 scr bktOff p15.fst fun a2 => .store (t := i32) (.imm 4294967295) (.var a2)
    (wmOff4 scr tailOff p15.fst fun a3 => .store (t := i32) (.imm 4294967295) (.var a3) (k p15 ld))
private def wmHoist (hp ctrlOff : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V i32 → V i64 → V i64 → V i64 → V i64 → V i64 → V i64 →
      V i64 → Expr V L [i64]) : Expr V L [i64] :=
  wmHdr hp 920 fun scr => wmHdr hp 816 fun repr => wmHdr hp 96 fun trl => wmHdr hp 64 fun vals =>
  .let_ ⟨.mul i64, (.var ctrlOff, (.imm 4, ()))⟩ fun p1 =>
  .let_ ⟨.add i64, (.var scr, (.var p1.fst, ()))⟩ fun p2 => .load i32 (.var p2.fst) fun occ =>
  wmLdCtrlZ scr ctrlOff 1 fun bkt => wmLdCtrlZ scr ctrlOff 9 fun tail =>
  wmLdCtrlZ scr ctrlOff 2 fun inq => wmLdCtrlZ scr ctrlOff 3 fun q =>
  wmLdCtrlZ scr ctrlOff 6 fun htO => wmLdCtrlZ scr ctrlOff 7 fun htS =>
  wmLdCtrlZ scr ctrlOff 8 fun uC => k scr repr trl vals occ bkt tail inq q htO htS uC

end IrBuilders

private def WmInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat)
    (h0 h : FullHdr) (vs0 vs : ArrVals) : Prop :=
  CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 vs ∧
  CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
  CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf g_len 0 ∧
  CongCtrlLayout h vs.scratch_buf g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
  CongHtInv congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf vs.scratch_buf g_len ht_off ht_sz

private def WmMode (F_cur : List (List Nat)) (cv co : Nat) (scr : List (BitVec 32)) : Prop :=
  let mode := scr[co + 10]?.getD 0#32; let dst := scr[co + 11]?.getD 0#32
  mode ≠ 4294967295#32 ∧ mode ≠ 4294967294#32 ∧ mode ≠ 4294967293#32 →
    dst.toNat < 2 * cv ∧ LitEquiv (cnfOfClauses F_cur) mode.toNat dst.toNat

private def WmFlipSt (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len occ_end co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat)
    (h0 ha hb : FullHdr) (vs0 vsa vsb : ArrVals) (hp tlim tk_in tk : BitVec 64)
    (R : Mem 64 → Prop) (mb : Mem 64) : Prop :=
  tk_in.toNat ≤ tk.toNat ∧ tk.toNat ≤ tlim.toNat + 1 ∧
  (tk = tk_in → hb.trail_end = ha.trail_end ∧ vsb.scratch_buf[co + 5]? = vsa.scratch_buf[co + 5]?) ∧
  vsb.scratch_buf[co + 4]? = vsa.scratch_buf[co + 4]? ∧
  vsb.scratch_buf[co + 8]? = vsa.scratch_buf[co + 8]? ∧
  WmInv F0 F_cur g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz h0 hb vs0 vsb ∧
  (hb.inconsistent = 0#64 ∧ tk.toNat < tlim.toNat →
    CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off vsb.scratch_buf) ∧
  EvHeap hb hp vsb R mb

private def WmModePost (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len occ_end co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat)
    (h0 hb : FullHdr) (vs0 vsa vsb : ArrVals) (hp : BitVec 64) (R : Mem 64 → Prop)
    (mc : Mem 64) : Prop :=
  ∃ vsc, vsc.scratch_buf.length = hb.scratch_cap.toNat ∧
    vsc.scratch_buf[co + 4]? = vsa.scratch_buf[co + 4]? ∧
    vsc.scratch_buf[co + 5]? = vsb.scratch_buf[co + 5]? ∧
    vsc.scratch_buf[co + 8]? = vsa.scratch_buf[co + 8]? ∧
    WmMode F_cur hb.cur_vars.toNat co vsc.scratch_buf ∧
    WmInv F0 F_cur g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz h0 hb vs0 vsc ∧
    CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off vsc.scratch_buf ∧
    EvHeap hb hp vsc R mc

private def WmOuterInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len occ_end co occ_bkt bkt_off tail_off inq_off q_off ht_off : Nat)
    (h0 : FullHdr) (vs0 : ArrVals) (hp tlim : BitVec 64) (R : Mem 64 → Prop)
    (g : FullHdr × ArrVals) (p : Tup Val [i64, i64, i64, i64, i32]) (mb : Mem 64) : Prop :=
  0 < p.fst.toNat ∧ p.fst.toNat < 2 ^ 30 ∧
  ht_off + p.fst.toNat ≤ h0.scratch_cap.toNat ∧ p.snd.snd.fst.toNat ≤ tlim.toNat + 1 ∧
  WmInv F0 F_cur g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off p.fst.toNat h0 g.1 vs0 g.2 ∧
  (g.1.inconsistent = 0#64 ∧ p.snd.snd.fst.toNat < tlim.toNat →
    CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off g.2.scratch_buf) ∧
  EvHeap g.1 hp g.2 R mb

private def WmWorkPost (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len occ_end co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat)
    (h0 hb : FullHdr) (vs0 vsb : ArrVals) (hp u : BitVec 64) (R : Mem 64 → Prop)
    (p5 : Tup Val [i64, i32, .bool, i32]) (mc : Mem 64) : Prop :=
  ∃ vsc,
    (hb.trail_end.toNat - p5.fst.toNat) + (vsc.scratch_buf[co + 5]?.getD 0#32).toNat <
      (hb.trail_end.toNat - u.toNat) + (vsb.scratch_buf[co + 5]?.getD 0#32).toNat ∧
    p5.snd.fst.toNat < 2 * hb.cur_vars.toNat ∧ p5.snd.snd.snd.fst.toNat < 2 * hb.cur_vars.toNat ∧
    (p5.snd.snd.fst = false →
      LitEquiv (cnfOfClauses F_cur) p5.snd.fst.toNat p5.snd.snd.snd.fst.toNat) ∧
    WmInv F0 F_cur g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz h0 hb vs0 vsc ∧
    CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off vsc.scratch_buf ∧
    EvHeap hb hp vsc R mc

private def wmPopBktScr (scr : List (BitVec 32)) (bkt_off tail_off b : Nat) : List (BitVec 32) :=
  (scr.set (bkt_off + b) 4294967295#32).set (tail_off + b) 4294967295#32

private def wmPopQScr (scr : List (BitVec 32)) (co occ_bkt inq_off q_off : Nat) :
    List (BitVec 32) :=
  let qh := scr[co + 4]?.getD 0#32; let ql := scr[co + 5]?.getD 0#32
  let qlit := scr[q_off + qh.toNat]?.getD 0#32; let tv := qlit >>> 1#32
  let widx := inq_off + (tv >>> 5#32).toNat
  ((scr.set (co + 4) ((qh + 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32))).set
    (co + 5) (ql - 1#32)).set
    widx (scr[widx]?.getD 0#32 &&& ~~~(1#32 <<< (tv &&& 31#32)))

private theorem wm_inv_set_scr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    {h0 hb : FullHdr} {vs0 vs : ArrVals} {scr' : List (BitVec 32)}
    (hinv : WmInv F0 F_cur g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
      h0 hb vs0 vs) (hlen : scr'.length = hb.scratch_cap.toNat)
    (hpre : ∀ idx < g_len, scr'[idx]? = vs.scratch_buf[idx]?)
    (hlay' : CongCtrlLayout hb scr' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hht_eq : ∀ k < ht_sz, scr'[ht_off + k]? = vs.scratch_buf[ht_off + k]?) :
    WmInv F0 F_cur g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
      h0 hb vs0 (vs.set .scratch_buf scr') := by
  rcases hinv with ⟨hcb, hclrb, hseqb, _, hhtb⟩
  have hsb : (vs.set .scratch_buf scr').scratch_buf = scr' :=
    ArrVals.get_set_self vs .scratch_buf scr'
  have hcc : CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 (vs.set .scratch_buf scr') := by
    have := wl_mrg_coreState_set_scr_res (rs' := hb.res_sz) hcb hlen
    rwa [wl_set_res_sz_self hb] at this
  refine ⟨hcc, by rw [show (vs.set .scratch_buf scr').lit_mark = vs.lit_mark from
      ArrVals.get_set_ne (a := .scratch_buf) (b := .lit_mark) vs (wm_d rfl) scr']; exact hclrb,
    hsb ▸ congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseqb, hsb ▸ hlay',
    by rw [hsb]; intro k hk; rw [hht_eq k hk]
       rcases hhtb k hk with he | ht | ⟨hg, hin⟩
       · exact Or.inl he
       · exact Or.inr (Or.inl ht)
       · exact Or.inr (Or.inr ⟨congGateAt_frame hpre hg, congGateInSeq_frame hpre hin⟩)⟩

section HeadComb
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem wm_ld_hdr_ev {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : EvHeap h hp vs R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (wmHdr hp (BitVec.ofNat 64 off) k) m := by
  unfold wmHdr; refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ wm_d rfl)
  rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (ArrSet h congEvalGateArrs vs ⋆ R)) m := by
    dsimp only [EvHeap] at hm; rwa [sep_assoc] at hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem wm_ld_mul4 {Qr : Mem 64 → Prop} {base a : BitVec 64} {scr : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : a.toNat < scr.length)
    (hm : (array (t := i32) base scr ⋆ Qr) m) (hk : wp Γ Q X (k (scr[a.toNat]'hlt)) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var a, (.imm 4, ()))⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, (.var p1.fst, ()))⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (wm_d rfl) (wm_addr_mul4 base a) hlt hm hk
private theorem wm_addr_add64_wp {base a b : BitVec 64} {n : Nat}
    {k : Val i64 → Expr Val Cont [i64]} (hn : a.toNat + b.toNat = n)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (i32.bytes * n))) m) :
    wp Γ Q X (wmAdd4 base a b k) m := by
  unfold wmAdd4; exact head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    (hn ▸ wm_addr_add64 base a b).symm ▸ hk
private theorem wm_addr_off4_wp {base : BitVec 64} {off : Nat} {x : BitVec 32}
    {k : Val i64 → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (i32.bytes * (off + x.toNat)))) m) :
    wp Γ Q X (wmOff4 base (BitVec.ofNat 64 off) x k) m := by
  unfold wmOff4; exact head_wp_zext rfl (wm_d rfl) <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| (wm_addr_off_zext base off x).symm ▸ hk
private theorem wm_ld_add64 {Qr : Mem 64 → Prop} {base a b : BitVec 64} {scr : List (BitVec 32)}
    {n : Nat} {k : Val i32 → Expr Val Cont [i64]} (hn : a.toNat + b.toNat = n)
    (hlt : n < scr.length) (hm : (array (t := i32) base scr ⋆ Qr) m)
    (hk : wp Γ Q X (k (scr[n]'hlt)) m) :
    wp Γ Q X (wmAdd4 base a b fun p => .load i32 (.var p) k) m :=
  wm_addr_add64_wp hn <| wp_load_array (t := i32) (wm_d rfl) rfl hlt hm hk
private theorem wm_ld_ctrl_z {Qr : Mem 64 → Prop} {base a b : BitVec 64} {scr : List (BitVec 32)}
    {n : Nat} {w : BitVec 64} {k : Val i64 → Expr Val Cont [i64]} (hn : a.toNat + b.toNat = n)
    (hlt : n < scr.length) (hw : BitVec.setWidth 64 (scr[n]?.getD 0#32) = w)
    (hm : (array (t := i32) base scr ⋆ Qr) m) (hk : wp Γ Q X (k w) m) :
    wp Γ Q X (wmLdCtrlZ base a b k) m := by
  unfold wmLdCtrlZ
  refine wm_ld_add64 hn hlt hm <| head_wp_zext (va := scr[n]'hlt) rfl (wm_d rfl) ?_
  rw [show (scr[n]'hlt).setWidth 64 = w by
    rwa [List.getElem?_eq_getElem hlt, Option.getD_some] at hw]; exact hk
private theorem wm_ld_off4 {Qr : Mem 64 → Prop} {base : BitVec 64} {off : Nat} {x : BitVec 32}
    {scr : List (BitVec 32)} {k : Val i32 → Expr Val Cont [i64]} (hlt : off + x.toNat < scr.length)
    (hm : (array (t := i32) base scr ⋆ Qr) m) (hk : wp Γ Q X (k (scr[off + x.toNat]'hlt)) m) :
    wp Γ Q X (wmOff4 base (BitVec.ofNat 64 off) x fun p => .load i32 (.var p) k) m :=
  wm_addr_off4_wp <| wp_load_array (t := i32) (wm_d rfl) rfl hlt hm hk
private theorem wm_st_mode_wp {Qr : Mem 64 → Prop} {base ctrl_off : BitVec 64}
    {scr : List (BitVec 32)} {v10 v11 : Arg Val i32} {Js : Cont []}
    (h10 : ctrl_off.toNat + 10 < scr.length) (h11 : ctrl_off.toNat + 11 < scr.length)
    (hm : (array (t := i32) base scr ⋆ Qr) m)
    (hk : ∀ m', (array (t := i32) base
      ((scr.set (ctrl_off.toNat + 10) v10.val).set (ctrl_off.toNat + 11) v11.val) ⋆ Qr) m' →
      Js () m') : wp Γ Q X (wmStMode base ctrl_off v10 v11 Js) m := by
  unfold wmStMode
  exact wm_addr_add64_wp rfl <| wp_store_array (t := i32) (wm_d rfl) rfl h10 hm fun _ hm1 =>
    wm_addr_add64_wp rfl <| wp_store_array (t := i32) (wm_d rfl) rfl
      (by rw [List.length_set]; exact h11) hm1 fun m' hm' => head_wp_jump rfl rfl (hk m' hm')
private theorem wm_bkt_pop_wp {Qr : Mem 64 → Prop} {base : BitVec 64}
    {occ_bkt bkt_off tail_off : Nat} {litP : BitVec 32} {scr : List (BitVec 32)}
    {k : Tup Val [i32] → Val i32 → Expr Val Cont [i64]}
    (hbk : bkt_off + (litP &&& (BitVec.ofNat 32 occ_bkt - 1#32)).toNat < scr.length)
    (htl : tail_off + (litP &&& (BitVec.ofNat 32 occ_bkt - 1#32)).toNat < scr.length)
    (hm : (array (t := i32) base scr ⋆ Qr) m)
    (hk : let b32 := litP &&& (BitVec.ofNat 32 occ_bkt - 1#32)
      ∀ m', (array (t := i32) base (wmPopBktScr scr bkt_off tail_off b32.toNat) ⋆ Qr) m' →
      wp Γ Q X (k (b32, ()) (scr[bkt_off + b32.toNat]'hbk)) m') :
    wp Γ Q X (wmBktPop base (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 tail_off)
      (BitVec.ofNat 32 occ_bkt) litP k) m := by
  unfold wmBktPop
  exact head_wp_sub (va := BitVec.ofNat 32 occ_bkt) (vb := 1#32) rfl rfl <|
    head_wp_and (va := litP) (vb := BitVec.ofNat 32 occ_bkt - 1#32) rfl rfl <|
    wm_ld_off4 hbk hm <| wm_addr_off4_wp <|
    wp_store_array (t := i32) (wm_d rfl) rfl hbk hm fun _ hm1 => wm_addr_off4_wp <|
    wp_store_array (t := i32) (wm_d rfl) rfl (by rw [List.length_set]; exact htl) hm1 hk
private theorem wm_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (ht : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hf : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem wm_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (ht : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hf : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem wm_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (ht : a.val = b.val → wp Γ Q X e₁ m) (hf : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => ht (beq_iff_eq.mp h)) (fun h => hf (beq_eq_false_iff_ne.mp h))
private theorem wm_guard2_wp {h : FullHdr} {hp tk tlim : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {Jexit : Cont []} {e : Expr Val Cont [i64]}
    (hm : EvHeap h hp vs R m) (hexit : Jexit () m)
    (hgo : h.inconsistent = 0#64 → tk.toNat < tlim.toNat → wp Γ Q X e m) :
    wp Γ Q X (wmGuard2 hp tk tlim Jexit e) m := by
  unfold wmGuard2
  exact wm_ld_hdr_ev (wm_d rfl) (FullHdr.slice_inconsistent h) hm <|
    wm_jnz_eq (fun hinc => wm_jnz_ult (hgo hinc) (fun _ => head_wp_jump rfl rfl hexit))
      (fun _ => head_wp_jump rfl rfl hexit)

private theorem wm_flip_pair_wp {flip lit32 rep32 : BitVec 32}
    {k : Tup Val [i32] → Tup Val [i32] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (if flip = 0#32 then lit32 else lit32 ^^^ 1#32, ())
      (if flip = 0#32 then rep32 else rep32 ^^^ 1#32, ())) m) :
    wp Γ Q X (wmFlipPair flip lit32 rep32 k) m := by
  unfold wmFlipPair
  let fl : BitVec 32 → BitVec 32 := fun x => if flip = 0#32 then x else x ^^^ 1#32
  have step : ∀ (x : BitVec 32) (Js : Cont [i32]), Js (fl x, ()) m →
      wp Γ Q X (.let_ ⟨.cmp .eq i32 .bool rfl, (.var flip, (.imm 0, ()))⟩ fun p =>
        .jnz (.var p.fst) (.jump Js (.var x, ()))
          (.let_ ⟨.xor i32, (.var x, (.imm 1, ()))⟩ fun q => .jump Js (.var q.fst, ()))) m :=
    fun x Js hJ => wm_jnz_eq
      (fun h => head_wp_jump rfl rfl <| by
        change flip = 0#32 at h; dsimp only [fl] at hJ; rwa [wm_ite_pos h] at hJ)
      (fun h => head_wp_xor rfl rfl <| head_wp_jump rfl rfl <| by
        change flip ≠ 0#32 at h; dsimp only [fl] at hJ; rw [wm_ite_neg h] at hJ; exact hJ)
  refine wp_join_group (fun p11 m' => m = m' ∧ p11 = (fl lit32, ())) ?_
    (fun _ hJ1 => step lit32 _ (hJ1 _ m ⟨rfl, rfl⟩))
  rintro _ _ _ ⟨rfl, rfl⟩
  exact wp_join_group (fun p12 m' => m = m' ∧ p12 = (fl rep32, ()))
    (fun _ _ _ ⟨h1, h2⟩ => h1 ▸ h2 ▸ hk) (fun _ hJ2 => step rep32 _ (hJ2 _ m ⟨rfl, rfl⟩))

private theorem wm_hoist_wp {h0 : FullHdr} {vs0 : ArrVals} {hp ctrl_off : BitVec 64}
    {g_len occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i32 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hsc_lt : h0.scratch_cap.toNat < dimacsBound)
    (hlen : vs0.scratch_buf.length = h0.scratch_cap.toNat)
    (hlay : CongCtrlLayout h0 vs0.scratch_buf g_len ctrl_off.toNat
      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) (hm : EvHeap h0 hp vs0 R m)
    (hk : wp Γ Q X (k h0.scratch_buf h0.repr h0.trail h0.values (BitVec.ofNat 32 occ_bkt)
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 tail_off) (BitVec.ofNat 64 inq_off)
      (BitVec.ofNat 64 q_off) (BitVec.ofNat 64 ht_off) (BitVec.ofNat 64 ht_sz)
      ((vs0.scratch_buf[ctrl_off.toNat + 8]?.getD 0#32).setWidth 64)) m) :
    wp Γ Q X (wmHoist hp ctrl_off k) m := by
  unfold wmHoist
  obtain ⟨_, _, _, _, _, _, _, hs0, hs1, hs2, hs3, hs6, hs7, hs9⟩ := wl_ctrl_eqs hsc_lt hlen hlay
  have h0_lt : ctrl_off.toNat < vs0.scratch_buf.length := hlen.symm ▸ hlay.2.1
  have hkc : ∀ j < 12, ctrl_off.toNat + j < vs0.scratch_buf.length := fun j hj =>
    hlen.symm ▸ wm_add_lt_le hj hlay.2.2.1
  have hm_c := wm_sep2_in (wl_carve_scr hm)
  refine wm_ld_hdr_ev (wm_d rfl) (FullHdr.slice_scratch_buf h0) hm <|
    wm_ld_hdr_ev (wm_d rfl) (FullHdr.slice_repr h0) hm <|
    wm_ld_hdr_ev (wm_d rfl) (FullHdr.slice_trail h0) hm <|
    wm_ld_hdr_ev (wm_d rfl) (FullHdr.slice_values h0) hm ?_
  generalize (Eq (h0.At hp) ⋆ (ArrSet h0 (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs0 ⋆ R)) =
    Qr at hm_c
  refine wm_ld_mul4 h0_lt hm_c <|
    wm_ld_ctrl_z rfl (hkc 1 (wm_d rfl)) hs1 hm_c <| wm_ld_ctrl_z rfl (hkc 9 (wm_d rfl)) hs9 hm_c <|
    wm_ld_ctrl_z rfl (hkc 2 (wm_d rfl)) hs2 hm_c <| wm_ld_ctrl_z rfl (hkc 3 (wm_d rfl)) hs3 hm_c <|
    wm_ld_ctrl_z rfl (hkc 6 (wm_d rfl)) hs6 hm_c <| wm_ld_ctrl_z rfl (hkc 7 (wm_d rfl)) hs7 hm_c <|
    wm_ld_ctrl_z rfl (hkc 8 (wm_d rfl)) rfl hm_c ?_
  have h0_eq : vs0.scratch_buf[ctrl_off.toNat]'h0_lt = BitVec.ofNat 32 occ_bkt := by
    rwa [List.getElem?_eq_getElem h0_lt, Option.getD_some] at hs0
  rwa [h0_eq]

end HeadComb

/-! ## 1. Inner Flip Loop (`wl_mrg_flipLoopExpr` / `wl_mrg_flipLoop_wp`) -/

private noncomputable def wl_mrg_flipLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr valPtr gLen ctrlOff tlim htOffBv htSzIn rcntIn tkIn bktOff64 tailOff64 : V i64)
    (occBkt32 lit32 rep32 ep : V i32) (isUnit : V .bool)
    (kDone : Tup V [i64, i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (fun Js4 => .cons (fun (p6 : Tup V [i64, i32]) =>
    .group (fun _ => .cons (fun (_ : Tup V []) =>
      wl_mrg_postFlipRehashExpr hp scrPtr gLen ctrlOff tlim htOffBv htSzIn p6.fst rcntIn ep kDone)
      .nil) fun Js5 =>
    .let_ ⟨.cmp .ult i32 .bool rfl, (.var p6.snd.fst, (.imm 2, ()))⟩ fun p7 =>
    .jnz (.var p7.fst)
      (wmGuard2 hp p6.fst tlim Js5.fst
        (wmFlipPair p6.snd.fst lit32 rep32 fun p11 p12 =>
          .group (fun _ => .cons (fun (_ : Tup V []) =>
            wmBktPop scrPtr bktOff64 tailOff64 occBkt32 p11.fst fun p15 ld =>
              wl_mrg_bktLoopExpr hp scrPtr valPtr ctrlOff tlim htOffBv htSzIn p6.fst
                bktOff64 tailOff64 occBkt32 p15.fst p11.fst p12.fst ep ld isUnit
                fun p28 => .let_ ⟨.add i32, (.var p6.snd.fst, (.imm 1, ()))⟩ fun p =>
                  .jump Js4.fst (.var p28.fst, (.var p.fst, ()))) .nil) fun Js =>
          .jnz (.var isUnit)
            (wmStMode scrPtr ctrlOff (.imm 4294967293) (.imm 0) Js.fst)
            (wmStMode scrPtr ctrlOff (.var p11.fst) (.var p12.fst) Js.fst)))
      (.jump Js5.fst ())) .nil) fun Js => .jump Js.fst (.var tkIn, (.imm 0, ()))

section WlMrgHelpers
variable {F0 : CNF Nat} {F_cur : List (List Nat)}
  {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end g_len : Nat}
  {h0 ha hb : FullHdr} {vs0 vsa vsb vsc : ArrVals} {hp ctrl_off : BitVec 64} {R : Mem 64 → Prop}

private theorem wl_mrg_set_mode_state {v10 v11 : BitVec 32} {m_s : Mem 64}
    (hc4 : vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]?)
    (hc8 : vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]?)
    (hinv : WmInv F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
      h0 hb vs0 vsb)
    (hocc_ok : CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsb.scratch_buf)
    (hmode_v : v10 ≠ 4294967295#32 ∧ v10 ≠ 4294967294#32 ∧ v10 ≠ 4294967293#32 →
      v11.toNat < 2 * hb.cur_vars.toNat ∧ LitEquiv (cnfOfClauses F_cur) v10.toNat v11.toNat)
    (hm_s : (array (t := i32) hb.scratch_buf
      ((vsb.scratch_buf.set (ctrl_off.toNat + 10) v10).set (ctrl_off.toNat + 11) v11) ⋆
      (Eq (hb.At hp) ⋆ (ArrSet hb (congEvalGateArrs.filter (· ≠ .scratch_buf)) vsb ⋆ R))) m_s) :
    WmModePost F0 F_cur g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz h0 hb vs0 vsa vsb hp R m_s := by
  rcases hinv with ⟨hcb, hclrb, hseqb, hlayb, hhtb⟩
  have hlen : vsb.scratch_buf.length = hb.scratch_cap.toNat := hcb.arr_lens .scratch_buf (wm_d rfl)
  let scr_m := (vsb.scratch_buf.set (ctrl_off.toNat + 10) v10).set (ctrl_off.toNat + 11) v11
  have hm10 := wl_mrg_set_mode_pres 10 (Or.inl rfl) hlayb hlen hseqb hhtb
    (fun (_ : True) => hocc_ok) (mval := v10)
  have hm11 := wl_mrg_set_mode_pres 11 (Or.inr rfl) hm10.2.1 hm10.1 hm10.2.2.1
    hm10.2.2.2.1 hm10.2.2.2.2 (mval := v11)
  have hsb_m : (vsb.set .scratch_buf scr_m).scratch_buf = scr_m :=
    ArrVals.get_set_self vsb .scratch_buf scr_m
  have hctrl_m : ∀ j, j < 10 →
      scr_m[ctrl_off.toNat + j]? = vsb.scratch_buf[ctrl_off.toNat + j]? := fun j hj => by
    dsimp only [scr_m]
    rw [List.getElem?_set_ne (wm_add_ne_add (Nat.ne_of_gt (Nat.lt_trans hj (wm_d rfl)))),
      List.getElem?_set_ne (wm_add_ne_add (Nat.ne_of_gt hj))]
  have h10_lt : ctrl_off.toNat + 10 < vsb.scratch_buf.length :=
    hlen.symm ▸ wm_add_lt_le (wm_d rfl) hlayb.2.2.1
  have h11_lt : ctrl_off.toNat + 11 < (vsb.scratch_buf.set (ctrl_off.toNat + 10) v10).length := by
    rw [List.length_set, hlen]; exact wm_add_lt_le (wm_d rfl) hlayb.2.2.1
  have hc_m : CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 (vsb.set .scratch_buf scr_m) := by
    have := wl_mrg_coreState_set_scr_res (rs' := hb.res_sz) hcb hm11.1
    rwa [wl_set_res_sz_self hb] at this
  exact ⟨vsb.set .scratch_buf scr_m, hsb_m ▸ hm11.1,
    by rw [hsb_m, hctrl_m 4 (wm_d rfl)]; exact hc4, by rw [hsb_m, hctrl_m 5 (wm_d rfl)],
    by rw [hsb_m, hctrl_m 8 (wm_d rfl)]; exact hc8,
    by unfold WmMode; rw [hsb_m]; dsimp only [scr_m]
       rw [List.getElem?_set_ne (wm_add_ne_add (wm_d rfl)), List.getElem?_set_self h10_lt,
         List.getElem?_set_self h11_lt, Option.getD_some, Option.getD_some]; exact hmode_v,
    ⟨hc_m, by rw [show (vsb.set .scratch_buf scr_m).lit_mark = vsb.lit_mark from
        ArrVals.get_set_ne (a := .scratch_buf) (b := .lit_mark) vsb (wm_d rfl) scr_m]; exact hclrb,
      hsb_m ▸ hm11.2.2.1, hsb_m ▸ hm11.2.1, hsb_m ▸ hm11.2.2.2.1⟩,
    hsb_m ▸ hm11.2.2.2.2 trivial, wm_pack_scr_in hm_s⟩

private theorem wl_mrg_pop_bkt_state {b32 : BitVec 32} {m_p : Mem 64}
    (hb_lt : b32.toNat < occ_bkt) (hlen_c : vsc.scratch_buf.length = hb.scratch_cap.toNat)
    (hmode_c : WmMode F_cur hb.cur_vars.toNat ctrl_off.toNat vsc.scratch_buf)
    (hinv : WmInv F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
      h0 hb vs0 vsc)
    (hoccc : CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsc.scratch_buf)
    (hm_p : (array (t := i32) hb.scratch_buf
      (wmPopBktScr vsc.scratch_buf bkt_off tail_off b32.toNat) ⋆
      (Eq (hb.At hp) ⋆ (ArrSet hb (congEvalGateArrs.filter (· ≠ .scratch_buf)) vsc ⋆ R))) m_p) :
    let vsp := vsc.set .scratch_buf (wmPopBktScr vsc.scratch_buf bkt_off tail_off b32.toNat)
    (∀ idx, idx < tail_off ∨ ht_off ≤ idx → vsp.scratch_buf[idx]? = vsc.scratch_buf[idx]?) ∧
    WmMode F_cur hb.cur_vars.toNat ctrl_off.toNat vsp.scratch_buf ∧
    WmInv F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
      h0 hb vs0 vsp ∧
    (∃ rem, WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsp.scratch_buf
      (vsc.scratch_buf[bkt_off + b32.toNat]?.getD 0xFFFFFFFF#32) rem) ∧
    EvHeap hb hp vsp R m_p := by
  intro vsp; have hlayc := hinv.2.2.2.1
  obtain ⟨⟨hcq, hqi, hit, htb, hbh, _⟩, _⟩ := wm_lay_chains hlayc
  have hqt : q_off + occ_bkt ≤ tail_off := Nat.le_trans hqi (wm_le_of_add_le hit)
  have hct : ctrl_off.toNat + 12 ≤ tail_off := Nat.le_trans hcq (wm_le_of_add_le hqt)
  have htl_lt_h : tail_off + b32.toNat < ht_off :=
    Nat.lt_of_lt_of_le (wm_add_lt_le hb_lt htb) (wm_le_of_add_le hbh)
  have hbk_ge_t : tail_off ≤ bkt_off + b32.toNat :=
    Nat.le_trans (wm_le_of_add_le htb) (Nat.le_add_right _ _)
  have hsb_p : vsp.scratch_buf = _ := ArrVals.get_set_self vsc .scratch_buf _
  have hne_pop : ∀ idx, idx < tail_off ∨ ht_off ≤ idx →
      (wmPopBktScr vsc.scratch_buf bkt_off tail_off b32.toNat)[idx]? = vsc.scratch_buf[idx]? :=
    fun idx h => by
      dsimp only [wmPopBktScr]
      rw [List.getElem?_set_ne (wm_ne_of_out (Nat.le_add_right _ _) htl_lt_h h),
        List.getElem?_set_ne (wm_ne_of_out hbk_ge_t (wm_add_lt_le hb_lt hbh) h)]
  have hlen_eq : (wmPopBktScr vsc.scratch_buf bkt_off tail_off b32.toNat).length =
      vsc.scratch_buf.length := by unfold wmPopBktScr; rw [List.length_set, List.length_set]
  refine ⟨hsb_p ▸ hne_pop, ?_, wm_inv_set_scr hinv (hlen_eq.trans hlen_c)
    (fun idx hi => hne_pop idx (Or.inl (Nat.lt_of_lt_of_le hi
      (Nat.le_trans hlayc.2.2.2.1 (wm_le_of_add_le hct)))))
    (wl_ctrl_same_of_agree hlayc hlen_eq
      (fun idx hi => hne_pop idx (Or.inl (Nat.lt_of_lt_of_le hi.2 hqt))))
    (fun k _ => hne_pop (ht_off + k) (Or.inr (Nat.le_add_right _ _))),
    hsb_p ▸ wlMergeBktOk_pop_bkt hlayc hlen_c hoccc hb_lt, wm_pack_scr_in hm_p⟩
  unfold WmMode
  rw [hsb_p, hne_pop (ctrl_off.toNat + 10) (Or.inl (wm_add_lt_le (wm_d rfl) hct)),
    hne_pop (ctrl_off.toNat + 11) (Or.inl (wm_add_lt_le (wm_d rfl) hct))]
  exact hmode_c

private theorem wl_mrg_flipLoop_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {g_len tlim ht_sz_in rcnt_in tk_in : BitVec 64} {lit32 rep32 ep : BitVec 32} {is_unit : Bool}
    {ma : Mem 64} {Q : Post [i64]} {X : XPost}
    {kDone : Tup Val [i64, i64, i64] → Expr Val Cont [i64]}
    (hg_pos : 0 < g_len.toNat) (hg_le : g_len.toNat ≤ ctrl_off.toNat)
    (hht_pos : 0 < ht_sz_in.toNat) (hht_ub : ht_sz_in.toNat < 2 ^ 30)
    (hht_ge : g_len.toNat ≤ ht_off) (hht_hi : ht_off + ht_sz_in.toNat ≤ h0.scratch_cap.toNat)
    (hctrl_lt : ctrl_off.toNat < h0.scratch_cap.toNat)
    (htlim_ub : tlim.toNat ≤ 2 ^ 63 - 1) (htk_ub : tk_in.toNat ≤ tlim.toNat)
    (hrep_lt : rep32.toNat < 2 * ha.cur_vars.toNat)
    (hrep_eq : is_unit = false → LitEquiv (cnfOfClauses F_cur) lit32.toNat rep32.toNat)
    (hinva : WmInv F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz_in.toNat h0 ha vs0 vsa)
    (hocca : ha.inconsistent = 0#64 ∧ tk_in.toNat < tlim.toNat →
      CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsa.scratch_buf)
    (hma : EvHeap ha hp vsa R ma)
    (hUnsatRet : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (20#64, ()) m')
    (hkDone : ∀ (p10 : Tup Val [i64, i64, i64]) (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      0 < p10.fst.toNat → p10.fst.toNat < 2 ^ 30 →
      ht_off + p10.fst.toNat ≤ h0.scratch_cap.toNat →
      WmFlipSt F0 F_cur g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
        ht_off p10.fst.toNat h0 ha hb vs0 vsa vsb hp tlim tk_in p10.snd.fst R mb →
      wp Γ Q X (kDone p10) mb) :
    wp Γ Q X (wl_mrg_flipLoopExpr hp h0.scratch_buf h0.values g_len ctrl_off tlim
      (BitVec.ofNat 64 ht_off) ht_sz_in rcnt_in tk_in
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 tail_off)
      (BitVec.ofNat 32 occ_bkt) lit32 rep32 ep is_unit kDone) ma := by
  unfold wl_mrg_flipLoopExpr
  refine wp_loop_inv
    (fun (p6 : Tup Val [i64, i32]) mb => ∃ hb vsb, p6.snd.fst.toNat ≤ 2 ∧
      WmFlipSt F0 F_cur g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
        ht_off ht_sz_in.toNat h0 ha hb vs0 vsa vsb hp tlim tk_in p6.fst R mb)
    (fun p6 _ => 2 - p6.snd.fst.toNat)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ (tk_in, 0#32, ()) ma
      ⟨ha, vsa, wm_d rfl, Nat.le_refl _, Nat.le_trans htk_ub (Nat.le_succ _),
        fun _ => ⟨rfl, rfl⟩, rfl, rfl, hinva, hocca, hma⟩) ?_
  rintro J ⟨tk, flip, ⟨⟩⟩ mb ⟨hb, vsb, _, htk_lo, htk_hi, htk_eq, hc4, hc8,
    hinvb, hoccb, hmb⟩ hstep
  dsimp only [Blocks.get] at htk_lo htk_hi htk_eq hoccb ⊢
  refine wp_join_group (fun (_ : Tup Val []) m => mb = m) ?_ ?_
  · rintro _Js5 ⟨⟩ _ rfl
    refine wl_mrg_postFlipRehash_wp Γ hEval hg_pos hg_le hht_pos hht_ub hht_ge hht_hi hctrl_lt
      htlim_ub htk_hi hinvb.1 hinvb.2.1 hinvb.2.2.1 hinvb.2.2.2.1 hinvb.2.2.2.2 hoccb hmb
      hUnsatRet ?_
    intro p10 hc_h vsc mc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    dsimp only at h4 h6
    refine hkDone p10 hc_h vsc mc h1 h2 h3 ⟨Nat.le_trans htk_lo h4, h5, ?_,
      h7.trans hc4, h8.trans hc8, ⟨h9, h10, h11, h12, h13⟩, h14, h15⟩
    intro h
    have htk_c : p10.snd.fst = tk :=
      BitVec.eq_of_toNat_eq (Nat.le_antisymm (congrArg BitVec.toNat h ▸ htk_lo) h4)
    have htk_a : tk = tk_in := htk_c.symm.trans h
    exact ⟨(h6 htk_c).1.trans (htk_eq htk_a).1, (h6 htk_c).2.trans (htk_eq htk_a).2⟩
  · intro Js5 hJ5
    refine wm_jnz_ult (fun hfl_lt => ?_) (fun _ => head_wp_jump rfl rfl (hJ5 () mb rfl))
    refine wm_guard2_wp hmb (hJ5 () mb rfl) fun hinc0 htk_lt => ?_
    have hocc_ok := hoccb ⟨hinc0, htk_lt⟩
    have hcv_eq : hb.cur_vars = ha.cur_vars := hinvb.1.hdr.cur_vars.trans hinva.1.hdr.cur_vars.symm
    have hscr_ptr : h0.scratch_buf = hb.scratch_buf := (wl_scr_congr hinvb.1.hdr.1).symm
    have hscr_len : vsb.scratch_buf.length = hb.scratch_cap.toNat :=
      hinvb.1.arr_lens .scratch_buf (wm_d rfl)
    obtain ⟨⟨hcq, hqi, hit, htb, hbh, hhc⟩, ho_pos, hpow, _, _⟩ := wm_lay_chains hinvb.2.2.2.1
    have hct : ctrl_off.toNat + 12 ≤ tail_off :=
      Nat.le_trans hcq (wm_le_of_add_le (Nat.le_trans hqi (wm_le_of_add_le hit)))
    refine wm_flip_pair_wp ?_
    let litP := if flip = 0#32 then lit32 else lit32 ^^^ 1#32
    let r32 := if flip = 0#32 then rep32 else rep32 ^^^ 1#32
    have hr_lt : r32.toNat < 2 * hb.cur_vars.toNat := by
      dsimp only [r32]; by_cases hf : flip = 0#32
      · rw [wm_ite_pos hf, hcv_eq]; exact hrep_lt
      · rw [wm_ite_neg hf]; exact wl_mrg_bv32_xor1_lt (hcv_eq ▸ hrep_lt)
    have hr_eq : is_unit = false → LitEquiv (cnfOfClauses F_cur) litP.toNat r32.toNat := by
      intro hf; dsimp only [litP, r32]; by_cases h0 : flip = 0#32
      · rw [wm_ite_pos h0, wm_ite_pos h0]; exact hrep_eq hf
      · rw [wm_ite_neg h0, wm_ite_neg h0]; exact wl_mrg_litEquiv_xor1 (hrep_eq hf)
    refine wp_join_group (fun (_ : Tup Val []) mc => WmModePost F0 F_cur g_len.toNat occ_end
      ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz_in.toNat
      h0 hb vs0 vsa vsb hp R mc) ?_ ?_
    · rintro _Js13 ⟨⟩ mc ⟨vsc, hlen_c, hc4c, hc5c, hc8c, hmode_c, hinvc, hoccc, hmc⟩
      let b32 := litP &&& (BitVec.ofNat 32 occ_bkt - 1#32)
      have hb_lt : b32.toNat < occ_bkt := by
        dsimp only [b32]; rw [cong_and_sub1_u32_eq_mod hpow litP]; exact Nat.mod_lt _ ho_pos
      have hbkt_idx_lt : bkt_off + b32.toNat < vsc.scratch_buf.length :=
        hlen_c.symm ▸ Nat.lt_of_lt_of_le (wm_add_lt_le hb_lt hbh) (wm_le_of_add_le hhc)
      have htl_idx_lt : tail_off + b32.toNat < vsc.scratch_buf.length :=
        hlen_c.symm ▸ Nat.lt_of_lt_of_le (wm_add_lt_le hb_lt htb)
          (Nat.le_trans (wm_le_of_add_le hbh) (wm_le_of_add_le hhc))
      rw [hscr_ptr]
      refine wm_bkt_pop_wp hbkt_idx_lt htl_idx_lt (wm_sep2_in (wl_carve_scr hmc))
        fun m_p hm_p => ?_
      obtain ⟨hne_p, hmode_p, hinvp, ⟨rem, hbkt_p⟩, hm_pack⟩ :=
        wl_mrg_pop_bkt_state hb_lt hlen_c hmode_c hinvc hoccc hm_p
      have hht_sz_of : BitVec.ofNat 64 ht_sz_in.toNat = ht_sz_in :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht_sz_in.isLt])
      rw [← hscr_ptr, ← hht_sz_of]
      rw [List.getElem?_eq_getElem hbkt_idx_lt, Option.getD_some] at hbkt_p
      refine wl_mrg_bktLoop_wp Γ hEval hg_pos hg_le hht_pos hht_ub hht_ge hht_hi hctrl_lt
        htlim_ub (Nat.le_trans (Nat.le_of_lt htk_lt) (Nat.le_succ _)) hb_lt hr_lt hmode_p
        hinvp.1 hinvp.2.1 hinvp.2.2.1 hinvp.2.2.2.1 hinvp.2.2.2.2 hbkt_p hm_pack hUnsatRet ?_
      intro p28 hd vsd md htk_lo_d htk_hi_d htk_eq_d hd4 hd8 _ _ hcd hclrd
        hseqd hlayd hhtd hocc_eq hocc_ne hmd
      have hfl1 : (flip + 1#32).toNat = flip.toNat + 1 :=
        Common.bv32_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ hfl_lt) (wm_d rfl))
      refine head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hstep (p28.fst, flip + 1#32, ()) md
          (by dsimp only; rw [hfl1]; exact Nat.sub_lt_sub_left hfl_lt (Nat.lt_succ_self _)) ?_
      refine ⟨hd, vsd, hfl1 ▸ Nat.succ_le_of_lt hfl_lt, Nat.le_trans htk_lo htk_lo_d, htk_hi_d, ?_,
        hd4.trans ((hne_p (ctrl_off.toNat + 4) (Or.inl (wm_add_lt_le (wm_d rfl) hct))).trans hc4c),
        hd8.trans ((hne_p (ctrl_off.toNat + 8) (Or.inl (wm_add_lt_le (wm_d rfl) hct))).trans hc8c),
        ⟨hcd, hclrd, hseqd, hlayd, hhtd⟩, ?_, hmd⟩
      · intro h_eq_in
        have htk_d : p28.fst = tk := BitVec.eq_of_toNat_eq
          (Nat.le_antisymm (congrArg BitVec.toNat h_eq_in ▸ htk_lo) htk_lo_d)
        have htk_a : tk = tk_in := htk_d.symm.trans h_eq_in
        refine ⟨(htk_eq_d htk_d).1.trans (htk_eq htk_a).1, (htk_eq_d htk_d).2.trans ?_⟩
        rw [hne_p (ctrl_off.toNat + 5) (Or.inl (wm_add_lt_le (wm_d rfl) hct)), hc5c]
        exact (htk_eq htk_a).2
      · rintro ⟨hd_inc, hd_tk⟩
        by_cases hnd_e : p28.snd.fst = 4294967295#32
        · exact hocc_eq hnd_e
        · rcases hocc_ne hnd_e with hinc_n | htk_ge
          · exact absurd hd_inc hinc_n
          · exact absurd hd_tk (Nat.not_lt.mpr htk_ge)
    · intro Js13 hJ13
      have hmb_c := wm_sep2_in (wl_carve_scr hmb); rw [hscr_ptr]
      have hkc : ∀ j < 12, ctrl_off.toNat + j < vsb.scratch_buf.length := fun j hj =>
        hscr_len.symm ▸ wm_add_lt_le hj hinvb.2.2.2.1.2.2.1
      have hst : ∀ (v10 v11 : Arg Val i32),
          (v10.val ≠ 4294967295#32 ∧ v10.val ≠ 4294967294#32 ∧ v10.val ≠ 4294967293#32 →
            v11.val.toNat < 2 * hb.cur_vars.toNat ∧
            LitEquiv (cnfOfClauses F_cur) v10.val.toNat v11.val.toNat) →
          wp Γ Q X (wmStMode hb.scratch_buf ctrl_off v10 v11 Js13) mb := fun v10 v11 hm =>
        wm_st_mode_wp (hkc 10 (wm_d rfl)) (hkc 11 (wm_d rfl)) hmb_c fun m_s hm_s =>
          hJ13 () m_s <| wl_mrg_set_mode_state hc4 hc8 hinvb hocc_ok hm hm_s
      exact head_wp_jnz rfl (fun _ => hst (.imm 4294967293) (.imm 0) (fun h => absurd rfl h.2.2))
        (fun his_f => hst (.var litP) (.var r32) (fun _ => ⟨hr_lt, hr_eq his_f⟩))

/-! ## 2. Queue-Pop Sub-Expression & Outer-Loop Helpers -/

private theorem wl_mrg_meas_dec {W max_vars tlim u_b u_d tk_b tk_d : Nat} {hd : FullHdr}
    {vsd : ArrVals} (hW : W = max_vars + occ_bkt + 1) (htk_lt : tk_b < tlim) (hlo : tk_b ≤ tk_d)
    (hdec : tk_d > tk_b ∨
      (hd.trail_end.toNat - u_d) + (vsd.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat <
      (hb.trail_end.toNat - u_b) + (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat)
    (hte_d : hd.trail_end.toNat ≤ max_vars)
    (hq_d : (vsd.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat ≤ occ_bkt) :
    (tlim - tk_d) * W + (hd.trail_end.toNat - u_d) +
      (vsd.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat <
    (tlim - tk_b) * W + (hb.trail_end.toNat - u_b) +
      (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat := by
  rcases Nat.lt_or_eq_of_le hlo with hlt | heq
  · have h2 : (tlim - tk_d + 1) * W ≤ (tlim - tk_b) * W :=
      Nat.mul_le_mul_right W (Nat.succ_le_of_lt (Nat.sub_lt_sub_left htk_lt hlt))
    have hsum : (hd.trail_end.toNat - u_d) +
        (vsd.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < W := by
      rw [hW]; exact Nat.lt_succ_of_le (Nat.add_le_add (Nat.le_trans (Nat.sub_le _ _) hte_d) hq_d)
    have h3 : (tlim - tk_d) * W + W = (tlim - tk_d + 1) * W := by rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.add_assoc, Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsum ((tlim - tk_d) * W))
      (Nat.le_trans (h3 ▸ h2) (Nat.le_add_right _ _))
  · have hs := hdec.resolve_left (heq ▸ Nat.lt_irrefl _)
    rw [← heq, Nat.add_assoc, Nat.add_assoc]; exact Nat.add_lt_add_left hs _

private theorem wl_mrg_repr_set_state {repr' : List (BitVec 32)}
    (hcq : CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsb)
    (hclr : CongLitMarksClear hb.max_vars.toNat vsb.lit_mark)
    (hrl : repr'.length = vsb.repr.length)
    (hrep : CongReprInv F_cur (2 * hb.cur_vars.toNat) repr') :
    let vsf := vsb.set .repr repr'
    vsf.scratch_buf = vsb.scratch_buf ∧
    CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsf ∧
    CongLitMarksClear hb.max_vars.toNat vsf.lit_mark := by
  intro vsf
  have hun : ∀ a, a ≠ .repr → vsf a = vsb a := fun a ha => ArrVals.get_set_ne vsb ha repr'
  have hlen_f : ArrLensOk hb congEvalGateArrs vsf := fun a ha => by
    by_cases hr : a = .repr
    · subst hr; rw [show vsf.get .repr = repr' from ArrVals.get_set_self vsb .repr repr']
      exact hrl.trans (hcq.arr_lens .repr (wm_d rfl))
    · rw [hun a hr]; exact hcq.arr_lens a ha
  refine ⟨hun .scratch_buf (wm_d rfl),
    ⟨hlen_f, cg_congDenseCore_congr hcq.core rfl rfl rfl rfl rfl rfl hcq.core.cur_level_zero
      rfl rfl hcq.core.witness.inconsistent_sound
      (hun .values (wm_d rfl)) (hun .level (wm_d rfl)) (hun .reason (wm_d rfl))
      (hun .trail (wm_d rfl)) (hun .trail_pos (wm_d rfl)) (hun .frame_trail (wm_d rfl))
      (hun .arena (wm_d rfl)) (hun .watch_vec (wm_d rfl)) (hun .watch_stk (wm_d rfl)), hcq.hdr,
      by rw [show vsf.arena = vsb.arena from hun .arena (wm_d rfl)]; exact hcq.arena_refs,
      by rw [show vsf.repr = repr' from ArrVals.get_set_self vsb .repr repr']; exact hrep,
      by rw [show vsf.glue_used = vsb.glue_used from hun .glue_used (wm_d rfl)]
         exact hcq.glue_used23_eq⟩,
    by rw [show vsf.lit_mark = vsb.lit_mark from hun .lit_mark (wm_d rfl)]; exact hclr⟩

private def wl_mrg_popQExpr {V : Ty → Type} {L : List Ty → Type}
    (scrPtr reprPtr valPtr ctrlOff inqOff qOff : V i64) (occBkt : V i32)
    (kCont : Expr V L [i64]) (kFound : V i32 → V i32 → Expr V L [i64]) : Expr V L [i64] :=
  wmAdd4 scrPtr ctrlOff 4 fun a4 => .load i32 (.var a4) fun qh =>
  wmAdd4 scrPtr ctrlOff 5 fun a5 => .load i32 (.var a5) fun ql =>
  wmOff4 scrPtr qOff qh fun aq => .load i32 (.var aq) fun qlit =>
  wmAdd4 scrPtr ctrlOff 4 fun s4 => .let_ ⟨.add i32, (.var qh, (.imm 1, ()))⟩ fun qh1 =>
    .let_ ⟨.sub i32, (.var occBkt, (.imm 1, ()))⟩ fun om1 =>
    .let_ ⟨.and i32, (.var qh1.fst, (.var om1.fst, ()))⟩ fun nqh =>
    .store (t := i32) (.var nqh.fst) (.var s4) (
  wmAdd4 scrPtr ctrlOff 5 fun s5 => .let_ ⟨.sub i32, (.var ql, (.imm 1, ()))⟩ fun ql1 =>
    .store (t := i32) (.var ql1.fst) (.var s5) (
  .let_ ⟨.lshr i32, (.var qlit, (.imm 1, ()))⟩ fun tv =>
  .let_ ⟨.lshr i32, (.var tv.fst, (.imm 5, ()))⟩ fun w1 => wmOff4 scrPtr inqOff w1.fst fun sw =>
    .let_ ⟨.lshr i32, (.var tv.fst, (.imm 5, ()))⟩ fun w2 =>
    wmOff4 scrPtr inqOff w2.fst fun lw => .load i32 (.var lw) fun oldw =>
    .let_ ⟨.and i32, (.var tv.fst, (.imm 31, ()))⟩ fun sh =>
    .let_ ⟨.shl i32, (.imm 1, (.var sh.fst, ()))⟩ fun bit =>
    .let_ ⟨.not i32, (.var bit.fst, ())⟩ fun msk =>
    .let_ ⟨.and i32, (.var oldw, (.var msk.fst, ()))⟩ fun nw =>
    .store (t := i32) (.var nw.fst) (.var sw) (
  .let_ ⟨.zext 32 64, (.var qlit, ())⟩ fun zl =>
  .let_ ⟨.add i64, (.var valPtr, (.var zl.fst, ()))⟩ fun av => .load i8 (.var av.fst) fun v8 =>
  .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8 => .let_ ⟨.sext 8 32, (.var v8, ())⟩ fun sv =>
  .let_ ⟨.sext 8 32, (.var z8.fst, ())⟩ fun sz =>
  .let_ ⟨.cmp .ne i32 .bool rfl, (.var sv.fst, (.var sz.fst, ()))⟩ fun cne =>
  .jnz (.var cne.fst) kCont (.call (as := [i64, i32]) (bs := [i32]) "kissat_congruence_find"
    (.var reprPtr, (.var qlit, ())) fun r => kFound qlit r.fst))))

private theorem wl_mrg_popQ_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {mb : Mem 64} {Q : Post [i64]} {X : XPost}
    {kCont : Expr Val Cont [i64]} {kFound : Val i32 → Val i32 → Expr Val Cont [i64]}
    (hg_le : g_len ≤ ctrl_off.toNat)
    (hql_pos : 0 < (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat)
    (hinvb : WmInv F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
      h0 hb vs0 vsb)
    (hocc_ok : CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsb.scratch_buf)
    (hmb : EvHeap hb hp vsb R mb)
    (hkCont : ∀ vsq mq,
      (vsq.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat <
        (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat →
      WmInv F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
        h0 hb vs0 vsq →
      CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsq.scratch_buf →
      EvHeap hb hp vsq R mq → wp Γ Q X kCont mq)
    (hkFound : ∀ qlit rep vsf mf,
      (vsf.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat <
        (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat →
      qlit.toNat < 2 * hb.cur_vars.toNat → rep.toNat < 2 * hb.cur_vars.toNat →
      LitEquiv (cnfOfClauses F_cur) qlit.toNat rep.toNat →
      WmInv F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
        h0 hb vs0 vsf →
      CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsf.scratch_buf →
      EvHeap hb hp vsf R mf → wp Γ Q X (kFound qlit rep) mf) :
    wp Γ Q X (wl_mrg_popQExpr h0.scratch_buf h0.repr h0.values ctrl_off
      (BitVec.ofNat 64 inq_off) (BitVec.ofNat 64 q_off) (BitVec.ofNat 32 occ_bkt)
      kCont kFound) mb := by
  unfold wl_mrg_popQExpr
  have hcb := hinvb.1; have hlayb := hinvb.2.2.2.1
  have hscr_len_b : vsb.scratch_buf.length = hb.scratch_cap.toNat :=
    hcb.arr_lens .scratch_buf (wm_d rfl)
  obtain ⟨⟨hcq_b, hqi_b, hit_b, htb_b, hbh_b, hhc_b⟩, _, _, hqh_b, _⟩ := wm_lay_chains hlayb
  have hci : ctrl_off.toNat + 12 ≤ inq_off := Nat.le_trans hcq_b (wm_le_of_add_le hqi_b)
  have hct_b : ctrl_off.toNat + 12 ≤ tail_off := Nat.le_trans hci (wm_le_of_add_le hit_b)
  have htb_le : tail_off ≤ bkt_off := wm_le_of_add_le htb_b
  have hth_le : tail_off ≤ ht_off := Nat.le_trans htb_le (wm_le_of_add_le hbh_b)
  have htc_le : tail_off ≤ hb.scratch_cap.toNat := Nat.le_trans hth_le (wm_le_of_add_le hhc_b)
  have hpop_q := congCtrlLayout_pop_q hlayb hscr_len_b hql_pos
  have hkc : ∀ j < 12, ctrl_off.toNat + j < vsb.scratch_buf.length := fun j hj =>
    hscr_len_b.symm ▸ wm_add_lt_le hj hlayb.2.2.1
  have h4_lt := hkc 4 (wm_d rfl); have h5_lt := hkc 5 (wm_d rfl)
  have hget : ∀ i (hi : i < vsb.scratch_buf.length),
      vsb.scratch_buf[i]'hi = vsb.scratch_buf[i]?.getD 0#32 := fun i hi => by
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
  let qh := vsb.scratch_buf[ctrl_off.toNat + 4]'h4_lt
  let ql := vsb.scratch_buf[ctrl_off.toNat + 5]'h5_lt
  have hqh_eq : qh = vsb.scratch_buf[ctrl_off.toNat + 4]?.getD 0#32 := hget _ h4_lt
  have hql_eq : ql = vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32 := hget _ h5_lt
  have hq_idx_lt : q_off + qh.toNat < vsb.scratch_buf.length := hscr_len_b.symm ▸
    Nat.lt_of_lt_of_le (wm_add_lt_le (hqh_eq.symm ▸ hqh_b) hqi_b)
      (Nat.le_trans (wm_le_of_add_le hit_b) htc_le)
  let qlit := vsb.scratch_buf[q_off + qh.toNat]'hq_idx_lt
  have hqlit_eq : qlit = vsb.scratch_buf[q_off +
      (vsb.scratch_buf[ctrl_off.toNat + 4]?.getD 0#32).toNat]?.getD 0#32 := by
    rw [← hqh_eq]; exact hget _ hq_idx_lt
  have hqlit_lt : qlit.toNat < 2 * hb.cur_vars.toNat := hqlit_eq ▸ hpop_q.1
  let tv := qlit >>> 1#32; let widx := inq_off + (tv >>> 5#32).toNat
  have hwidx_lt : widx < tail_off := Nat.lt_of_lt_of_le
    (by dsimp only [widx, tv]; rw [hqlit_eq]; exact hpop_q.2.2.1) hit_b
  have hw2 : widx < ((vsb.scratch_buf.set (ctrl_off.toNat + 4)
      ((qh + 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32))).set
      (ctrl_off.toNat + 5) (ql - 1#32)).length := by
    rw [List.length_set, List.length_set, hscr_len_b]; exact Nat.lt_of_lt_of_le hwidx_lt htc_le
  have hval_lt : qlit.toNat < vsb.values.length := (hcb.arr_lens .values (wm_d rfl)).symm ▸
    Nat.lt_of_lt_of_le hqlit_lt (Nat.mul_le_mul_left 2 hcb.core.bounds.cur_vars_le)
  have hkne : ∀ j < 12, ctrl_off.toNat + j ≠ widx := fun j hj => Nat.ne_of_lt
    (Nat.lt_of_lt_of_le (wm_add_lt_le hj hci) (Nat.le_add_right _ _))
  let scr_q := wmPopQScr vsb.scratch_buf ctrl_off.toNat occ_bkt inq_off q_off
  have hrep_ptr : h0.repr = hb.repr := (congrArg FullHdrCfg.repr hcb.hdr.cfg).symm
  rw [(wl_scr_congr hcb.hdr.1).symm, (wl_vals_congr hcb.hdr.1).symm, hrep_ptr]
  suffices ∀ (A D : Mem 64 → Prop),
      (array (t := i32) hb.scratch_buf vsb.scratch_buf ⋆
        (A ⋆ (array (t := i8) hb.values vsb.values ⋆ D))) mb →
      (∀ m_q, (array (t := i32) hb.scratch_buf scr_q ⋆
        (A ⋆ (array (t := i8) hb.values vsb.values ⋆ D))) m_q → wp Γ Q X kCont m_q ∧
        wp Γ Q X (.call (as := [i64, i32]) (bs := [i32]) "kissat_congruence_find"
          (.var hb.repr, (.var qlit, ())) fun r => kFound qlit r.fst) m_q) → _ by
    refine this _ _ (wm_svt_scr_in (wl_carve_scr_vals_trl hmb)) fun m_q hm_q => ?_
    let vsq := vsb.set .scratch_buf scr_q
    have hsb_q : vsq.scratch_buf = scr_q := ArrVals.get_set_self vsb .scratch_buf scr_q
    have hne_q : ∀ idx, idx < ctrl_off.toNat ∨ tail_off ≤ idx →
        scr_q[idx]? = vsb.scratch_buf[idx]? := fun idx h => by
      have h45_out : ∀ j < 12, ctrl_off.toNat + j ≠ idx := fun j hj =>
        wm_ne_of_out (Nat.le_add_right _ _) (wm_add_lt_le hj hct_b) h
      dsimp only [scr_q, wmPopQScr]; rw [← hqlit_eq]
      rw [List.getElem?_set_ne (wm_ne_of_out (Nat.le_trans (wm_le_of_add_le hci)
          (Nat.le_add_right _ _)) hwidx_lt h),
        List.getElem?_set_ne (h45_out 5 (wm_d rfl)), List.getElem?_set_ne (h45_out 4 (wm_d rfl))]
    have hq5_d : (vsq.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat <
        (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat := by
      rw [hsb_q]; dsimp only [scr_q, wmPopQScr]; rw [← hqlit_eq]
      rw [List.getElem?_set_ne (hkne 5 (wm_d rfl)).symm,
        List.getElem?_set_self (by rw [List.length_set]; exact h5_lt), Option.getD_some,
        Common.bv32_sub1_toNat hql_pos]
      exact Nat.sub_lt hql_pos Nat.zero_lt_one
    have hinvq : WmInv F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
        ht_off ht_sz h0 hb vs0 vsq :=
      wm_inv_set_scr hinvb
        (by dsimp only [scr_q, wmPopQScr]; rw [List.length_set, List.length_set, List.length_set,
              hscr_len_b])
        (fun idx hi => hne_q idx (Or.inl (Nat.lt_of_lt_of_le hi hg_le))) hpop_q.2.2.2
        (fun k _ => hne_q (ht_off + k) (Or.inr (Nat.le_trans hth_le (Nat.le_add_right _ _))))
    have hocc_q : CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
        vsq.scratch_buf := by
      rw [hsb_q]; exact congOccListsOk_frame hocc_ok
        (fun idx hi => hne_q idx (Or.inl (Nat.lt_of_lt_of_le hi hocc_ok.2.1)))
        (fun b _ => hne_q (bkt_off + b) (Or.inr (Nat.le_trans htb_le (Nat.le_add_right _ _))))
        (fun b _ => hne_q (tail_off + b) (Or.inr (Nat.le_add_right _ _)))
    have hm_qp : EvHeap hb hp vsq R m_q := wl_pack_scr_vals_trl (wm_svt_scr_out hm_q)
    refine ⟨hkCont vsq m_q hq5_d hinvq hocc_q hm_qp, head_wp_call rfl ?_⟩
    apply hFind
    refine ⟨F_cur, 2 * hb.cur_vars.toNat, _,
      (Eq (hb.At hp) ⋆ ArrSet hb (congEvalGateArrs.filter (· ≠ .repr)) _ ⋆ R),
      hinvq.1.repr_inv, hqlit_lt, wl_carve_repr hm_qp, ?_⟩
    intro rep repr' mf hrl' hrep' _ hrep_lt' hrep_eq' hmf_r
    obtain ⟨hsb_r, hcf, hclr_f⟩ := wl_mrg_repr_set_state hinvq.1 hinvq.2.1 hrl' hrep'
    exact hkFound qlit rep _ mf (by rw [hsb_r]; exact hq5_d) hqlit_lt hrep_lt' hrep_eq'
      ⟨hcf, hclr_f, hsb_r ▸ hinvq.2.2.1, hsb_r ▸ hinvq.2.2.2.1, hsb_r ▸ hinvq.2.2.2.2⟩
      (hsb_r ▸ hocc_q) (wl_pack_set_repr hmf_r)
  intro A D hmA hcont
  refine wm_ld_add64 rfl h4_lt hmA <| wm_ld_add64 rfl h5_lt hmA <| wm_ld_off4 hq_idx_lt hmA <|
    wm_addr_add64_wp rfl <| head_wp_add (va := qh) (vb := 1#32) rfl rfl <|
    head_wp_sub (va := BitVec.ofNat 32 occ_bkt) (vb := 1#32) rfl rfl <|
    head_wp_and (va := qh + 1#32) (vb := BitVec.ofNat 32 occ_bkt - 1#32) rfl rfl <|
    wp_store_array (t := i32) (wm_d rfl) rfl h4_lt hmA fun _ hm1 =>
    wm_addr_add64_wp rfl <| head_wp_sub (va := ql) (vb := 1#32) rfl rfl <|
    wp_store_array (t := i32) (wm_d rfl) rfl (by rw [List.length_set]; exact h5_lt)
      hm1 fun _ hm2 =>
    head_wp_lshr_imm (va := qlit) (c := 1) rfl rfl <|
    head_wp_lshr_imm (va := tv) (c := 5) rfl rfl <| wm_addr_off4_wp <|
    head_wp_lshr_imm (va := tv) (c := 5) rfl rfl <| wm_ld_off4 hw2 hm2 <|
    head_wp_and (va := tv) (vb := 31#32) rfl rfl <|
    head_wp_shl (va := 1#32) (vb := tv &&& 31#32) rfl rfl <|
    head_wp_not_bits (va := 1#32 <<< ((tv &&& 31#32).toNat % 32)) rfl <|
    head_wp_and (vb := ~~~(1#32 <<< ((tv &&& 31#32).toNat % 32))) rfl rfl <|
    wp_store_array (t := i32) (wm_d rfl) rfl hw2 hm2 fun m_q hm_q =>
    head_wp_zext rfl (wm_d rfl) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (wm_d rfl) (wm_addr_u8_zext hb.values qlit) hval_lt
      (wm_svt_val_in hm_q) <|
    head_wp_trunc rfl (wm_d rfl) <| head_wp_sext rfl (wm_d rfl) <|
    head_wp_sext rfl (wm_d rfl) <| head_wp_cmp_ne rfl rfl <| ?_
  have hne_w : ((vsb.scratch_buf.set (ctrl_off.toNat + 4)
      ((qh + 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32))).set
      (ctrl_off.toNat + 5) (ql - 1#32))[widx]'hw2 = vsb.scratch_buf[widx]?.getD 0#32 := by
    have h1 : ((vsb.scratch_buf.set (ctrl_off.toNat + 4)
        ((qh + 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32))).set
        (ctrl_off.toNat + 5) (ql - 1#32))[widx]? = vsb.scratch_buf[widx]? := by
      rw [List.getElem?_set_ne (hkne 5 (wm_d rfl)), List.getElem?_set_ne (hkne 4 (wm_d rfl))]
    rw [List.getElem?_eq_getElem hw2] at h1; rw [← h1, Option.getD_some]
  have ⟨hc, hf⟩ := hcont m_q (by
    dsimp only [scr_q, wmPopQScr]; rw [← hqlit_eq, ← hqh_eq, ← hql_eq]
    change (array (t := i32) hb.scratch_buf (((vsb.scratch_buf.set (ctrl_off.toNat + 4)
      ((qh + 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32))).set
      (ctrl_off.toNat + 5) (ql - 1#32)).set widx
      (vsb.scratch_buf[widx]?.getD 0#32 &&& ~~~(1#32 <<< (tv &&& 31#32)))) ⋆ _) m_q
    rw [← hne_w, ← wm_bv32_shl_mask31 tv]; exact hm_q)
  exact head_wp_jnz rfl (fun _ => hc) (fun _ => hf)

end WlMrgHelpers

/-! ## 3. Structured Body & Top-Level WP Theorem (`kissat_congruence_worklist_merge_wp`) -/

private noncomputable def wl_mrg_bodyExpr {V : Ty → Type} {L : List Ty → Type}
    (hp gLen ctrlOff tickLim : V i64) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun _ => .cons (fun pt =>
    wmHoist hp ctrlOff fun scr repr trl vals occ bkt tail inq q htO htS uC =>
    .group (sig := [[i64, i64, i64, i64, i32]]) (fun J => .cons (fun p =>
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
        .group (sig := [[i64]]) (fun _ => .cons (fun r => .ret (.var r.fst, ())) .nil) fun Jr =>
        .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p0 => .load i64 (.var p0.fst) fun inc =>
        .let_ ⟨.cmp .ne i64 .bool rfl, (.var inc, (.imm 0, ()))⟩ fun c =>
        .jnz (.var c.fst) (.jump Jr.fst (.imm 20, ())) (.jump Jr.fst (.imm 1, ()))) .nil) fun Js1 =>
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
        wmGuard2 hp p.snd.snd.fst pt.fst Js1.fst
          (.group (sig := [[i64, i32, .bool, i32]]) (fun _ => .cons (fun p5 =>
              wl_mrg_flipLoopExpr hp scr vals gLen ctrlOff pt.fst htO p.fst
                p.snd.snd.snd.fst p.snd.snd.fst bkt tail occ p5.snd.fst p5.snd.snd.snd.fst
                p.snd.snd.snd.snd.fst p5.snd.snd.fst fun p10 =>
              .let_ ⟨.add i32, (.var p.snd.snd.snd.snd.fst, (.imm 1, ()))⟩ fun ep' =>
              .jump J.fst (.var p10.fst, (.var p5.fst, (.var p10.snd.fst,
                (.var p10.snd.snd.fst, (.var ep'.fst, ())))))) .nil) fun Js3 =>
            wmHdr hp 144 fun te => .let_ ⟨.cmp .ult i64 .bool rfl, (.var p.snd.fst, (.var te, ()))⟩
            fun cu => .jnz (.var cu.fst)
              (.let_ ⟨.mul i64, (.var p.snd.fst, (.imm 4, ()))⟩ fun o =>
               .let_ ⟨.add i64, (.var trl, (.var o.fst, ()))⟩ fun a => .load i32 (.var a.fst)
               fun tl => .let_ ⟨.add i64, (.var p.snd.fst, (.imm 1, ()))⟩ fun u1 =>
               .jump Js3.fst (.var u1.fst, (.var tl, (.imm true, (.imm 0, ())))))
              (wl_mrg_popQExpr scr repr vals ctrlOff inq q occ
                (.jump J.fst (.var p.fst, (.var p.snd.fst, (.var p.snd.snd.fst,
                  (.var p.snd.snd.snd.fst, (.var p.snd.snd.snd.snd.fst, ()))))))
                fun qlit rep => .jump Js3.fst (.var p.snd.fst, (.var qlit,
                  (.imm false, (.var rep, ()))))))) .nil) fun Js2 =>
      wmHdr hp 144 fun te => .let_ ⟨.cmp .ult i64 .bool rfl, (.var p.snd.fst, (.var te, ()))⟩
      fun cu => .jnz (.var cu.fst) (.jump Js2.fst ())
        (wmAdd4 scr ctrlOff 5 fun a5 => .load i32 (.var a5) fun q5 =>
         .let_ ⟨.cmp .ugt i32 .bool rfl, (.var q5, (.imm 0, ()))⟩ fun cq =>
         .jnz (.var cq.fst) (.jump Js2.fst ()) (.jump Js1.fst ()))) .nil) fun J =>
    .jump J.fst (.var htS, (.var uC, (.imm 0, (.imm 0, (.imm 3, ())))))) .nil) fun Jt =>
  .let_ ⟨.cmp .ugt i64 .bool rfl, (.var tickLim, (.imm 9223372036854775807, ()))⟩ fun c =>
  .jnz (.var c.fst) (.jump Jt.fst (.imm 9223372036854775807, ())) (.jump Jt.fst (.var tickLim, ()))

/-- Entry-level WP proof for `kissat_congruence_worklist_merge`. -/
public theorem kissat_congruence_worklist_merge_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec) :
    ∀ args m Q X, congWorklistMergeSpec args m Q X →
      Func.wp Γ kissat_congruence_worklist_merge_body args m Q X := by
  rintro ⟨hp, g_len, ctrl_off, tick_lim, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, vs0, occ_bkt, bkt_off, tail_off, inq_off, q_off, ht_off, ht_sz, R,
      hlen0, hd0, hclr0, hrepr0, hg_pos, hg_le, hseq0, hlay0, hht0, ⟨occ_end, hocc0⟩,
      hm, hQ⟩
  have hscr_len0 : vs0.scratch_buf.length = h0.scratch_cap.toNat := hlen0 .scratch_buf (wm_d rfl)
  have hctrl0 := wl_ctrl_eqs hd0.caps.scratch_cap_lt hscr_len0 hlay0
  obtain ⟨⟨hcq0, hqi0, hit0, htb0, hbh0, hht_hi0⟩, _⟩ := wm_lay_chains hlay0
  have hht_ub0 : ht_sz < 2 ^ 30 := Nat.lt_trans (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_left _ _) hht_hi0) hd0.caps.scratch_cap_lt) (wm_d rfl)
  have hht_ge0 : g_len.toNat ≤ ht_off := Nat.le_trans hg_le (wm_le_of_add_le
    (Nat.le_trans hcq0 (wm_le_of_add_le (Nat.le_trans hqi0 (wm_le_of_add_le
      (Nat.le_trans hit0 (wm_le_of_add_le (Nat.le_trans htb0 (wm_le_of_add_le hbh0)))))))))
  have hUnsatRet : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (20#64, ()) m' :=
    fun h' vs' m' hc' hclr' huns hm' => hQ 20#64 h' vs' m' hc'.hdr.cfg hc'.arr_lens hc'.core hclr'
      hc'.hdr.cur_vars hc'.hdr.fuel hc'.hdr.arena_len hc'.hdr.tmp_len hc'.hdr.min_clr_len
      hc'.hdr.extend_len hc'.hdr.delayed_len hc'.hdr.d_eq hc'.arena_refs hc'.repr_inv
      (Or.inr rfl) (fun _ => huns) hc'.glue_used23_eq hm'
  refine func_wp_eq (e := wl_mrg_bodyExpr hp g_len ctrl_off tick_lim) rfl ?_
  unfold wl_mrg_bodyExpr
  refine wp_join_group
    (fun (pt : Tup Val [i64]) mt => m = mt ∧ pt.fst.toNat ≤ 2 ^ 63 - 1) ?_ fun _ hJt =>
    wm_jnz_ugt
      (fun _ => head_wp_jump rfl rfl <| hJt (9223372036854775807#64, ()) m ⟨rfl, wm_d rfl⟩)
      (fun hle => head_wp_jump rfl rfl <| hJt (tick_lim, ()) m ⟨rfl, hle⟩)
  rintro _Jt ⟨tlim, ⟨⟩⟩ _ ⟨rfl, htlim_ub⟩
  dsimp only [Blocks.get] at htlim_ub ⊢
  refine wm_hoist_wp hd0.caps.scratch_cap_lt hscr_len0 hlay0 hm ?_
  let W := h0.max_vars.toNat + occ_bkt + 1
  refine wp_loop_ghost (Ghost := FullHdr × ArrVals)
    (WmOuterInv F0 F_cur g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
      inq_off q_off ht_off h0 vs0 hp tlim R)
    (fun g p _ => (tlim.toNat - p.snd.snd.fst.toNat) * W +
      (g.1.trail_end.toNat - p.snd.fst.toNat) +
      (g.2.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ _ m
      ⟨(h0, vs0), hctrl0.2.2.1.symm ▸ hlay0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hctrl0.2.2.1.symm ▸ hht_ub0, hctrl0.2.2.1.symm ▸ hht_hi0, Nat.zero_le _,
        ⟨⟨hlen0, hd0, UnitHdrFrame.refl h0, rfl, hrepr0, rfl⟩, hclr0, hseq0,
          hctrl0.2.2.1.symm ▸ hlay0, hctrl0.2.2.1.symm ▸ hht0⟩, fun _ => hocc0, hm⟩) ?_
  rintro J ⟨hb, vsb⟩ ⟨ht_sz_b, u, tk, rcnt, ep, ⟨⟩⟩ mb
    ⟨hht_pos, hht_ub, hht_hi, htk_hi, hinvb, hoccb, hmb⟩ hstep
  dsimp only [Blocks.get] at hht_pos hht_ub hht_hi htk_hi hinvb hoccb hmb ⊢
  have hcb := hinvb.1; have hclrb := hinvb.2.1
  have hscr_ptr : h0.scratch_buf = hb.scratch_buf := (wl_scr_congr hcb.hdr.1).symm
  have htrl_ptr : h0.trail = hb.trail := (congrArg FullHdrCfg.trail hcb.hdr.cfg).symm
  have hscr_len_b : vsb.scratch_buf.length = hb.scratch_cap.toNat :=
    hcb.arr_lens .scratch_buf (wm_d rfl)
  refine wp_join_group
    (fun (_ : Tup Val []) me => ∃ he vse, CongCoreState F0 F_cur congEvalGateArrs h0 he vs0 vse ∧
      CongLitMarksClear he.max_vars.toNat vse.lit_mark ∧ EvHeap he hp vse R me)
    (fun _ _ _ ⟨_, _, hce, hclre, hme⟩ => wl_exit_ret_wp hce hclre hme hQ) fun Js1 hJ1 => ?_
  refine wp_join_group
    (fun (_ : Tup Val []) m_b => mb = m_b ∧ (u.toNat < hb.trail_end.toNat ∨
      0 < (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat)) ?_ fun _ hJ2 =>
    wm_ld_hdr_ev (wm_d rfl) (FullHdr.slice_trail_end hb) hmb <|
      wm_jnz_ult (fun hu_lt => head_wp_jump rfl rfl <| hJ2 () mb ⟨rfl, Or.inl hu_lt⟩) fun _ => by
        have h5_lt : ctrl_off.toNat + 5 < vsb.scratch_buf.length :=
          hscr_len_b.symm ▸ wm_add_lt_le (wm_d rfl) hinvb.2.2.2.1.2.2.1
        rw [hscr_ptr]
        exact wm_ld_add64 rfl h5_lt (wm_sep2_in (wl_carve_scr hmb)) <| wm_jnz_ugt
          (fun hgt => head_wp_jump rfl rfl <| hJ2 () mb ⟨rfl, Or.inr (by
            rw [List.getElem?_eq_getElem h5_lt, Option.getD_some]; exact hgt)⟩)
          (fun _ => head_wp_jump rfl rfl <| hJ1 () mb ⟨hb, vsb, hcb, hclrb, hmb⟩)
  rintro _Js2 ⟨⟩ _ ⟨rfl, hhas_work⟩; dsimp only [Blocks.get]
  refine wm_guard2_wp hmb (hJ1 () mb ⟨hb, vsb, hcb, hclrb, hmb⟩) fun hinc0 htk_lt => ?_
  have hocc_ok := hoccb ⟨hinc0, htk_lt⟩
  have hmv_eq : hb.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcb.hdr.cfg
  refine wp_join_group
    (WmWorkPost F0 F_cur g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
      inq_off q_off ht_off ht_sz_b.toNat h0 hb vs0 vsb hp u R) ?_ ?_
  · rintro _Js3 ⟨u', lit', is_unit', rep', ⟨⟩⟩ mc
      ⟨vsc, hdec_c, _, hrep_lt, hrep_eq, hinvc, hoccc, hmc⟩
    dsimp only [Blocks.get] at hdec_c hrep_lt hrep_eq ⊢
    refine wl_mrg_flipLoop_wp Γ hEval hg_pos hg_le hht_pos hht_ub hht_ge0 hht_hi
      hlay0.2.1 htlim_ub (Nat.le_of_lt htk_lt) hrep_lt hrep_eq hinvc
      (fun _ => hoccc) hmc hUnsatRet ?_
    rintro p10 hd vsd md h1 h2 h3 ⟨h4, h5, h6, _, _, hinvd, h14, h15⟩
    refine head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hstep _ md ?_
    refine ⟨(hd, vsd), ⟨h1, h2, h3, h5, hinvd, h14, h15⟩, ?_⟩
    have hmv_d : hd.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hinvd.1.hdr.cfg
    have hte_d : hd.trail_end.toNat ≤ h0.max_vars.toNat :=
      Nat.le_trans hinvd.1.core.bounds.trail_end_le (hmv_d ▸ hinvd.1.core.bounds.cur_vars_le)
    refine wl_mrg_meas_dec rfl htk_lt h4 ?_ hte_d (wm_lay_chains hinvd.2.2.2.1).2.2.2.2
    rcases Nat.lt_or_eq_of_le h4 with hlt_tk | heq_tk
    · exact Or.inl hlt_tk
    · have htk_e : p10.snd.fst = tk := BitVec.eq_of_toNat_eq heq_tk.symm
      exact Or.inr (by rw [(h6 htk_e).1, (h6 htk_e).2]; exact hdec_c)
  · intro Js3 hJ3
    refine wm_ld_hdr_ev (wm_d rfl) (FullHdr.slice_trail_end hb) hmb <|
      wm_jnz_ult (fun hu_lt => ?_) (fun hu_ge => ?_)
    · have hu_trl_lt : u.toNat < vsb.trail.length := (hcb.arr_lens .trail (wm_d rfl)).symm ▸
        Nat.lt_of_lt_of_le hu_lt
          (Nat.le_trans hcb.core.bounds.trail_end_le hcb.core.bounds.cur_vars_le)
      have hlit_t : (vsb.trail[u.toNat]'hu_trl_lt).toNat < 2 * hb.cur_vars.toNat := by
        have h := hcb.core.witness.trail_lits_lt u.toNat hu_lt
        rwa [List.getElem?_eq_getElem hu_trl_lt, Option.getD_some] at h
      have hmb_t := wm_sep2_in (wl_carve_scr_vals_trl hmb); rw [htrl_ptr]
      refine wm_ld_mul4 hu_trl_lt hmb_t <| head_wp_add rfl rfl <|
        head_wp_jump rfl rfl <| hJ3 (u + 1#64, vsb.trail[u.toNat]'hu_trl_lt, true, 0#32, ())
          mb ⟨vsb, ?_, hlit_t, Nat.lt_of_le_of_lt (Nat.zero_le _) hlit_t,
            fun h => Bool.noConfusion h, hinvb, hocc_ok, hmb⟩
      change u.toNat < hb.trail_end.toNat at hu_lt; dsimp only; rw [Common.bv64_add1_toNat_lt hu_lt]
      exact Nat.add_lt_add_right (Nat.sub_lt_sub_left hu_lt (Nat.lt_succ_self _)) _
    · have hql_pos : 0 < (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat :=
        hhas_work.resolve_left (Nat.not_lt.mpr hu_ge)
      refine wl_mrg_popQ_wp Γ hFind hg_le hql_pos hinvb hocc_ok hmb ?_ ?_
      · intro vsq mq hq5_d hinvq hocc_q hm_qp
        have hte_b : hb.trail_end.toNat ≤ h0.max_vars.toNat :=
          Nat.le_trans hcb.core.bounds.trail_end_le (hmv_eq ▸ hcb.core.bounds.cur_vars_le)
        exact head_wp_jump rfl rfl <| hstep _ mq
          ⟨(hb, vsq), ⟨hht_pos, hht_ub, hht_hi, htk_hi, hinvq, fun _ => hocc_q, hm_qp⟩,
            wl_mrg_meas_dec rfl htk_lt (Nat.le_refl _) (Or.inr (Nat.add_lt_add_left hq5_d _))
              hte_b (wm_lay_chains hinvq.2.2.2.1).2.2.2.2⟩
      · intro qlit rep vsf mf hq5_d hqlit_lt hrep_lt' hrep_eq' hinvf hocc_f hmf_p
        exact head_wp_jump rfl rfl <| hJ3 (u, qlit, false, rep, ()) mf
          ⟨vsf, Nat.add_lt_add_left hq5_d _, hqlit_lt, hrep_lt', fun _ => hrep_eq',
            hinvf, hocc_f, hmf_p⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
