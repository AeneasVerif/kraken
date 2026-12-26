/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarResHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarPureFast
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarTail
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarResC0Sat
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarResLoops
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Soundness Proof for `kissat_eliminate_variable`
(`Proofs.Eliminate.kissat_eliminate_variable`)

Proves `kissat_eliminate_variable_wp_framed` (over any `ElimFrameOk F`) and the canonical
`Spec.Eliminate.eliminateVariableSpec` soundness theorem `kissat_eliminate_variable_wp`
via direct `O(1)` `FC.Head` steps.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Internal LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Eliminate LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Pure Arithmetic, Postcondition Bundle & `FC.Head` Micro-Kit -/

private def EvQPost (F : ElimExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
    CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
    TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    (2048 ≤ h'.scratch_cap.toNat →
      (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
    (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
      cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
    (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
    vs'.glue_used[23]? = vs0.glue_used[23]? →
    (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

private theorem ev_finish_hhi {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q) (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hhi : 2048 ≤ h.scratch_cap.toNat →
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (r : BitVec 64) (hr : r = 1#64 ∨ r = 2#64 ∨ r = 20#64) (huns : r = 20#64 → F0.Unsat) :
    Q (r, ()) m :=
  hQ r h vs m hs.frame hs.bounds hs.lens hs.wit hs.lm hs.tmk hs.nodup hhi hs.refs_mono
    hr huns hs.gu23 hs.mem

private theorem ev_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h
private theorem ev_eq_let {as rs} {o : Op Val as} {k₁ k₂ : Tup Val as → Expr Val Cont rs}
    (h : ∀ x, k₁ x = k₂ x) : Expr.let_ o k₁ = Expr.let_ o k₂ := congrArg (Expr.let_ o) (funext h)
private theorem ev_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem ev_2v_lt {v cv : Nat} (h : v < cv) : 2 * v < 2 * cv :=
  Nat.mul_lt_mul_of_pos_left h (by decide)
private theorem ev_2v1_lt {v cv : Nat} (h : v < cv) : 2 * v + 1 < 2 * cv := by
  have h1 := Nat.mul_le_mul_left 2 h; rw [Nat.mul_succ] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem ev_addr32 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]; rfl)
private theorem ev_addr8 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul, ← hn,
      Nat.mod_eq_of_lt idx.isLt])
private theorem ev_div32_add_le {a n cap b : Nat} (hn : n ≤ cap)
    (hb : a + (cap + 31) / 32 ≤ b) : a + (n + 31) / 32 ≤ b :=
  Nat.le_trans (Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right hn 31)) a) hb
private theorem ev_use_m8_bounds {sc : BitVec 64} {use_m8 : Bool}
    (heq : use_m8 = BitVec.ule 16384#64 sc) :
    if use_m8 then 16384 ≤ sc.toNat else sc.toNat < 16384 := by
  cases use_m8 with
  | true => exact of_decide_eq_true (by rw [BitVec.ule] at heq; exact heq.symm)
  | false => exact Nat.lt_of_not_le (of_decide_eq_false (by rw [BitVec.ule] at heq; exact heq.symm))
private theorem ev_bveHeapIdx_congr {h1 h2 : FullHdr} (h : h1.scratch_cap = h2.scratch_cap) :
    bveHeapIdx h1 = bveHeapIdx h2 := by unfold bveHeapIdx; rw [h]
private theorem ev_bveHeapIdx_m8 {h : FullHdr} {use_m8 : Bool}
    (hu : if use_m8 then 16384 ≤ h.scratch_cap.toNat else h.scratch_cap.toNat < 16384) :
    bveHeapIdx h = if use_m8 then 4133 else 1059 := by
  unfold bveHeapIdx; cases use_m8 with
  | true => exact ite_eq_left hu
  | false => exact ite_eq_right (Nat.not_le.mpr hu)
private theorem ev_m8_cap_le {sc : Nat} {use_m8 : Bool} (hge : 2048 ≤ sc)
    (hu : if use_m8 then 16384 ≤ sc else sc < 16384) {n : Nat}
    (hn : n ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat) : n ≤ sc := by
  cases use_m8 with
  | true => exact Nat.le_trans hn (Nat.le_trans (by decide : 2001 ≤ 16384) hu)
  | false => exact Nat.le_trans hn (Nat.le_trans (by decide : 512 ≤ 2048) hge)
private theorem ev_m8_neg_cap_le {sc : Nat} {use_m8 : Bool} (hge : 2048 ≤ sc)
    (hu : if use_m8 then 16384 ≤ sc else sc < 16384) {n : Nat}
    (hn : n ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat) :
    (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat + n ≤ sc := by
  cases use_m8 with
  | true =>
    exact Nat.le_trans (Nat.add_le_add_left hn 2001) (Nat.le_trans (by decide : 4002 ≤ 16384) hu)
  | false =>
    exact Nat.le_trans (Nat.add_le_add_left hn 512) (Nat.le_trans (by decide : 1024 ≤ 2048) hge)
private theorem ev_m8_hi_le {h : FullHdr} {use_m8 : Bool}
    (hb : bveHeapIdx h = if use_m8 then 4133 else 1059) {n : Nat}
    (hn : n ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat) : n ≤ bveHeapIdx h := by
  rw [hb]; cases use_m8 with
  | true => exact Nat.le_trans hn (by decide : 2001 ≤ 4133)
  | false => exact Nat.le_trans hn (by decide : 512 ≤ 1059)
private theorem ev_m8_neg_hi_le {h : FullHdr} {use_m8 : Bool}
    (hb : bveHeapIdx h = if use_m8 then 4133 else 1059) {n : Nat}
    (hn : n ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat) :
    (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat + n ≤ bveHeapIdx h := by
  rw [hb]; cases use_m8 with
  | true => exact Nat.le_trans (Nat.add_le_add_left hn 2001) (by decide : 4002 ≤ 4133)
  | false => exact Nat.le_trans (Nat.add_le_add_left hn 512) (by decide : 1024 ≤ 1059)
private theorem ev_m8_res_bounds {sc : Nat} {use_m8 : Bool} (hge : 2048 ≤ sc)
    (hu : if use_m8 then 16384 ≤ sc else sc < 16384) {np nn : BitVec 32}
    (hnp : np.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat)
    (hnn : nn.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat) :
    (if use_m8 then (4130#32 : BitVec 32) else 1056#32).toNat < sc ∧
    (if use_m8 then (4131#32 : BitVec 32) else 1057#32).toNat < sc ∧
    (if use_m8 then (4002#32 : BitVec 32) else 1024#32).toNat + (np.toNat + 31) / 32 ≤
      (if use_m8 then 4133 else 1059) ∧
    (if use_m8 then (4066#32 : BitVec 32) else 1040#32).toNat + (nn.toNat + 31) / 32 ≤
      (if use_m8 then 4133 else 1059) ∧
    (if use_m8 then 4133 else 1059) <
      (if use_m8 then (4192#32 : BitVec 32).setWidth 64 else 1088#64).toNat ∧
    (if use_m8 then (4192#32 : BitVec 32).setWidth 64 else 1088#64).toNat ≤ sc := by
  cases use_m8 with
  | true =>
    refine ⟨Nat.lt_of_lt_of_le (by decide : 4130 < 16384) hu,
      Nat.lt_of_lt_of_le (by decide : 4131 < 16384) hu,
      ev_div32_add_le hnp (by decide), ev_div32_add_le hnn (by decide), by decide, ?_⟩
    change (BitVec.setWidth 64 4192#32).toNat ≤ sc
    rw [ev_z64]; exact Nat.le_trans (by decide : 4192 ≤ 16384) hu
  | false =>
    exact ⟨Nat.lt_of_lt_of_le (by decide : 1056 < 2048) hge,
      Nat.lt_of_lt_of_le (by decide : 1057 < 2048) hge,
      ev_div32_add_le hnp (by decide), ev_div32_add_le hnn (by decide), by decide,
      Nat.le_trans (by decide : 1088 ≤ 2048) hge⟩

private theorem ev_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp)
private theorem ev_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, h1⟩ := sep_extract_eq2 hm; let h := hs hp
  ⟨storeOk_frame h1 h.1, sep_eq_subst h.2 (storeMem_frame h1 h.1 v)⟩
private theorem ev_ld_hdr_cell {h : FullHdr} {hp : BitVec 64} {off : Nat} {val : BitVec 64}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : Eq (h.At hp) m1) :
    loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; exact loadVal_cell64 (hsp ▸ (show bytes hp h.toBytes m1 from hh))
private theorem ev_st_hdr_cell {h h' : FullHdr} {hp : BitVec 64} {off : Nat} {v0 v : BitVec 64}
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
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem ev_join0_eq {k : Tup Val [] → Expr Val Cont [i64]}
    {e : Tup Cont [[]] → Expr Val Cont [i64]}
    (hb : wp Γ Q X (k ()) m) (he : ∀ J : Cont [], J () m → wp Γ Q X (e (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons k .nil) e) m :=
  wp_join0 (fun m' => m' = m) (fun _ _ h => h ▸ hb) (fun J hJ => he J (hJ m rfl))

private theorem ev_join1_eq {t : Ty} {k : Tup Val [t] → Expr Val Cont [i64]}
    {e : Tup Cont [[t]] → Expr Val Cont [i64]} (hb : ∀ x : Val t, wp Γ Q X (k (x, ())) m)
    (he : ∀ J : Cont [t], (∀ x, J (x, ()) m) → wp Γ Q X (e (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) (fun _ => Blocks.cons k .nil) e) m :=
  wp_join_state1 (fun x : Val t => x) (fun _ m' => m' = m)
    (fun _ x _ h => h ▸ hb x) (fun J hJ => he J fun x => hJ x m rfl)

private theorem ev_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (ev_ld_l hm fun hh => ev_ld_hdr_cell hoff hs hh) hk

private theorem ev_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .store (t := i64) v (.var p.1) k) m :=
  head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl <|
    let hs := ev_st_l (v := v.val) hm fun hh => ev_st_hdr_cell hoff hslice hupd hh
    ⟨hs.1, hk _ hs.2⟩

private theorem ev_st_oom_ret2 {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q)
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hhi : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm 760#64, ())⟩ fun p =>
      .store (t := i64) (.imm 1#64) (.var p.1) (.ret (.imm 2#64, ()))) m :=
  ev_st_hdr (off := 760) (by decide) h.slice_oom (h.set_oom_toBytes 1#64) (ev_sep_lr4.mpr hs.mem)
    fun _ hm' => head_wp_ret rfl <| ev_finish_hhi hQ (ev_set_oom hF hs hm') (fun _ => hhi) 2#64
      (Or.inr (Or.inl rfl)) (fun hc => by cases hc)

private theorem ev_inc_bve_cnt_ret1 {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q)
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hhi : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm 1088#64, ())⟩ fun p1 =>
      .load i64 (.var p1.1) fun ld =>
      .let_ ⟨.add i64, (.var ld, .imm 1#64, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var hp, .imm 1088#64, ())⟩ fun p3 =>
      .store (t := i64) (.var p2.1) (.var p3.1) (.ret (.imm 1#64, ()))) m :=
  let hm := ev_sep_lr4.mpr hs.mem
  ev_ld_hdr (by decide) h.slice_bve_cnt hm <| head_wp_add (va := h.bve_cnt) (vb := 1#64) rfl rfl <|
    ev_st_hdr (off := 1088) (by decide) h.slice_bve_cnt (h.set_bve_cnt_toBytes _) hm fun _ hm' =>
      head_wp_ret rfl <| ev_finish_hhi hQ (ev_set_bve_cnt hF hs hm') (fun _ => hhi) 1#64
        (Or.inl rfl) (fun hc => by cases hc)

private theorem ev_ld8_val {F : ElimExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp base : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {idx : BitVec 32}
    {k : Val i8 → Expr Val Cont [i64]} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hb : h.values = base) (hi : idx.toNat < vs.values.length)
    (hk : wp Γ Q X (k (vs.values[idx.toNat]'hi)) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z =>
      .let_ ⟨.add i64, (.var base, .var z.1, ())⟩ fun p => .load i8 (.var p.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_load rfl
    (ev_addr8 base (idx.setWidth 64) (ev_z64 idx) ▸
      ev_ld_l (sep_comm (Eq (h.At hp)) _ ▸ (hb ▸ elimVar_carve_val hs))
        (loadVal_array (t := i8) (by decide) hi)) hk

private theorem ev_ld32_scr {F : ElimExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp base : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {idx : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hb : h.scratch_buf = base) (hi : idx.toNat < vs.scratch_buf.length)
    (hk : wp Γ Q X (k (vs.scratch_buf[idx.toNat]'hi)) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z =>
      .let_ ⟨.mul i64, (.var z.1, .imm 4#64, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var base, .var o.1, ())⟩ fun p => .load i32 (.var p.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (ev_addr32 base (idx.setWidth 64) (ev_z64 idx) ▸
      ev_ld_l (sep_comm (Eq (h.At hp)) _ ▸ (hb ▸ elimVar_carve_scr hs))
        (loadVal_array (t := i32) (by decide) hi)) hk

private theorem ev_st32_scr_res {hp base : BitVec 64} {h : FullHdr} {scr : List (BitVec 32)}
    {Rest : Mem 64 → Prop} {idx : Arg Val i32} {v : Arg Val i32} {k : Expr Val Cont [i64]}
    (hi : idx.val.toNat < scr.length) (hm : (Eq (h.At hp) ⋆ (array (t := i32) base scr ⋆ Rest)) m)
    (hk : ∀ m', (Eq (h.At hp) ⋆ (array (t := i32) base (scr.set idx.val.toNat v.val) ⋆ Rest)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun z =>
      .let_ ⟨.mul i64, (.var z.1, .imm 4#64, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var base, .var o.1, ())⟩ fun p => .store v (.var p.1) k) m :=
  let hst := ev_st_l (sep_comm (Eq (h.At hp)) _ ▸ hm)
    (store_array (t := i32) v.val (by decide) hi)
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl
    ⟨ev_addr32 base (idx.val.setWidth 64) (ev_z64 idx.val) ▸ hst.1,
     hk _ (sep_comm _ (Eq (h.At hp)) ▸ (ev_addr32 base (idx.val.setWidth 64) (ev_z64 idx.val) ▸
       hst.2))⟩

private theorem ev_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))

private theorem ev_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))

private theorem ev_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem ev_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem ev_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ule (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.lt_of_not_le (of_decide_eq_false h)))

end HeadKit

/-! ## 2. Modular Phase ASTs (Zero `c0_subexpr!` / `fsplit_wp`) -/

private def evLd64 (hp : Val i64) (off : BitVec 64)
    (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ ⟨.add i64, (.var hp, .imm off, ())⟩ fun p => .load i64 (.var p.1) k

private def evTern32 (b : Bool) (t f : BitVec 32)
    (k : BitVec 32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i32]]) (fun _ => Blocks.cons (fun p => k p.1) Blocks.nil) fun Js =>
    .jnz (.var b) (.jump Js.1 (.imm t, ())) (.jump Js.1 (.imm f, ()))

private def evEntryExpr (hp : BitVec 64)
    (kAfter : BitVec 64 → Bool → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 32 → BitVec 32 → BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  evLd64 hp 928#64 fun sc =>
  .let_ ⟨.cmp .ult i64 .bool rfl, (.var sc, .imm 2048#64, ())⟩ fun c0 =>
  .jnz (.var c0.1) (.ret (.imm 1#64, ()))
    (.let_ ⟨.cmp .uge i64 .bool rfl, (.var sc, .imm 16384#64, ())⟩ fun um =>
     evTern32 um.1 2001#32 512#32 fun occ => evTern32 um.1 2001#32 512#32 fun neg =>
     evTern32 um.1 4002#32 1024#32 fun pm => evTern32 um.1 4066#32 1040#32 fun nm =>
     evTern32 um.1 4130#32 1056#32 fun gf => evTern32 um.1 4131#32 1057#32 fun rg =>
     .group (sig := [[i64]])
       (fun _ => Blocks.cons (fun pr => kAfter sc um.1 occ neg pm nm gf rg pr.1) Blocks.nil)
       fun Jr =>
     .jnz (.var um.1)
       (.let_ ⟨.zext 32 64, (.imm 4192#32, ())⟩ fun z => .jump Jr.1 (.var z.1, ()))
       (.jump Jr.1 (.imm 1088#64, ())))

private def evCollectExpr (hp : BitVec 64) (v occ_lim neg_off : BitVec 32)
    (kPost : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  evLd64 hp 920#64 fun scr => evLd64 hp 64#64 fun vals =>
  evLd64 hp 136#64 fun tmp => evLd64 hp 104#64 fun wvec =>
  evLd64 hp 776#64 fun cv =>
  .let_ ⟨.sext 32 64, (.imm 1#32, ())⟩ fun s1 =>
  .let_ ⟨.shl i64, (.var cv, .var s1.1, ())⟩ fun cv2 =>
  evLd64 hp 32#64 fun acap => evLd64 hp 40#64 fun wcap =>
  .let_ ⟨.shl i32, (.var v, .imm 1#32, ())⟩ fun pl =>
  .let_ ⟨.or i32, (.var pl.1, .imm 1#32, ())⟩ fun nl =>
  .call (as := [i64, i32, i64, i32]) (bs := [i32]) "kissat_bve_collect_occurrences"
    (.var hp, .var pl.1, .var scr, .var occ_lim, ()) fun np =>
  .let_ ⟨.zext 32 64, (.var neg_off, ())⟩ fun zn =>
  .let_ ⟨.mul i64, (.var zn.1, .imm 4#64, ())⟩ fun on =>
  .let_ ⟨.add i64, (.var scr, .var on.1, ())⟩ fun pn =>
  .call (as := [i64, i32, i64, i32]) (bs := [i32]) "kissat_bve_collect_occurrences"
    (.var hp, .var nl.1, .var pn.1, .var occ_lim, ()) fun nn =>
  kPost scr vals tmp wvec cv2.1 acap wcap pl.1 nl.1 np.1 nn.1

private def evExtNeedExpr (hp : BitVec 64) (neg_off np nn : BitVec 32)
    (kAfter : Bool → Bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ ⟨.cmp .ule i32 .bool rfl, (.var np, .var nn, ())⟩ fun pp =>
  .group (sig := [[i64]]) (fun _ => Blocks.cons (fun pen =>
    .group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pek => kAfter pp.1 pek.1) Blocks.nil)
      fun Jek =>
    evLd64 hp 912#64 fun el => evLd64 hp 904#64 fun ec =>
    .let_ ⟨.cmp .ule i64 .bool rfl, (.var el, .var ec, ())⟩ fun cle =>
    .jnz (.var cle.1)
      (evLd64 hp 904#64 fun ec2 => evLd64 hp 912#64 fun el2 =>
       .let_ ⟨.sub i64, (.var ec2, .var el2, ())⟩ fun df =>
       .let_ ⟨.cmp .ule i64 .bool rfl, (.var pen.1, .var df.1, ())⟩ fun cok =>
       .jnz (.var cok.1) (.jump Jek.1 (.imm true, ())) (.jump Jek.1 (.imm false, ())))
      (.jump Jek.1 (.imm false, ()))) Blocks.nil) fun Jen =>
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    .group (sig := [[i64]])
      (fun _ => Blocks.cons (fun px => .jump Jen.1 (.var px.1, ())) Blocks.nil) fun Jen2 =>
    .let_ ⟨.cmp .ugt i32 .bool rfl, (.var np, .imm 0#32, ())⟩ fun cp =>
    .jnz (.var cp.1) (.jump Jen2.1 (.imm 1#64, ()))
      (.let_ ⟨.cmp .ugt i32 .bool rfl, (.var nn, .imm 0#32, ())⟩ fun cn =>
       .jnz (.var cn.1) (.jump Jen2.1 (.imm 1#64, ())) (.jump Jen2.1 (.imm 0#64, ()))))
    Blocks.nil) fun Jen1 =>
  .let_ ⟨.cmp .eq i32 .bool rfl, (.var np, .imm 0#32, ())⟩ fun zp =>
  .jnz (.var zp.1) (.jump Jen1.1 ())
    (.let_ ⟨.cmp .eq i32 .bool rfl, (.var nn, .imm 0#32, ())⟩ fun zn =>
     .jnz (.var zn.1) (.jump Jen1.1 ())
       (.group (sig := [[i64]]) (fun _ => Blocks.cons (fun px =>
          .let_ ⟨.add i64, (.var px.1, .imm 1#64, ())⟩ fun px1 => .jump Jen.1 (.var px1.1, ()))
          Blocks.nil) fun Jen3 =>
        .jnz (.var pp.1)
          (.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_bve_extend_need"
            (.var hp, .imm 0#32, .var np, ()) fun r => .jump Jen3.1 (.var r.1, ()))
          (.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_bve_extend_need"
            (.var hp, .var neg_off, .var nn, ()) fun r => .jump Jen3.1 (.var r.1, ()))))

private def evDispatchExpr (hp : BitVec 64) (neg_off np nn : BitVec 32)
    (kPure : Expr Val Cont [i64]) (kAfter : Bool → Bool → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => kPure) Blocks.nil) fun Jp =>
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      .let_ ⟨.cmp .eq i32 .bool rfl, (.var np, .imm 0xFFFFFFFF#32, ())⟩ fun c1 =>
      .jnz (.var c1.1) (.ret (.imm 1#64, ()))
        (.let_ ⟨.cmp .eq i32 .bool rfl, (.var nn, .imm 0xFFFFFFFF#32, ())⟩ fun c2 =>
         .jnz (.var c2.1) (.ret (.imm 1#64, ()))
           (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              evExtNeedExpr hp neg_off np nn kAfter) Blocks.nil) fun J2k =>
            .let_ ⟨.cmp .ugt i32 .bool rfl, (.var np, .imm 0#32, ())⟩ fun cp =>
            .jnz (.var cp.1)
              (.let_ ⟨.cmp .ugt i32 .bool rfl, (.var nn, .imm 0#32, ())⟩ fun cn =>
               .jnz (.var cn.1)
                 (.let_ ⟨.zext 32 64, (.var np, ())⟩ fun z1 =>
                  .let_ ⟨.zext 32 64, (.var nn, ())⟩ fun z2 =>
                  .let_ ⟨.add i64, (.var z1.1, .var z2.1, ())⟩ fun sm =>
                  .let_ ⟨.cmp .ugt i64 .bool rfl, (.var sm.1, .imm 2000#64, ())⟩ fun c2k =>
                  .jnz (.var c2k.1) (.ret (.imm 1#64, ())) (.jump J2k.1 ()))
                 (.jump J2k.1 ()))
              (.jump J2k.1 ())))) Blocks.nil) fun Jr =>
    .let_ ⟨.cmp .eq i32 .bool rfl, (.var nn, .imm 0#32, ())⟩ fun cn =>
    .jnz (.var cn.1)
      (.let_ ⟨.cmp .eq i32 .bool rfl, (.var np, .imm 0xFFFFFFFF#32, ())⟩ fun cp =>
       .jnz (.var cp.1) (.jump Jp.1 ()) (.jump Jr.1 ()))
      (.jump Jr.1 ())) Blocks.nil) fun J1 =>
  .let_ ⟨.cmp .eq i32 .bool rfl, (.var np, .imm 0#32, ())⟩ fun cp =>
  .jnz (.var cp.1)
    (.let_ ⟨.cmp .eq i32 .bool rfl, (.var nn, .imm 0xFFFFFFFF#32, ())⟩ fun cn =>
     .jnz (.var cn.1) (.jump Jp.1 ()) (.jump J1.1 ()))
    (.jump J1.1 ())

private noncomputable def evPureWeakenExpr (p : Tup Val [i64, i32])
    (pl nl neg_off np nn : BitVec 32) (ext_ok : Bool)
    (kRest : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
    .jnz (.var ext_ok)
    (.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
      .let_ ⟨.add i64, (.var p.1, .imm 760, ())⟩ fun p =>
      .store (t := i64) (.imm 1) (.var p.1) (.ret (.imm 2, ()))) Blocks.nil) fun Js =>
     .group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
      .group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
        .call (as := [i64, i32, i32]) (bs := []) "kissat_deactivate_variable"
          (.var p.1, .var p.2.1, .imm 2, ()) fun _ =>
        evLd64 p.1 1088#64 fun ld =>
        .let_ ⟨.add i64, (.var ld, .imm 1, ())⟩ fun p2 =>
        .let_ ⟨.add i64, (.var p.1, .imm 1088, ())⟩ fun p3 =>
        .store (.var p2.1) (.var p3.1) (.ret (.imm 1, ()))) Blocks.nil) fun Js3 =>
      .let_ ⟨.cmp .ugt i32 .bool rfl, (.var nn, .imm 0, ())⟩ fun c => .jnz (.var c.1)
        (.call (as := [i64, i32, i32, i32]) (bs := [.bool]) "kissat_bve_weaken_unit"
          (.var p.1, .var nl, .var neg_off, .var nn, ()) fun r =>
          .jnz (.var r.1) (.jump Js3.1 ()) (.jump Js.1 ())) (.jump Js3.1 ())) Blocks.nil) fun Js2 =>
     .let_ ⟨.cmp .ugt i32 .bool rfl, (.var np, .imm 0, ())⟩ fun c => .jnz (.var c.1)
       (.call (as := [i64, i32, i32, i32]) (bs := [.bool]) "kissat_bve_weaken_unit"
         (.var p.1, .var pl, .imm 0, .var np, ()) fun r =>
         .jnz (.var r.1) (.jump Js2.1 ()) (.jump Js.1 ())) (.jump Js2.1 ()))
    (.let_ ⟨.add i64, (.var p.1, .imm 760, ())⟩ fun p =>
      .store (t := i64) (.imm 1) (.var p.1) (.ret (.imm 2, ())))) Blocks.nil)
  fun Js2 => .let_ ⟨.cmp .eq i32 .bool rfl, (.var np, .imm 0, ())⟩ fun c1 =>
    .jnz (.var c1.1) (.jump Js2.1 ())
      (.let_ ⟨.cmp .eq i32 .bool rfl, (.var nn, .imm 0, ())⟩ fun c2 =>
        .jnz (.var c2.1) (.jump Js2.1 ()) kRest)

private noncomputable def evGatesAndResExpr (p : Tup Val [i64, i32]) (ld scr vals tmp : BitVec 64)
    (pl nl neg_off pos_mask neg_mask gf_idx rg_idx np nn : BitVec 32)
    (r_off cv2 lim_cls : BitVec 64) (use_m8 : Bool)
    (Jtail : Cont [i64, i64, i64, .bool]) : Expr Val Cont [i64] :=
  .jnz (.imm true)
    (.let_ ⟨.cmp .ugt i32 .bool rfl, (.var np, .var nn, ())⟩ fun p345 =>
    .group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
      evLd64 p.1 1024#64 fun ld9 =>
      .let_ ⟨.cmp .ne i64 .bool rfl, (.var ld9, .imm 0, ())⟩ fun p45 =>
      .jnz (.var p45.1) (.ret (.imm 20, ()))
        (.let_ ⟨.zext 32 64, (.var pl, ())⟩ fun p46 =>
        .let_ ⟨.add i64, (.var vals, .var p46.1, ())⟩ fun p47 => .load i8 (.var p47.1) fun ld10 =>
        .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p48 =>
        .let_ ⟨.sext 8 32, (.var ld10, ())⟩ fun p49 =>
        .let_ ⟨.sext 8 32, (.var p48.1, ())⟩ fun p50 =>
        .let_ ⟨.cmp .ne i32 .bool rfl, (.var p49.1, .var p50.1, ())⟩ fun p51 =>
        .jnz (.var p51.1) (.ret (.imm 1, ()))
          (.let_ ⟨.zext 32 64, (.var gf_idx, ())⟩ fun p52 =>
          .let_ ⟨.mul i64, (.var p52.1, .imm 4, ())⟩ fun p53 =>
          .let_ ⟨.add i64, (.var scr, .var p53.1, ())⟩ fun p54 => .load i32 (.var p54.1) fun ld11 =>
          .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld11, .imm 0, ())⟩ fun p55 =>
          .let_ ⟨.zext 32 64, (.var rg_idx, ())⟩ fun p56 =>
          .let_ ⟨.mul i64, (.var p56.1, .imm 4, ())⟩ fun p57 =>
          .let_ ⟨.add i64, (.var scr, .var p57.1, ())⟩ fun p58 => .load i32 (.var p58.1) fun ld12 =>
          .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld12, .imm 0, ())⟩ fun p59 =>
          evLd64 p.1 1144#64 fun ld13 => evLd64 p.1 112#64 fun ld14 =>
          evResLoopsExpr p.1 ld scr vals tmp ld14 ld13 r_off cv2 lim_cls pl nl np nn
            neg_off pos_mask neg_mask p345.1 p55.1 p59.1 Jtail))) Blocks.nil)
      fun Js =>
      .jnz (.var use_m8)
        (.call (as := [i64, i32, i32, i32, .bool]) (bs := []) "kissat_find_gates_dir"
          (.var p.1, .var p.2.1, .var np, .var nn, .var p345.1, ()) fun _ => .jump Js.1 ())
        (.let_ ⟨.zext 32 64, (.imm 1056, ())⟩ fun fa =>
         .let_ ⟨.mul i64, (.var fa.1, .imm 4, ())⟩ fun fb =>
         .let_ ⟨.add i64, (.var scr, .var fb.1, ())⟩ fun fc =>
         .store (.imm (t := i32) 0) (.var fc.1)
          (.let_ ⟨.zext 32 64, (.imm 1057, ())⟩ fun fd =>
           .let_ ⟨.mul i64, (.var fd.1, .imm 4, ())⟩ fun fe =>
           .let_ ⟨.add i64, (.var scr, .var fe.1, ())⟩ fun ff =>
           .store (.imm (t := i32) 0) (.var ff.1) (.jump Js.1 ()))))
    (.jump Jtail (.var r_off, .imm 0, .imm 0, .imm true, ()))

/-! ## 3. Phase Invariants & WP Proofs -/

private noncomputable def EvOomInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) : (FullHdr × ArrVals) → Mem 64 → Prop :=
  fun s mO =>
    ElimVarInv F F0 F_cur hp h0 vs0 R s.1 s.2 mO ∧
    (s.2.scratch_buf[bveHeapIdx s.1]?.getD 0#32).toNat ≤ s.1.cur_vars.toNat

private noncomputable def EvMidInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 h2 : FullHdr) (vs0 vs2 : ArrVals)
    (R : Mem 64 → Prop) : (FullHdr × ArrVals) → Mem 64 → Prop :=
  fun s mM =>
    ElimVarInv F F0 F_cur hp h0 vs0 R s.1 s.2 mM ∧
    ScrFrame vs2.scratch_buf s.2.scratch_buf (bveHeapIdx h2) (bveHeapIdx h2 + 1) ∧
    (s.2.scratch_buf[bveHeapIdx s.1]?.getD 0#32).toNat ≤ s.1.cur_vars.toNat ∧
    arenaClauseRefs s.2.arena s.1.arena_len.toNat =
      arenaClauseRefs vs2.arena h0.arena_len.toNat ∧
    s.1.cur_vars = h0.cur_vars ∧ s.1.scratch_cap = h0.scratch_cap

private noncomputable def EvGInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr) (vs0 vs2 : ArrVals)
    (R : Mem 64 → Prop) (neg_off np nn : BitVec 32) :
    (FullHdr × ArrVals) → Mem 64 → Prop :=
  fun s mG =>
    ElimVarInv F F0 F_cur hp h0 vs0 R s.1 s.2 mG ∧
    arenaClauseRefs s.2.arena s.1.arena_len.toNat =
      arenaClauseRefs vs2.arena h0.arena_len.toNat ∧
    s.1.arena_len = h0.arena_len ∧ s.1.cur_vars = h0.cur_vars ∧ s.1.scratch_cap = h0.scratch_cap ∧
    (s.2.scratch_buf[bveHeapIdx s.1]?.getD 0#32).toNat ≤ s.1.cur_vars.toNat ∧
    (∀ i < np.toNat, s.2.scratch_buf[i]? = vs2.scratch_buf[i]?) ∧
    (∀ j < nn.toNat, s.2.scratch_buf[neg_off.toNat + j]? = vs2.scratch_buf[neg_off.toNat + j]?)

private noncomputable def EvPreTailInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr) (vs0 vs2 : ArrVals)
    (R : Mem 64 → Prop) (neg_off np nn : BitVec 32) (r_off : BitVec 64) :
    (BitVec 64 × BitVec 64 × BitVec 64 × Bool × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun s mT =>
    let rp := s.1; let hT := s.2.2.2.2.1; let vsT := s.2.2.2.2.2
    ElimVarInv F F0 F_cur hp h0 vs0 R hT vsT mT ∧
    arenaClauseRefs vsT.arena hT.arena_len.toNat = arenaClauseRefs vs2.arena h0.arena_len.toNat ∧
    hT.arena_len = h0.arena_len ∧ hT.cur_vars = h0.cur_vars ∧ hT.scratch_cap = h0.scratch_cap ∧
    (∀ i < np.toNat, vsT.scratch_buf[i]? = vs2.scratch_buf[i]?) ∧
    (∀ j < nn.toNat, vsT.scratch_buf[neg_off.toNat + j]? = vs2.scratch_buf[neg_off.toNat + j]?) ∧
    (vsT.scratch_buf[bveHeapIdx hT]?.getD 0#32).toNat ≤ hT.cur_vars.toNat ∧
    r_off.toNat ≤ rp.toNat ∧ rp.toNat ≤ h0.scratch_cap.toNat ∧
    ResBufOk F_cur h0.cur_vars.toNat vsT.scratch_buf rp.toNat r_off.toNat

private theorem ev_pure_weaken_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {v pl nl neg_off np nn : BitVec 32}
    {ext_ok : Bool} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost} {kRest : Expr Val Cont [i64]}
    (hWU : Γ.Has "kissat_bve_weaken_unit" (bveWeakenUnitSpecWith F))
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hs2 : ElimVarInv F F0 F_cur hp h0 vs0 R h2 vs2 m2)
    (hal2 : h2.arena_len = h0.arena_len) (hcv2 : h2.cur_vars = h0.cur_vars)
    (hsc2 : h2.scratch_cap = h0.scratch_cap) (hscap_ge : 2048 ≤ h0.scratch_cap.toNat)
    (hhi2 : (vs2.scratch_buf[bveHeapIdx h2]?.getD 0#32).toNat ≤ h2.cur_vars.toNat)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (hpl_lt : pl.toNat < 2 * h0.cur_vars.toNat) (hnl_lt : nl.toNat < 2 * h0.cur_vars.toNat)
    (hnp_bd : np.toNat ≤ h0.scratch_cap.toNat)
    (hnn_bd : neg_off.toNat + nn.toNat ≤ h0.scratch_cap.toNat)
    (hnp_hi : np.toNat ≤ bveHeapIdx h0) (hnn_hi : neg_off.toNat + nn.toNat ≤ bveHeapIdx h0)
    (hpos : ∀ i < np.toNat,
      BveWeakItemOk h0.cur_vars.toNat h0.arena_len.toNat vs2.arena (vs2.scratch_buf[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat, BveWeakItemOk h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
      (vs2.scratch_buf[neg_off.toNat + j]?.getD 0#32))
    (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q) (hRest : wp Γ Q X kRest m2) :
    wp Γ Q X (evPureWeakenExpr (hp, v, ()) pl nl neg_off np nn ext_ok kRest) m2 := by
  dsimp only [evPureWeakenExpr, evLd64]
  have hbhi2 : bveHeapIdx h2 = bveHeapIdx h0 := ev_bveHeapIdx_congr hsc2
  have hscr_len2 : vs2.scratch_buf.length = h2.scratch_cap.toNat :=
    hs2.lens .scratch_buf (by decide)
  have h1060 : 1060 ≤ h0.scratch_cap.toNat := Nat.le_trans (by decide : 1060 ≤ 2048) hscap_ge
  refine ev_join0_eq ?_ fun _ hJdo =>
    ev_jnz_eq rfl rfl (fun _ => head_wp_jump rfl rfl hJdo) fun _ =>
      ev_jnz_eq rfl rfl (fun _ => head_wp_jump rfl rfl hJdo) fun _ => hRest
  refine head_wp_jnz (vc := ext_ok) rfl (fun _ => ?_) (fun _ => ev_st_oom_ret2 hF hQ hs2 hhi2)
  refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
    (EvOomInv F F0 F_cur hp h0 vs0 R) (fun _ s mO h => by
      rw [Blocks.get_here]; exact ev_st_oom_ret2 hF hQ h.1 h.2) fun _ hJoom =>
    wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
      (EvMidInv F F0 F_cur hp h0 h2 vs0 vs2 R) ?_ ?_
  · intro _ sM mM hM; rw [Blocks.get_here]
    have hsM := hM.1; have hscrM := hM.2.1; have hhiM := hM.2.2.1
    have hrefM := hM.2.2.2.1; have hcvM := hM.2.2.2.2.1; have hscM := hM.2.2.2.2.2
    refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
      (EvOomInv F F0 F_cur hp h0 vs0 R) (fun _ sW mW hW => by
        rw [Blocks.get_here]
        refine elimVar_call_deactivate hDeact hW.1 (by rw [hW.1.frame.cur_vars]; exact hv0) ?_
        intro hD vsD mD hsD _ _ hscrD hcvD hscD
        exact ev_inc_bve_cnt_ret1 hF hQ hsD
          (by rw [ev_bveHeapIdx_congr hscD, hcvD, hscrD]; exact hW.2)) fun _ hJdeact =>
      ev_jnz_ugt rfl rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJdeact sM mM ⟨hsM, hhiM⟩))
    refine elimVar_call_weaken_unit hWU hsM (by rw [hcvM]; exact hnl_lt)
      (by rw [hscM]; exact h1060) (by rw [hscM]; exact hnn_bd)
      (by rw [ev_bveHeapIdx_congr hscM]; exact hnn_hi) hhiM (fun j hj => by
        have hget := hscrM.2 (neg_off.toNat + j)
          (hscr_len2.symm ▸ hsc2.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hnn_bd)
          (Or.inl (hbhi2.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hnn_hi))
        rw [hcvM, hget]; exact bveWeakItemOk_congr_refs (hneg j hj) hrefM)
      fun ok hN vsN mN hsN _ hhiN _ _ _ => head_wp_jnz (vc := ok) rfl
        (fun _ => head_wp_jump rfl rfl (hJdeact (hN, vsN) mN ⟨hsN, hhiN⟩))
        (fun _ => head_wp_jump rfl rfl (hJoom (hN, vsN) mN ⟨hsN, hhiN⟩))
  · intro _ hJmid
    refine ev_jnz_ugt rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl
      (hJmid (h2, vs2) m2 ⟨hs2, ⟨rfl, fun _ _ _ => rfl⟩, hhi2, by rw [hal2], hcv2, hsc2⟩))
    refine elimVar_call_weaken_unit hWU hs2 (by rw [hcv2]; exact hpl_lt)
      (by rw [hsc2]; exact h1060)
      (by change 0 + np.toNat ≤ h2.scratch_cap.toNat; rw [Nat.zero_add, hsc2]; exact hnp_bd)
      (by change 0 + np.toNat ≤ bveHeapIdx h2; rw [Nat.zero_add, hbhi2]; exact hnp_hi) hhi2
      (fun i hi => by
        change BveWeakItemOk h2.cur_vars.toNat h2.arena_len.toNat vs2.arena
          (vs2.scratch_buf[0 + i]?.getD 0#32)
        rw [Nat.zero_add, hcv2, hal2]; exact hpos i hi)
      fun ok hP vsP mP hsP hscrP hhiP hrefP hcvP hscP => head_wp_jnz (vc := ok) rfl
        (fun _ => head_wp_jump rfl rfl (hJmid (hP, vsP) mP
          ⟨hsP, hscrP, hhiP, by rw [hrefP, hal2], hcvP.trans hcv2, hscP.trans hsc2⟩))
        (fun _ => head_wp_jump rfl rfl (hJoom (hP, vsP) mP ⟨hsP, hhiP⟩))

private theorem ev_post_gates_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {F : ElimExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp scr vals : BitVec 64} {h0 hG : FullHdr} {vs0 vsG : ArrVals} {R : Mem 64 → Prop}
    {pl gf_idx rg_idx : BitVec 32} {k : Bool → Bool → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hsG : ElimVarInv F F0 F_cur hp h0 vs0 R hG vsG m) (hvp : hG.values = vals)
    (hsp : hG.scratch_buf = scr) (hpl : pl.toNat < vsG.values.length)
    (hgf : gf_idx.toNat < vsG.scratch_buf.length) (hrg : rg_idx.toNat < vsG.scratch_buf.length)
    (hInc : hG.inconsistent ≠ 0#64 → Q (20#64, ()) m) (hVal : Q (1#64, ()) m)
    (hK : wp Γ Q X (k (vsG.scratch_buf[gf_idx.toNat]'hgf != 0#32)
      (vsG.scratch_buf[rg_idx.toNat]'hrg != 0#32) hG.res_sz hG.arena) m) :
    wp Γ Q X (evLd64 hp 1024#64 fun ld9 =>
      .let_ ⟨.cmp .ne i64 .bool rfl, (.var ld9, .imm 0, ())⟩ fun p45 =>
      .jnz (.var p45.1) (.ret (.imm 20, ()))
        (.let_ ⟨.zext 32 64, (.var pl, ())⟩ fun p46 =>
        .let_ ⟨.add i64, (.var vals, .var p46.1, ())⟩ fun p47 => .load i8 (.var p47.1) fun ld10 =>
        .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p48 =>
        .let_ ⟨.sext 8 32, (.var ld10, ())⟩ fun p49 =>
        .let_ ⟨.sext 8 32, (.var p48.1, ())⟩ fun p50 =>
        .let_ ⟨.cmp .ne i32 .bool rfl, (.var p49.1, .var p50.1, ())⟩ fun p51 =>
        .jnz (.var p51.1) (.ret (.imm 1, ()))
          (.let_ ⟨.zext 32 64, (.var gf_idx, ())⟩ fun p52 =>
          .let_ ⟨.mul i64, (.var p52.1, .imm 4, ())⟩ fun p53 =>
          .let_ ⟨.add i64, (.var scr, .var p53.1, ())⟩ fun p54 => .load i32 (.var p54.1) fun ld11 =>
          .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld11, .imm 0, ())⟩ fun p55 =>
          .let_ ⟨.zext 32 64, (.var rg_idx, ())⟩ fun p56 =>
          .let_ ⟨.mul i64, (.var p56.1, .imm 4, ())⟩ fun p57 =>
          .let_ ⟨.add i64, (.var scr, .var p57.1, ())⟩ fun p58 => .load i32 (.var p58.1) fun ld12 =>
          .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld12, .imm 0, ())⟩ fun p59 =>
          evLd64 hp 1144#64 fun ld13 => evLd64 hp 112#64 fun ld14 =>
          k p55.1 p59.1 ld13 ld14))) m :=
  let hmG := ev_sep_lr4.mpr hsG.mem
  ev_ld_hdr (by decide) hG.slice_inconsistent hmG <|
    ev_jnz_ne (va := hG.inconsistent) (vb := 0#64) rfl rfl (fun h => head_wp_ret rfl (hInc h))
      fun _ => ev_ld8_val hsG hvp hpl <| head_wp_trunc_lit (v := 0#8) (by decide) rfl <|
      head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
      ev_jnz_ne rfl rfl (fun _ => head_wp_ret rfl hVal) fun _ =>
      ev_ld32_scr hsG hsp hgf <| head_wp_cmp_ne rfl rfl <|
      ev_ld32_scr hsG hsp hrg <| head_wp_cmp_ne rfl rfl <|
      ev_ld_hdr (by decide) hG.slice_res_sz hmG <| ev_ld_hdr (by decide) hG.slice_arena hmG hK

private theorem ev_gates_and_res_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp lim_cls : BitVec 64} {v pl nl np nn : BitVec 32}
    {use_m8 : Bool} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jtail : Cont [i64, i64, i64, .bool]}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hFGD : Γ.Has "kissat_find_gates_dir" (findGatesDirSpecWith F))
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hs2 : ElimVarInv F F0 F_cur hp h0 vs0 R h2 vs2 m2)
    (hal2 : h2.arena_len = h0.arena_len) (hcv2 : h2.cur_vars = h0.cur_vars)
    (hsc2 : h2.scratch_cap = h0.scratch_cap) (hscap_ge : 2048 ≤ h0.scratch_cap.toNat)
    (huse_bounds : if use_m8 then 16384 ≤ h0.scratch_cap.toNat else h0.scratch_cap.toNat < 16384)
    (hhi2 : (vs2.scratch_buf[bveHeapIdx h2]?.getD 0#32).toNat ≤ h2.cur_vars.toNat)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (hpl_eq : pl.toNat = 2 * v.toNat) (hnl_eq : nl.toNat = 2 * v.toNat + 1)
    (hnp_le : np.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat)
    (hnn_le : nn.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat)
    (hpos2 : ∀ i < np.toNat, BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
      (2 * v.toNat) (vs2.scratch_buf[i]?.getD 0#32))
    (hneg2 : ∀ j < nn.toNat, BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
      (2 * v.toNat + 1)
      (vs2.scratch_buf[(if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat + j]?.getD 0#32))
    (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q)
    (hJtail : ∀ (rp r_cnt w_est : BitVec 64) (fit : Bool) (hT : FullHdr) (vsT : ArrVals)
      (mT : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R hT vsT mT →
      arenaClauseRefs vsT.arena hT.arena_len.toNat = arenaClauseRefs vs2.arena h0.arena_len.toNat →
      hT.arena_len = h0.arena_len → hT.cur_vars = h0.cur_vars → hT.scratch_cap = h0.scratch_cap →
      (∀ i < np.toNat, vsT.scratch_buf[i]? = vs2.scratch_buf[i]?) →
      (∀ j < nn.toNat,
        vsT.scratch_buf[(if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat + j]? =
          vs2.scratch_buf[(if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat + j]?) →
      (vsT.scratch_buf[bveHeapIdx hT]?.getD 0#32).toNat ≤ hT.cur_vars.toNat →
      (if use_m8 then (4192#32 : BitVec 32).setWidth 64 else 1088#64).toNat ≤ rp.toNat →
      rp.toNat ≤ h0.scratch_cap.toNat →
      ResBufOk F_cur h0.cur_vars.toNat vsT.scratch_buf rp.toNat
        (if use_m8 then (4192#32 : BitVec 32).setWidth 64 else 1088#64).toNat →
      Jtail (rp, r_cnt, w_est, fit, ()) mT) :
    wp Γ Q X (evGatesAndResExpr (hp, v, ()) h0.scratch_cap h0.scratch_buf h0.values h0.tmp_lits
      pl nl (if use_m8 then 2001#32 else 512#32)
      (if use_m8 then 4002#32 else 1024#32) (if use_m8 then 4066#32 else 1040#32)
      (if use_m8 then 4130#32 else 1056#32) (if use_m8 then 4131#32 else 1057#32) np nn
      (if use_m8 then (4192#32).setWidth 64 else 1088#64) (h0.cur_vars <<< (1 : Nat))
      lim_cls use_m8 Jtail) m2 := by
  dsimp only [evGatesAndResExpr]
  let neg_off : BitVec 32 := if use_m8 then 2001#32 else 512#32
  have hbhi0 := ev_bveHeapIdx_m8 huse_bounds
  refine head_wp_jnz (vc := true) rfl (fun _ => ?_) (fun hc => by cases hc)
  refine head_wp_cmp_ugt rfl rfl <|
    wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
      (EvGInv F F0 F_cur hp h0 vs0 vs2 R neg_off np nn) ?_ ?_
  · intro _ sG mG hG; rw [Blocks.get_here]
    have hsG := hG.1; have hrefsG := hG.2.1; have halG := hG.2.2.1; have hcvG := hG.2.2.2.1
    have hscG := hG.2.2.2.2.1; have hhiG := hG.2.2.2.2.2.1
    have hpsG := hG.2.2.2.2.2.2.1; have hnsG := hG.2.2.2.2.2.2.2
    have hvpG : sG.1.values = h0.values := congrArg FullHdrCfg.values hsG.frame.cfg
    have hspG : sG.1.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hsG.frame.cfg
    have har_pG : sG.1.arena = h0.arena := congrArg FullHdrCfg.arena hsG.frame.cfg
    have hvlG : sG.2.values.length = 2 * sG.1.max_vars.toNat := hsG.lens .values (by decide)
    have hpl_vlen : pl.toNat < sG.2.values.length := hvlG.symm ▸ Nat.lt_of_lt_of_le
      (hcvG.symm ▸ hpl_eq.symm ▸ ev_2v_lt hv0) (Nat.mul_le_mul_left 2 hsG.bounds.cur_vars_le)
    have hslG : sG.2.scratch_buf.length = sG.1.scratch_cap.toNat :=
      hsG.lens .scratch_buf (by decide)
    have hmb := ev_m8_res_bounds hscap_ge huse_bounds hnp_le hnn_le
    refine ev_post_gates_wp hsG hvpG hspG hpl_vlen
      (hslG.symm ▸ hscG.symm ▸ hmb.1) (hslG.symm ▸ hscG.symm ▸ hmb.2.1)
      (fun hinc => ev_finish_hhi hQ hsG (fun _ => hhiG) 20#64 (Or.inr (Or.inr rfl))
        (fun _ => elimVar_unsat_of_inc hsG hinc))
      (ev_finish_hhi hQ hsG (fun _ => hhiG) 1#64 (Or.inl rfl) (fun hc => by cases hc)) ?_
    rw [har_pG]
    exact elimVar_res_loops_wp hF hDec hPush hGP hAsn hsG hv0 hpl_eq hnl_eq hrefsG halG hcvG hscG
      hscap_ge hhiG (ev_m8_hi_le hbhi0 hnp_le) (ev_m8_neg_hi_le hbhi0 hnn_le)
      (hbhi0.symm ▸ hmb.2.2.1) (hbhi0.symm ▸ hmb.2.2.2.1) (hbhi0.symm ▸ hmb.2.2.2.2.1)
      hmb.2.2.2.2.2 hpos2 hneg2 hpsG hnsG hQ hJtail
  · intro _ hJg
    cases use_m8 with
    | true =>
      refine head_wp_jnz (vc := true) rfl (fun _ => ?_) (fun hc => by cases hc)
      refine elimVar_call_find_gates_dir hFGD hs2 (hsc2.symm ▸ huse_bounds) hhi2
        (by rw [hcv2]; exact hv0) hnp_le hnn_le (by rw [hcv2, hal2]; exact hpos2)
        (by rw [hcv2, hal2]; exact hneg2) fun hG vsG mG hsG hrefsG halG hcvG hscG hhiG hpsG hnsG =>
        head_wp_jump rfl rfl <| hJg (hG, vsG) mG
          ⟨hsG, by rw [hrefsG, hal2], halG.trans hal2, hcvG.trans hcv2, hscG.trans hsc2,
           hhiG, hpsG, hnsG⟩
    | false =>
      refine head_wp_jnz (vc := false) rfl (fun hc => by cases hc) (fun _ => ?_)
      have hsc2_lt16 : h2.scratch_cap.toNat < 16384 := hsc2.symm ▸ huse_bounds
      have hscr_len : vs2.scratch_buf.length = h2.scratch_cap.toNat :=
        hs2.lens .scratch_buf (by decide)
      have h1056_lt : 1056 < vs2.scratch_buf.length :=
        hscr_len.symm ▸ hsc2.symm ▸ Nat.lt_of_lt_of_le (by decide : 1056 < 2048) hscap_ge
      have h1057_lt : 1057 < (vs2.scratch_buf.set 1056 0#32).length := by
        rw [List.length_set, hscr_len, hsc2]
        exact Nat.lt_of_lt_of_le (by decide : 1057 < 2048) hscap_ge
      have hsp_eq : h2.scratch_buf = h0.scratch_buf :=
        congrArg FullHdrCfg.scratch_buf hs2.frame.cfg
      refine ev_st32_scr_res (idx := .imm 1056#32) h1056_lt (hsp_eq ▸ elimVar_carve_res_wr hs2)
        fun _ hm1 => ev_st32_scr_res (idx := .imm 1057#32) h1057_lt hm1 fun m_s hm_s =>
        head_wp_jump rfl rfl ?_
      let scr' := (vs2.scratch_buf.set 1056 0#32).set 1057 0#32
      have hbhi2_eq : bveHeapIdx h2 = 1059 := by
        unfold bveHeapIdx; exact ite_eq_right (Nat.not_le.mpr hsc2_lt16)
      have hhiG : (scr'[bveHeapIdx h2]?.getD 0#32).toNat ≤ h2.cur_vars.toNat := by
        rw [hbhi2_eq]; dsimp only [scr']
        rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
        rwa [hbhi2_eq] at hhi2
      exact hJg (h2, { vs2 with scratch_buf := scr' }) m_s
        ⟨elimVar_update_scr_res hs2 (by rw [List.length_set, List.length_set, hscr_len])
          (hsp_eq.symm ▸ hm_s), by rw [hal2], hal2, hcv2, hsc2, hhiG,
         fun i hi => by
           have hlt : i < 512 := Nat.lt_of_lt_of_le hi hnp_le; dsimp only [scr']
           rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans hlt (by decide))),
             List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans hlt (by decide)))],
         fun j hj => by
           have hlt : j < 512 := Nat.lt_of_lt_of_le hj hnn_le
           change scr'[512 + j]? = vs2.scratch_buf[512 + j]?; dsimp only [scr']
           rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt 512)
                 (by decide))),
             List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt 512)
                 (by decide)))]⟩

private theorem ev_entry_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h0 : FullHdr} {R_hdr : Mem 64 → Prop} {m : Mem 64}
    {kAfter : BitVec 64 → Bool → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 → Expr Val Cont [i64]}
    (hm : (Eq (h0.At hp) ⋆ R_hdr) m) (hSmall : Unit → Q (1#64, ()) m)
    (hGe : 2048 ≤ h0.scratch_cap.toNat →
      let use_m8 := BitVec.ule 16384#64 h0.scratch_cap
      wp Γ Q X (kAfter h0.scratch_cap use_m8
        (if use_m8 then 2001#32 else 512#32) (if use_m8 then 2001#32 else 512#32)
        (if use_m8 then 4002#32 else 1024#32) (if use_m8 then 4066#32 else 1040#32)
        (if use_m8 then 4130#32 else 1056#32) (if use_m8 then 4131#32 else 1057#32)
        (if use_m8 then (4192#32).setWidth 64 else 1088#64)) m) :
    wp Γ Q X (evEntryExpr hp kAfter) m := by
  dsimp only [evEntryExpr, evLd64, evTern32]
  exact ev_ld_hdr (by decide) h0.slice_scratch_cap hm <|
    ev_jnz_ult (va := h0.scratch_cap) (vb := 2048#64) rfl rfl
      (fun _ => head_wp_ret rfl (hSmall ())) fun hscap_ge =>
    head_wp_cmp_uge (va := h0.scratch_cap) (vb := 16384#64) rfl rfl <|
    wp_ternary_u32 _ 2001#32 512#32 _ <| wp_ternary_u32 _ 2001#32 512#32 _ <|
    wp_ternary_u32 _ 4002#32 1024#32 _ <| wp_ternary_u32 _ 4066#32 1040#32 _ <|
    wp_ternary_u32 _ 4130#32 1056#32 _ <| wp_ternary_u32 _ 4131#32 1057#32 _ <|
    wp_ternary_u64_zext _ 4192#32 1088#64 _ (hGe hscap_ge)

private theorem ev_collect_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {v : BitVec 32}
    {use_m8 : Bool} {h0 : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    {kPost : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      Expr Val Cont [i64]}
    (hCol : Γ.Has "kissat_bve_collect_occurrences" bveCollectOccurrencesSpec)
    (hs0 : ElimVarInv F F0 F_cur hp h0 vs0 R h0 vs0 m)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (hval0 : vs0.values[2 * v.toNat]?.getD 0#8 = 0#8)
    (hval_nl0 : vs0.values[2 * v.toNat + 1]?.getD 0#8 = 0#8)
    (hhi0 : 2048 ≤ h0.scratch_cap.toNat →
      (vs0.scratch_buf[bveHeapIdx h0]?.getD 0#32).toNat ≤ h0.cur_vars.toNat)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat)
    (hpl_toNat : (v <<< (1 : Nat)).toNat = 2 * v.toNat)
    (hnl_toNat : ((v <<< (1 : Nat)) ||| 1#32).toNat = 2 * v.toNat + 1)
    (huse_eq : use_m8 = BitVec.ule 16384#64 h0.scratch_cap)
    (hk : ∀ (cv2 : BitVec 64) (pl nl np nn : BitVec 32) (h2 : FullHdr) (vs2 : ArrVals)
        (m2 : Mem 64),
      cv2 = h0.cur_vars <<< (1 : Nat) → pl.toNat = 2 * v.toNat → nl.toNat = 2 * v.toNat + 1 →
      (if use_m8 then 16384 ≤ h0.scratch_cap.toNat else h0.scratch_cap.toNat < 16384) →
      bveHeapIdx h0 = (if use_m8 then 4133 else 1059) →
      ElimVarInv F F0 F_cur hp h0 vs0 R h2 vs2 m2 →
      h2.arena_len = h0.arena_len → h2.cur_vars = h0.cur_vars → h2.scratch_cap = h0.scratch_cap →
      (vs2.scratch_buf[bveHeapIdx h2]?.getD 0#32).toNat ≤ h2.cur_vars.toNat →
      ((np = 0xFFFFFFFF#32) ∨
        (np.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat ∧
         ∀ i < np.toNat, BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
           (2 * v.toNat) (vs2.scratch_buf[i]?.getD 0#32))) →
      ((nn = 0xFFFFFFFF#32) ∨
        (nn.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat ∧
         ∀ j < nn.toNat, BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
           (2 * v.toNat + 1) (vs2.scratch_buf[(if use_m8 then (2001#32 : BitVec 32)
             else 512#32).toNat + j]?.getD 0#32))) →
      wp Γ Q X (kPost h0.scratch_buf h0.values h0.tmp_lits h0.watch_vec cv2
        h0.arena_cap h0.wcap pl nl np nn) m2) :
    wp Γ Q X (evCollectExpr hp v (if use_m8 then 2001#32 else 512#32)
      (if use_m8 then 2001#32 else 512#32) kPost) m := by
  dsimp only [evCollectExpr, evLd64]
  have hm0 := ev_sep_lr4.mpr hs0.mem
  have huse_bounds := ev_use_m8_bounds huse_eq
  have hbhi0 := ev_bveHeapIdx_m8 huse_bounds
  refine ev_ld_hdr (by decide) h0.slice_scratch_buf hm0 <|
    ev_ld_hdr (by decide) h0.slice_values hm0 <| ev_ld_hdr (by decide) h0.slice_tmp_lits hm0 <|
    ev_ld_hdr (by decide) h0.slice_watch_vec hm0 <| ev_ld_hdr (by decide) h0.slice_cur_vars hm0 <|
    head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := h0.cur_vars) (c := 1) rfl (by decide) <|
    ev_ld_hdr (by decide) h0.slice_arena_cap hm0 <| ev_ld_hdr (by decide) h0.slice_wcap hm0 <|
    head_wp_shl_imm (va := v) (c := 1) rfl (by decide) <|
    head_wp_or (va := v <<< (1 : Nat)) (vb := 1#32) rfl rfl ?_
  refine elimVar_call_collect hF hCol hs0 (out_off := 0) (hpl_toNat.symm ▸ ev_2v_lt hv0)
    (by rw [Nat.mul_zero, BitVec.add_zero])
    (by rw [Nat.zero_add]; exact ev_m8_cap_le hscap_ge huse_bounds (Nat.le_refl _))
    (fun _ => by rw [hbhi0]; cases use_m8 <;> decide)
    (by rw [hpl_toNat]; exact hval0) hhi0 ?_
  intro np h1 vs1 m1 hs1 hcfg1 hal1 hcv1 hsc1 hval1 _ hhi1 hnp_post har1
  have hscr_p1 : h1.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg1
  have hbhi1 : bveHeapIdx h1 = bveHeapIdx h0 := ev_bveHeapIdx_congr hsc1
  have hneg_ptr :
      h0.scratch_buf + (if use_m8 then (2001#32 : BitVec 32) else 512#32).setWidth 64 * 4#64 =
      h1.scratch_buf + BitVec.ofNat 64
        (4 * (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat) :=
    hscr_p1.symm ▸ congrArg (h0.scratch_buf + ·) (by cases use_m8 <;> decide)
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    elimVar_call_collect hF hCol hs1
      (out_off := (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat)
      (by rw [hcv1, hnl_toNat]; exact ev_2v1_lt hv0) hneg_ptr
      (by rw [hsc1]; exact ev_m8_neg_cap_le hscap_ge huse_bounds (Nat.le_refl _))
      (fun _ => by rw [hbhi1, hbhi0]; cases use_m8 <;> decide)
      (by rw [hnl_toNat, hval1]; exact hval_nl0)
      (fun h => hhi1 (by rw [← hsc1]; exact h)) ?_
  intro nn h2 vs2 m2 hs2 _ hal2 hcv2 hsc2 _ hpres2 hhi2 hnn_post har2
  have hnp_post2 : (np = 0xFFFFFFFF#32) ∨
      (np.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat ∧
       ∀ i < np.toNat, BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
         (2 * v.toNat) (vs2.scratch_buf[i]?.getD 0#32)) := by
    rcases hnp_post with hff | ⟨hle, hent⟩
    · exact Or.inl hff
    · refine Or.inr ⟨hle, fun i hi => ?_⟩
      have hp_eq := hpres2 i
        (hsc1.symm ▸ Nat.lt_of_lt_of_le hi (ev_m8_cap_le hscap_ge huse_bounds hle))
        (Or.inl (Nat.lt_of_lt_of_le hi hle))
        (fun _ => Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (hbhi1.symm ▸ ev_m8_hi_le hbhi0 hle)))
      have h1i := hent i hi; rw [Nat.zero_add, hpl_toNat] at h1i; rw [hp_eq, har2, har1]; exact h1i
  have hnn_post2 : (nn = 0xFFFFFFFF#32) ∨
      (nn.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat ∧
       ∀ j < nn.toNat, BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
         (2 * v.toNat + 1) (vs2.scratch_buf[(if use_m8 then (2001#32 : BitVec 32)
           else 512#32).toNat + j]?.getD 0#32)) := by
    rcases hnn_post with hff | ⟨hle, hent⟩
    · exact Or.inl hff
    · refine Or.inr ⟨hle, fun j hj => ?_⟩
      have h1j := hent j hj; rw [hal1, hcv1, hnl_toNat] at h1j; rw [har2]; exact h1j
  exact hk _ _ _ np nn h2 vs2 m2 rfl hpl_toNat hnl_toNat huse_bounds hbhi0 hs2
    (hal2.trans hal1) (hcv2.trans hcv1) (hsc2.trans hsc1)
    (hhi2 (by rw [hsc1]; exact hscap_ge)) hnp_post2 hnn_post2

private theorem ev_ext_need_wp {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {v neg_off np nn : BitVec 32}
    {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost} {kAfter : Bool → Bool → Expr Val Cont [i64]}
    (hNeed : Γ.Has "kissat_bve_extend_need" bveExtendNeedSpec)
    (hs2 : ElimVarInv F F0 F_cur hp h0 vs0 R h2 vs2 m2)
    (hal20 : h2.arena_len = h0.arena_len) (hcv20 : h2.cur_vars = h0.cur_vars)
    (hsc20 : h2.scratch_cap = h0.scratch_cap)
    (hnp_bd : np.toNat ≤ h0.scratch_cap.toNat)
    (hnn_bd : neg_off.toNat + nn.toNat ≤ h0.scratch_cap.toNat)
    (hpos : ∀ i < np.toNat, BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
      (2 * v.toNat) (vs2.scratch_buf[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat, BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
      (2 * v.toNat + 1) (vs2.scratch_buf[neg_off.toNat + j]?.getD 0#32))
    (hAfter : ∀ (push_pos ext_ok : Bool), wp Γ Q X (kAfter push_pos ext_ok) m2) :
    wp Γ Q X (evExtNeedExpr hp neg_off np nn kAfter) m2 := by
  dsimp only [evExtNeedExpr, evLd64]
  have hm2 := ev_sep_lr4.mpr hs2.mem
  refine head_wp_cmp_ule rfl rfl <| ev_join1_eq (fun _ => ?_) (fun _ hJen => ?_)
  · exact ev_join1_eq (fun ext_ok => hAfter _ ext_ok) fun _ hJek =>
      ev_ld_hdr (by decide) h2.slice_extend_len hm2 <|
      ev_ld_hdr (by decide) h2.slice_extend_cap hm2 <|
      ev_jnz_ule rfl rfl (fun _ =>
        ev_ld_hdr (by decide) h2.slice_extend_cap hm2 <|
        ev_ld_hdr (by decide) h2.slice_extend_len hm2 <|
        head_wp_sub rfl rfl <| ev_jnz_ule rfl rfl
          (fun _ => head_wp_jump rfl rfl (hJek true)) (fun _ => head_wp_jump rfl rfl (hJek false)))
        (fun _ => head_wp_jump rfl rfl (hJek false))
  · refine ev_join0_eq (ev_join1_eq (fun x => head_wp_jump rfl rfl (hJen x)) fun _ hJen2 =>
        ev_jnz_ugt rfl rfl (fun _ => head_wp_jump rfl rfl (hJen2 1#64)) fun _ =>
          ev_jnz_ugt rfl rfl (fun _ => head_wp_jump rfl rfl (hJen2 1#64)) fun _ =>
            head_wp_jump rfl rfl (hJen2 0#64)) fun _ hJen1 =>
      ev_jnz_eq rfl rfl (fun _ => head_wp_jump rfl rfl hJen1) fun _ =>
      ev_jnz_eq rfl rfl (fun _ => head_wp_jump rfl rfl hJen1) fun _ =>
      ev_join1_eq (fun x => head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJen _)) fun _ hJen3 =>
      head_wp_jnz rfl (fun _ => ?_) (fun _ => ?_)
    · exact elimVar_call_extend_need hNeed hs2
        (by change 0 + np.toNat ≤ h2.scratch_cap.toNat; rw [Nat.zero_add, hsc20]; exact hnp_bd)
        (fun i hi => by
          change BveWeakItemOk h2.cur_vars.toNat h2.arena_len.toNat vs2.arena
            (vs2.scratch_buf[0 + i]?.getD 0#32)
          rw [Nat.zero_add, hcv20, hal20]; exact bveWeakItemOk_of_entry (hpos i hi))
        fun r => head_wp_jump rfl rfl (hJen3 r)
    · exact elimVar_call_extend_need hNeed hs2 (by rw [hsc20]; exact hnn_bd)
        (fun j hj => by rw [hcv20, hal20]; exact bveWeakItemOk_of_entry (hneg j hj))
        fun r => head_wp_jump rfl rfl (hJen3 r)

private theorem ev_dispatch_wp {Γ : Env} {F : ElimExtraFrame}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {v np nn : BitVec 32}
    {use_m8 : Bool} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    {kPure : Expr Val Cont [i64]} {kAfter : Bool → Bool → Expr Val Cont [i64]}
    (hNeed : Γ.Has "kissat_bve_extend_need" bveExtendNeedSpec)
    (hs2 : ElimVarInv F F0 F_cur hp h0 vs0 R h2 vs2 m2)
    (hal20 : h2.arena_len = h0.arena_len) (hcv20 : h2.cur_vars = h0.cur_vars)
    (hsc20 : h2.scratch_cap = h0.scratch_cap) (hscap_ge : 2048 ≤ h0.scratch_cap.toNat)
    (huse_bounds : if use_m8 then 16384 ≤ h0.scratch_cap.toNat else h0.scratch_cap.toNat < 16384)
    (hhi2' : (vs2.scratch_buf[bveHeapIdx h2]?.getD 0#32).toNat ≤ h2.cur_vars.toNat)
    (hnp_post2 : (np = 0xFFFFFFFF#32) ∨
      (np.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat ∧
       ∀ i < np.toNat, BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
         (2 * v.toNat) (vs2.scratch_buf[i]?.getD 0#32)))
    (hnn_post2 : (nn = 0xFFFFFFFF#32) ∨
      (nn.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat ∧
       ∀ j < nn.toNat, BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
         (2 * v.toNat + 1) (vs2.scratch_buf[(if use_m8 then (2001#32 : BitVec 32)
           else 512#32).toNat + j]?.getD 0#32)))
    (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q) (hPure : wp Γ Q X kPure m2)
    (hAfter : np ≠ 0xFFFFFFFF#32 → nn ≠ 0xFFFFFFFF#32 →
      ∀ (push_pos ext_ok : Bool), wp Γ Q X (kAfter push_pos ext_ok) m2) :
    wp Γ Q X (evDispatchExpr hp (if use_m8 then 2001#32 else 512#32) np nn kPure kAfter) m2 := by
  dsimp only [evDispatchExpr]
  have hret1 : wp Γ Q X (.ret (.imm 1#64, ())) m2 :=
    head_wp_ret rfl <| ev_finish_hhi hQ hs2 (fun _ => hhi2') 1#64 (Or.inl rfl)
      (fun hc => by cases hc)
  refine ev_join0_eq hPure fun _ hJpure =>
    ev_join0_eq ?_ (fun _ hJ1 => ev_jnz_eq rfl rfl
      (fun _ => ev_jnz_eq rfl rfl (fun _ => head_wp_jump rfl rfl hJpure)
        (fun _ => head_wp_jump rfl rfl hJ1)) (fun _ => head_wp_jump rfl rfl hJ1))
  refine ev_join0_eq ?_ fun _ hJrest => ev_jnz_eq rfl rfl
    (fun _ => ev_jnz_eq rfl rfl (fun _ => head_wp_jump rfl rfl hJpure)
      (fun _ => head_wp_jump rfl rfl hJrest)) (fun _ => head_wp_jump rfl rfl hJrest)
  refine ev_jnz_eq (va := np) (vb := 0xFFFFFFFF#32) rfl rfl (fun _ => hret1) fun hnp_ne =>
    ev_jnz_eq (va := nn) (vb := 0xFFFFFFFF#32) rfl rfl (fun _ => hret1) fun hnn_ne => ?_
  have hnp_ok := hnp_post2.resolve_left hnp_ne; have hnn_ok := hnn_post2.resolve_left hnn_ne
  exact ev_join0_eq
    (ev_ext_need_wp hNeed hs2 hal20 hcv20 hsc20
      (ev_m8_cap_le hscap_ge huse_bounds hnp_ok.1)
      (ev_m8_neg_cap_le hscap_ge huse_bounds hnn_ok.1)
      hnp_ok.2 hnn_ok.2 (hAfter hnp_ne hnn_ne))
    fun _ hJ2k => ev_jnz_ugt rfl rfl
      (fun _ => ev_jnz_ugt rfl rfl
        (fun _ => head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
          head_wp_add rfl rfl <| ev_jnz_ugt rfl rfl (fun _ => hret1)
            (fun _ => head_wp_jump rfl rfl hJ2k)) (fun _ => head_wp_jump rfl rfl hJ2k))
      (fun _ => head_wp_jump rfl rfl hJ2k)

/-! ## 4. Main Framed & Canonical WP Theorems -/

private theorem ev_body_eq (hp : BitVec 64) (v : BitVec 32) :
    @kissat_eliminate_variable_body Val Cont (hp, v, ()) =
      evEntryExpr hp fun sc um occ neg pm nm gf rg r_off =>
      evCollectExpr hp v occ neg fun scr vals tmp wvec cv2 acap wcap pl nl np nn =>
      evDispatchExpr hp neg np nn
        (evPureFastExpr (hp, v, ()) wvec vals scr pl nl nn)
        fun push_pos ext_ok =>
          evPureWeakenExpr (hp, v, ()) pl nl neg np nn ext_ok
            (.let_ ⟨.zext 32 64, (.var np, ())⟩ fun z1 =>
             .let_ ⟨.zext 32 64, (.var nn, ())⟩ fun z2 =>
             .let_ ⟨.add i64, (.var z1.1, .var z2.1, ())⟩ fun s1 =>
             evLd64 hp 1008#64 fun eb =>
             .let_ ⟨.add i64, (.var s1.1, .var eb, ())⟩ fun lim =>
             .group (sig := [[i64, i64, i64, .bool]]) (fun _ => Blocks.cons
               (evTailExpr (hp, v, ()) acap wcap r_off pl nl np nn neg push_pos ext_ok)
               Blocks.nil) fun Jt =>
             evGatesAndResExpr (hp, v, ()) sc scr vals tmp pl nl neg pm nm gf rg np nn
               r_off cv2 lim.1 um Jt.1) := ev_eq_let fun _ => rfl

/-- Framing-parametric WP soundness theorem for `kissat_eliminate_variable`. -/
private theorem kissat_eliminate_variable_wp_framed {Γ : Env} {F : ElimExtraFrame}
    (hF : ElimFrameOk F)
    (hCol : Γ.Has "kissat_bve_collect_occurrences" bveCollectOccurrencesSpec)
    (hRem : Γ.Has "kissat_remove_binary_watch" (removeBinaryWatchSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hNeed : Γ.Has "kissat_bve_extend_need" bveExtendNeedSpec)
    (hWU : Γ.Has "kissat_bve_weaken_unit" (bveWeakenUnitSpecWith F))
    (hWC : Γ.Has "kissat_bve_weaken_clauses" (bveWeakenClausesSpecWith F))
    (hFGD : Γ.Has "kissat_find_gates_dir" (findGatesDirSpecWith F))
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hDef : Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith F))
    (hCom : Γ.Has "kissat_bve_commit_resolvents" (bveCommitResolventsSpecWith F)) :
    ∀ a m Q X, eliminateVariableSpecWith F a m Q X →
      Func.wp Γ kissat_eliminate_variable_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h0, F0, F_cur, vs0, R, hsp⟩
  have hb0 := hsp.1; have hcap0 := hsp.2.1; have hlen0 := hsp.2.2.1
  have hw0 := hsp.2.2.2.1; have hlm0 := hsp.2.2.2.2.1; have htmk0 := hsp.2.2.2.2.2.1
  have hnd0 := hsp.2.2.2.2.2.2.1; have hl00 := hsp.2.2.2.2.2.2.2.1
  have hd0 := hsp.2.2.2.2.2.2.2.2.1; have hv0 := hsp.2.2.2.2.2.2.2.2.2.1
  have hval0 := hsp.2.2.2.2.2.2.2.2.2.2.1; have hhi0 := hsp.2.2.2.2.2.2.2.2.2.2.2.1
  have hm0 := hsp.2.2.2.2.2.2.2.2.2.2.2.2.1; have hQ := hsp.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs0 : ElimVarInv F F0 F_cur hp h0 vs0 R h0 vs0 m :=
    ⟨ElimVarFrame.refl hcap0.extend_len_le hcap0.tmp_len_le hl00,
     hb0, hcap0, hlen0, hw0, hlm0, htmk0, hnd0, fun _ h => h, hd0, rfl, hm0⟩
  have hpl_toNat : (v <<< (1 : Nat)).toNat = 2 * v.toNat := by
    have h2v : 2 * v.toNat < 2 ^ 32 := Nat.lt_trans
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hv0 hb0.cur_vars_le) (by decide))
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hb0.max_vars_lt (by decide)) (by decide))
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h2v]
  have hnl_toNat : ((v <<< (1 : Nat)) ||| 1#32).toNat = 2 * v.toNat + 1 := by
    rw [BitVec.toNat_or, hpl_toNat, show (1#32 : BitVec 32).toNat = 1 from rfl]
    have h := (Nat.two_pow_add_eq_or_of_lt (i := 1) (by decide : 1 < 2 ^ 1) v.toNat).symm
    rw [Nat.pow_one] at h; exact h
  have hval_nl0 : vs0.values[2 * v.toNat + 1]?.getD 0#8 = 0#8 := by
    have hdom := hw0.vals_domain (2 * v.toNat + 1) (ev_2v1_lt hv0)
    have h1 := hw0.vals_neg_iff (2 * v.toNat) (ev_2v_lt hv0)
    have h2 := hw0.vals_neg_iff (2 * v.toNat + 1) (ev_2v1_lt hv0)
    have h2x : (2 * v.toNat + 1) ^^^ 1 = 2 * v.toNat := by
      rw [← nat_two_mul_xor1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [nat_two_mul_xor1] at h1; rw [h2x] at h2
    rcases hdom with h0v | h1v | hfv
    · exact h0v
    · have := h1.mpr h1v; rw [hval0] at this; cases this
    · have := h2.mp hfv; rw [hval0] at this; cases this
  refine ev_func_wp (ev_body_eq hp v) <| ev_entry_wp (ev_sep_lr4.mpr hm0)
    (fun _ => ev_finish_hhi hQ hs0 hhi0 1#64 (Or.inl rfl) (fun h => by cases h)) fun hscap_ge => ?_
  let use_m8 := BitVec.ule 16384#64 h0.scratch_cap
  let neg_off : BitVec 32 := if use_m8 then 2001#32 else 512#32
  let r_off : BitVec 64 := if use_m8 then (4192#32).setWidth 64 else 1088#64
  refine ev_collect_wp hF hCol hs0 hv0 hval0 hval_nl0 hhi0 hscap_ge hpl_toNat hnl_toNat rfl ?_
  intro cv2 pl nl np nn h2 vs2 m2 hcv2_eq hpl_eq hnl_eq huse_bounds hbhi0
    hs2 hal20 hcv20 hsc20 hhi2' hnp_post2 hnn_post2
  subst hcv2_eq
  have hpl_lt := hpl_eq.symm ▸ ev_2v_lt hv0; have hnl_lt := hnl_eq.symm ▸ ev_2v1_lt hv0
  refine ev_dispatch_wp (v := v) hNeed hs2 hal20 hcv20 hsc20
    hscap_ge huse_bounds hhi2' hnp_post2 hnn_post2 hQ ?_ ?_
  · have hwv_p2 : h2.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hs2.frame.cfg
    have hval_p2 : h2.values = h0.values := congrArg FullHdrCfg.values hs2.frame.cfg
    have hscr_p2 : h2.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hs2.frame.cfg
    rw [← hwv_p2, ← hval_p2, ← hscr_p2]
    have hs2_self : ElimVarInv F F0 F_cur hp h2 vs2 R h2 vs2 m2 :=
      ⟨ElimVarFrame.refl hs2.cap.extend_len_le hs2.cap.tmp_len_le hs2.frame.cur_level_zero,
       hs2.bounds, hs2.cap, hs2.lens, hs2.wit, hs2.lm, hs2.tmk, hs2.nodup,
       fun _ h => h, hs2.dense, rfl, hs2.mem⟩
    exact elimVar_pure_fast_wp hF hRem hDeact hDec hPush hs2_self
      (by rw [hsc20]; exact hscap_ge) hhi2' (by rw [hcv20]; exact hv0)
      (by rw [hcv20]; exact hpl_lt) (by rw [hcv20]; exact hnl_lt)
      fun r h' vs' m' hfr' hb' hl' hw' hlm' htmk' hnd' hhi' hrm' hrdom huns hgu23' hm' =>
        hQ r h' vs' m' (hs2.frame.trans hfr') hb' hl' hw' hlm' htmk' hnd' hhi'
          (fun cr hcr => hrm' cr (hs2.refs_mono cr hcr)) hrdom huns (hgu23'.trans hs2.gu23) hm'
  · intro hnp_ne hnn_ne _push_pos ext_ok
    have hnp_ok := hnp_post2.resolve_left hnp_ne; have hnn_ok := hnn_post2.resolve_left hnn_ne
    have hnp_bd := ev_m8_cap_le hscap_ge huse_bounds hnp_ok.1
    have hnn_bd := ev_m8_neg_cap_le hscap_ge huse_bounds hnn_ok.1
    have hnp_hi := ev_m8_hi_le hbhi0 hnp_ok.1; have hnn_hi := ev_m8_neg_hi_le hbhi0 hnn_ok.1
    refine ev_pure_weaken_wp hF hWU hDeact hs2 hal20 hcv20 hsc20 hscap_ge hhi2' hv0
      hpl_lt hnl_lt hnp_bd hnn_bd hnp_hi hnn_hi
      (fun i hi => bveWeakItemOk_of_entry (hnp_ok.2 i hi))
      (fun j hj => bveWeakItemOk_of_entry (hnn_ok.2 j hj)) hQ ?_
    dsimp only [evLd64]
    refine head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
      head_wp_add rfl rfl <| ev_ld_hdr (by decide) h2.slice_elim_bound (ev_sep_lr4.mpr hs2.mem) <|
      head_wp_add rfl rfl <|
      wp_join_state (ts := [i64, i64, i64, .bool])
        (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × FullHdr × ArrVals)
        (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
        (EvPreTailInv F F0 F_cur hp h0 vs0 vs2 R neg_off np nn r_off) ?_ ?_
    · intro _ sT mT hT; rw [Blocks.get_here]
      have hsT := hT.1; have hrefsT := hT.2.1; have hcvT := hT.2.2.2.1; have hscT := hT.2.2.2.2.1
      have hpsT := hT.2.2.2.2.2.1; have hnsT := hT.2.2.2.2.2.2.1
      have hhiT := hT.2.2.2.2.2.2.2.1; have hr_lo := hT.2.2.2.2.2.2.2.2.1
      have hr_hi := hT.2.2.2.2.2.2.2.2.2.1; have hresT := hT.2.2.2.2.2.2.2.2.2.2
      exact elimVar_tail_wp (ext_ok := ext_ok) hF hDef hWC hWU hDeact hCom hsT
        (hscT.symm ▸ Nat.le_trans (by decide : 1060 ≤ 2048) hscap_ge) hhiT hv0 hpl_lt hnl_lt
        (by rw [hscT]; exact hnp_bd) (by rw [hscT]; exact hnn_bd)
        (by rw [ev_bveHeapIdx_congr hscT]; exact hnp_hi)
        (by rw [ev_bveHeapIdx_congr hscT]; exact hnn_hi)
        (fun i hi => by
          rw [hcvT, hpsT i hi]
          exact bveWeakItemOk_congr_refs (bveWeakItemOk_of_entry (hnp_ok.2 i hi)) hrefsT)
        (fun j hj => by
          rw [hcvT, hnsT j hj]
          exact bveWeakItemOk_congr_refs (bveWeakItemOk_of_entry (hnn_ok.2 j hj)) hrefsT)
        hr_lo (by rw [hscT]; exact hr_hi) (by rw [hcvT]; exact hresT) hQ
    · intro _ hJtail
      exact ev_gates_and_res_wp hF hDec hPush hFGD hGP hAsn hs2 hal20 hcv20 hsc20 hscap_ge
        huse_bounds hhi2' hv0 hpl_eq hnl_eq hnp_ok.1 hnn_ok.1 hnp_ok.2 hnn_ok.2 hQ
        fun rp r_cnt w_est fit hT vsT mT hsT hrefsT halT hcvT hscT hpsT hnsT hhiT hr_lo hr_hi
            hresT => hJtail (rp, r_cnt, w_est, fit, hT, vsT) mT
          ⟨hsT, hrefsT, halT, hcvT, hscT, hpsT, hnsT, hhiT, hr_lo, hr_hi, hresT⟩

/-- Canonical `Spec.Eliminate.eliminateVariableSpec` soundness theorem for
`kissat_eliminate_variable`. -/
public theorem kissat_eliminate_variable_wp {Γ : Env}
    (hCol : Γ.Has "kissat_bve_collect_occurrences" bveCollectOccurrencesSpec)
    (hRem : Γ.Has "kissat_remove_binary_watch" removeBinaryWatchSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (hDeact : Γ.Has "kissat_deactivate_variable" Spec.Backtrack.kissatDeactivateVariableSpec)
    (hNeed : Γ.Has "kissat_bve_extend_need" bveExtendNeedSpec)
    (hWU : Γ.Has "kissat_bve_weaken_unit" bveWeakenUnitSpec)
    (hWC : Γ.Has "kissat_bve_weaken_clauses" bveWeakenClausesSpec)
    (hFGD : Γ.Has "kissat_find_gates_dir" findGatesDirSpec)
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" Spec.Backtrack.assignAtLevelSpec)
    (hDef : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hCom : Γ.Has "kissat_bve_commit_resolvents" bveCommitResolventsSpec) :
    ∀ a m Q X, eliminateVariableSpec a m Q X →
      Func.wp Γ kissat_eliminate_variable_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h0, F0, F_cur, vs0, R, hsp⟩
  refine kissat_eliminate_variable_wp_framed elimEmpFrame_ok hCol hRem
    (decClauseCountSpecWith_emp_of_spec hDec) (elimHeapPushSpecWith_emp_of_spec hPush)
    (deactivateVariableSpecWith_emp_of_spec hDeact) hNeed
    (bveWeakenUnitSpecWith_emp_of_spec hWU) (bveWeakenClausesSpecWith_emp_of_spec hWC)
    (findGatesDirSpecWith_emp_of_spec hFGD) hGP (assignAtLevelSpecWith_emp_of_spec hAsn)
    hDef (bveCommitResolventsSpecWith_emp_of_spec hCom) (hp, v, ()) m Q X ?_
  exact ⟨h0, F0, F_cur, vs0, R, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1,
    hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1,
    hsp.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.1,
    (by simpa only [elimEmpFrame, sep_emp] using hsp.2.2.2.2.2.2.2.2.2.2.2.2.1),
    fun r h' vs' m' hfr hb hl hw hlm htmk hnd hhi hrefs hr huns hgu23 hm' =>
      hsp.2.2.2.2.2.2.2.2.2.2.2.2.2 r h' vs' m' hfr hb hl hw hlm htmk hnd hhi hrefs hr huns hgu23
        (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
