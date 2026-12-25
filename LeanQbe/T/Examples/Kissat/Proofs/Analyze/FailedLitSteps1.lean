/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.FailedLitSeed
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# Head-Step Helpers for `kissat_analyze_failed_literal` — Part 1 (`FailedLitSteps1.lean`)

Provides:
- `FlLoopInv`, `FlRsnPost`: shared loop/reason postcondition predicates.
- `flFindLitExpr` & `fl_find_lit_wp` (marked trail literal scan).
- `flRsnBinExpr` & `fl_rsn_bin_wp` (binary reason resolution step).
- `flRsnLargeExpr` & `fl_rsn_large_wp` (large-clause reason resolution loop).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze

/-! ## 1. Shared Loop / Reason Predicates & Push Step Helper -/

/-- Shared main-loop / exit-join invariant for `kissat_analyze_failed_literal`. -/
@[expose] public def FlLoopInv (F_cur : List (List Nat)) (cut : Nat) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop)
    (unres ucnt : BitVec 64) (done : Bool) (t : BitVec 64) (err : Bool) (m1 : Mem 64) : Prop :=
  ∃ h1 vs1, FailedStateOk h h1 vs vs1 cut ∧
    t.toNat ≤ h.trail_end.toNat ∧ ucnt.toNat ≤ h.cur_vars.toNat ∧
    (∀ k < ucnt.toNat, (vs1.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs1.tmp_lits[k]?.getD 0#32).toNat])) ∧
    (!err → !done → unres.toNat = (flIdxs vs1.mark vs.trail t.toNat).length ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (flLits vs1.mark vs.trail t.toNat))) ∧
    (FlFocusMem hp h h1 ext vs1 ⋆ F hp h1 ⋆ R) m1

/-- Shared reason-branch join predicate (`Jrsn`) for binary and large-clause reason resolution. -/
@[expose] public def FlRsnPost (F_cur : List (List Nat)) (cut t' : Nat) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (tmp1 : List (BitVec 32))
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop)
    (u' : BitVec 64) (dn' er' : Bool) (m3 : Mem 64) : Prop :=
  ∃ h3 vs3, FailedStateOk h h3 vs vs3 cut ∧ vs3.tmp_lits = tmp1 ∧
    (!er' → !dn' → u'.toNat = (flIdxs vs3.mark vs.trail t').length + 1 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (flLits vs3.mark vs.trail t'))) ∧
    (FlFocusMem hp h h3 ext vs3 ⋆ F hp h3 ⋆ R) m3

private def FlRsnTail (hp : BitVec 64) (h h1 : FullHdr) (ext : List (BitVec 64))
    (vs1 : ArrVals) (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆ (array (t := i8) h.values vs1.values ⋆
    (array (t := i32) h.reason vs1.reason ⋆ (array (t := i32) h.trail vs1.trail ⋆
    (array (t := i32) h.tmp_lits vs1.tmp_lits ⋆ (array (t := i32) h.frame_dec vs1.frame_dec ⋆
    (ArrSet h failedLitRestTags vs1 ⋆ (F hp h1 ⋆ R)))))))

private def FlRsnMem (hp : BitVec 64) (h h1 : FullHdr) (ext : List (BitVec 64))
    (vs1 : ArrVals) (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Eq (h1.At hp) ⋆ (array (t := i8) h.mark vs1.mark ⋆ (array (t := i32) h.level vs1.level ⋆
    (array (t := i32) h.arena vs1.arena ⋆ (array (t := i32) h.work_stk1 vs1.work_stk1 ⋆
    FlRsnTail hp h h1 ext vs1 F R))))

private theorem sep_pull2 {X Y Z T : Mem 64 → Prop} :
    X ⋆ (Y ⋆ (Z ⋆ T)) = Z ⋆ (X ⋆ (Y ⋆ T)) := by rw [sep_comm_l Y Z, sep_comm_l X Z]
private theorem sep_pull3 {A B C X T : Mem 64 → Prop} :
    A ⋆ (B ⋆ (C ⋆ (X ⋆ T))) = X ⋆ (A ⋆ (B ⋆ (C ⋆ T))) := by
  rw [sep_comm_l C X, sep_comm_l B X, sep_comm_l A X]
private theorem sep_pull4 {A B C D X T : Mem 64 → Prop} :
    A ⋆ (B ⋆ (C ⋆ (D ⋆ (X ⋆ T)))) = X ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ T)))) := by
  rw [sep_comm_l D X, sep_comm_l C X, sep_comm_l B X, sep_comm_l A X]
private theorem sep_f1 {A B T : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ T)) m) :
    (B ⋆ (A ⋆ T)) m := sep_comm_l A B T ▸ h
private theorem sep_f2 {A B C T : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ T))) m) :
    (C ⋆ (A ⋆ (B ⋆ T))) m := sep_pull2 ▸ h
private theorem sep_f3 {A B C D T : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ T)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ T)))) m := sep_pull3 ▸ h
private theorem sep_f4 {A B C D E T : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ T))))) m) : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ T))))) m := sep_pull4 ▸ h
private theorem sep_u4 {A B C D E T : Mem 64 → Prop} {m : Mem 64}
    (h : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ T))))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ T))))) m :=
  sep_pull4.symm ▸ h

private theorem flRsnMem_eq {hp : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)}
    {vs1 : ArrVals} {F : BitVec 64 → FullHdr → Mem 64 → Prop} {R : Mem 64 → Prop} :
    (FlFocusMem hp h h1 ext vs1 ⋆ F hp h1 ⋆ R) = FlRsnMem hp h h1 ext vs1 F R := by
  dsimp only [FlFocusMem, FlRsnMem, FlRsnTail]; simp only [sep_assoc]
  rw [sep_pull2 (Z := array (t := i8) h.mark vs1.mark),
    sep_pull2 (Z := array (t := i32) h.level vs1.level),
    sep_pull4 (X := array (t := i32) h.arena vs1.arena),
    sep_pull2 (Z := array (t := i32) h.arena vs1.arena),
    sep_pull4 (X := array (t := i32) h.work_stk1 vs1.work_stk1),
    sep_pull2 (Z := array (t := i32) h.work_stk1 vs1.work_stk1)]

private theorem flFindMem_ex {hp : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)}
    {vs1 : ArrVals} {F : BitVec 64 → FullHdr → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlFocusMem hp h h1 ext vs1 ⋆ F hp h1 ⋆ R) m) :
    ∃ Rf : Mem 64 → Prop, (array (t := i32) h.trail vs1.trail ⋆
      (array (t := i8) h.mark vs1.mark ⋆ Rf)) m := by
  dsimp only [FlFocusMem] at hm; simp only [sep_assoc] at hm
  rw [sep_pull3 (X := array (t := i8) h.mark vs1.mark),
    sep_pull2 (Z := array (t := i32) h.trail vs1.trail),
    sep_pull4 (X := array (t := i32) h.trail vs1.trail)] at hm
  exact ⟨_, hm⟩

private theorem fl_z64 (v : BitVec 32) : (v.setWidth 64).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

private theorem fl_mul4_eq (a : BitVec 64) : a * 4#64 = BitVec.ofNat 64 (4 * a.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])

private theorem fl_sub1_toNat {a : BitVec 64} (h : 0 < a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ a.toNat from h))]
  rfl

private theorem bv32_shr1_toNat (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem bv64_add3_toNat {a : BitVec 64} (h : a.toNat + 3 < 2 ^ 64) :
    (a + 3#64).toNat = a.toNat + 3 := by
  rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt h]

private theorem bv64_add3_zext_toNat {a b : BitVec 32} (h : a.toNat + 3 + b.toNat < 2 ^ 64) :
    (a.setWidth 64 + 3#64 + b.setWidth 64).toNat = a.toNat + 3 + b.toNat := by
  have h1 : (a.setWidth 64 + 3#64).toNat = a.toNat + 3 := by
    rw [bv64_add3_toNat (by rw [fl_z64]; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h), fl_z64]
  rw [BitVec.toNat_add, h1, fl_z64, Nat.mod_eq_of_lt h]

private theorem fl_bv32_zext64_eq1 (v : BitVec 32) :
    BitVec.setWidth 64 v = BitVec.ofNat 64 (1 * v.toNat) :=
  BitVec.eq_of_toNat_eq <| by
    rw [fl_z64, Nat.one_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

private theorem fl_bytes_at_slice {hp : BitVec 64} {a b c : List UInt8} {off : Nat}
    {val : BitVec 64} (ha : a.length = off) (hb : b = Int.toBytes 8 val.toInt)
    (hc : c.length = 1152 - (off + 8)) (hoff : off + 8 ≤ 1152) :
    Eq ((a ++ b ++ c).At hp) = (cell64 (hp + BitVec.ofNat 64 off) val ⋆
      (Eq (a.At hp) ⋆ Eq (c.At (hp + BitVec.ofNat 64 (off + 8))))) := by
  have h2 : b.length = 8 := hb ▸ Int.toBytes_length _ _
  have hfit2 : 8 + (1152 - (off + 8)) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) 8) (by decide)
  have hfit1 : off + (8 + (1152 - (off + 8))) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.le_add_right off 8) hoff)
      (Nat.add_le_add_left (Nat.sub_le _ _) 8)) (by decide)
  rw [List.append_assoc,
    Mem.At_append_sep _ _ hp (by simp only [List.length_append, ha, h2, hc]; exact hfit1),
    Mem.At_append_sep _ _ _ (by simp only [h2, hc]; exact hfit2),
    ha, h2, hb, BitVec.add_assoc, ← BitVec.ofNat_add,
    ← sep_assoc, sep_comm (Eq (a.At hp)), sep_assoc]; rfl

private theorem fl_hdr_slice {h : FullHdr} {hp : BitVec 64} {off : Nat} {val : BitVec 64}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) :
    Eq (h.At hp) = (cell64 (hp + BitVec.ofNat 64 off) val ⋆
      (Eq ((h.toBytes.take off).At hp) ⋆
       Eq ((h.toBytes.drop (off + 8)).At (hp + BitVec.ofNat 64 (off + 8))))) := by
  have hbl := FullHdr.toBytes_length h
  have hsp : h.toBytes = h.toBytes.take off ++ (h.toBytes.drop off).take 8 ++
      h.toBytes.drop (off + 8) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  change Eq (h.toBytes.At hp) = _; conv => lhs; rw [hsp]
  exact fl_bytes_at_slice
    (List.length_take_of_le (hbl.symm ▸ Nat.le_trans (Nat.le_add_right off 8) hoff))
    hslice (by rw [List.length_drop, hbl]) hoff

section StepComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
private theorem fl_zext32 {v : BitVec 32} {k : K1 rs i64}
    (hk : wp Γ Q X (k (v.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var v, ())) k) m :=
  head_wp_zext (va := v) rfl (by decide) hk
private theorem fl_add64 {a b : BitVec 64} {k : K1 rs i64} (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .var b, ())) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl hk
private theorem fl_add64_imm {a c : BitVec 64} {k : K1 rs i64} (hk : wp Γ Q X (k (a + c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .imm c, ())) k) m :=
  head_wp_add (va := a) (vb := c) rfl rfl hk
private theorem fl_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  fl_add64_imm <| wp_load_cell64 (by rw [fl_hdr_slice hoff hslice, sep_assoc] at hm; exact hm) hk
private theorem fl_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 val : BitVec 64} {k : Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) (.var val) (.var p.fst) k) m :=
  fl_add64_imm <| wp_store_cell64 (by rw [fl_hdr_slice hoff hslice, sep_assoc] at hm; exact hm)
    fun m' hm' => hk m' (by
      have hbl := FullHdr.toBytes_length h
      have hr : Eq (h'.At hp) = (cell64 (hp + BitVec.ofNat 64 off) val ⋆
          (Eq ((h.toBytes.take off).At hp) ⋆
           Eq ((h.toBytes.drop (off + 8)).At (hp + BitVec.ofNat 64 (off + 8))))) := by
        change Eq (h'.toBytes.At hp) = _; rw [← hupd]
        exact fl_bytes_at_slice
          (List.length_take_of_le (hbl.symm ▸ Nat.le_trans (Nat.le_add_right off 8) hoff))
          rfl (by rw [List.length_drop, hbl]) hoff
      rw [hr, sep_assoc]; exact hm')
private theorem fl_ld_arena {H M L T : Mem 64 → Prop} {pArena idx : BitVec 64}
    {ar : List (BitVec 32)} {k : BitVec 32 → Expr Val Cont rs} (hlt : idx.toNat < ar.length)
    (hm : (H ⋆ (M ⋆ (L ⋆ (array (t := i32) pArena ar ⋆ T)))) m)
    (hk : wp Γ Q X (k (ar[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var pArena, .var o.fst, ())) fun p =>
      .load i32 (.var p.fst) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <| fl_add64 <|
    wp_load_array (t := i32) (by decide) (congrArg (pArena + ·) (fl_mul4_eq idx))
      hlt (sep_f3 hm) hk
private theorem fl_jnz_eq {n : Nat} {a b : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : a = b → wp Γ Q X e₁ m) (hF : a ≠ b → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var a, .var b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem fl_zext_uge_false {v : BitVec 32} {cv : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (hlt : v.toNat < cv.toNat) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var v, ())) fun z =>
      .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var z.fst, .var cv, ())) fun b =>
      .jnz (.var b.fst) e₁ e₂) m :=
  fl_zext32 <| head_wp_cmp_uge (va := v.setWidth 64) (vb := cv) rfl rfl <| head_wp_jnz rfl
    (fun ht =>
      absurd (of_decide_eq_true ht) (Nat.not_le.mpr (fl_z64 v ▸ hlt)))
    (fun _ => hF)
end StepComb

private theorem fl_rsn_mark_push_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut t' : Nat}
    {hp u : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)} {vs vs1 : ArrVals}
    {R : Mem 64 → Prop} {q : BitVec 32} {m : Mem 64} {Jout : Cont [i64]}
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs) (hcl1 : h.cur_level.toNat = 1)
    (hok1 : FailedStateOk h h1 vs vs1 cut) (ht'_lt : t' < h.trail_end.toNat) (ht'_cut : t' < cut)
    (hu_eq : u.toNat = (flIdxs vs1.mark vs.trail t').length + 1)
    (hq_lt : q.toNat < 2 * h.cur_vars.toNat)
    (hq_src : ((vs.level[q.toNat / 2]?.getD 0#32).toNat = 0 ∧
        vs.values[q.toNat]?.getD 0#8 = 0xFF#8) ∨
      ∃ m_ot < t', (vs.trail[m_ot]?.getD 0#32).toNat = q.toNat ^^^ 1)
    (hm : FlRsnMem hp h h1 ext vs1 F R m)
    (hJ : ∀ h2 vs2 u2 m2, FailedStateOk h h2 vs vs2 cut → vs2.tmp_lits = vs1.tmp_lits →
      u2.toNat = (flIdxs vs2.mark vs.trail t').length + 1 →
      (∀ l ∈ flLits vs1.mark vs.trail t', l ∈ flLits vs2.mark vs.trail t') →
      ((cnfOfClauses F_cur).EntailsClause (cnfClause [q.toNat ^^^ 1]) ∨
        q.toNat ∈ flLits vs2.mark vs.trail t') →
      FlRsnMem hp h h2 ext vs2 F R m2 → Jout (u2, ()) m2) :
    let op64 (co : OpCode [i64, i64] [i64]) (a b : Arg Val i64) := Op.mk co (a, b, ())
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var (q >>> (1 : Nat)), ())) fun x1 =>
       .let_ (op64 (.mul i64) (.var x1.fst) (.imm 4)) fun x2 =>
       .let_ (op64 (.add i64) (.var h.level) (.var x2.fst)) fun x3 =>
       .load i32 (.var x3.fst) fun lv =>
       .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var lv, .imm 0, ())) fun x4 =>
       .jnz (.var x4.fst)
         (.let_ (Op.mk (.zext 32 64) (.var (q >>> (1 : Nat)), ())) fun y1 =>
          .let_ (op64 (.add i64) (.var h.mark) (.var y1.fst)) fun y2 =>
          .load i8 (.var y2.fst) fun mk =>
          .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun t0 =>
          .let_ (Op.mk (.zext 8 32) (.var mk, ())) fun zm =>
          .let_ (Op.mk (.zext 8 32) (.var t0.fst, ())) fun zt =>
          .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var zm.fst, .var zt.fst, ())) fun eqm =>
          .jnz (.var eqm.fst)
            (.let_ (Op.mk (.zext 32 64) (.var (q >>> (1 : Nat)), ())) fun d1 =>
             .let_ (op64 (.add i64) (.var h.mark) (.var d1.fst)) fun d2 =>
             .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun t1 =>
             .store (t := i8) (.var t1.fst) (.var d2.fst)
               (.group (sig := [[]]) (fun _ => .cons (fun _ =>
                   .let_ (op64 (.add i64) (.var u) (.imm 1)) fun u1 =>
                   .jump Jout (.var u1.fst, ())) .nil) fun Jp =>
                 .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m1 =>
                 .load i64 (.var m1.fst) fun lm1 =>
                 .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var lm1, .var h.cur_vars, ())) fun b2 =>
                 .jnz (.var b2.fst)
                   (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m2 =>
                    .load i64 (.var m2.fst) fun lm2 =>
                    .let_ (op64 (.mul i64) (.var lm2) (.imm 4)) fun w1 =>
                    .let_ (op64 (.add i64) (.var h.work_stk1) (.var w1.fst)) fun w2 =>
                    .store (t := i32) (.var (q >>> (1 : Nat))) (.var w2.fst)
                      (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m3 =>
                       .load i64 (.var m3.fst) fun lm3 =>
                       .let_ (op64 (.add i64) (.var lm3) (.imm 1)) fun lm4 =>
                       .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m4 =>
                       .store (t := i64) (.var lm4.fst) (.var m4.fst) (.jump Jp.fst ())))
                   (.jump Jp.fst ())))
            (.jump Jout (.var u, ())))
         (.jump Jout (.var u, ()))) m := by
  have hw0 := hpre.core; have hmv1 : h1.max_vars = h.max_vars := by rw [hok1.hdr]; rfl
  have hlvl1 : vs1.level = vs.level := by rw [hok1.vals]
  have hv_mv : q.toNat / 2 < h.max_vars.toNat :=
    Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hq_lt) hpre.lengths.cur_vars_le
  have hv_lvl : q.toNat / 2 < vs1.level.length := (hmv1 ▸ hok1.len.level_len).symm ▸ hv_mv
  have hv_mrk : q.toNat / 2 < vs1.mark.length := (hmv1 ▸ hok1.len.mark_len).symm ▸ hv_mv
  have hl_addr : h.level + (q >>> (1 : Nat)).setWidth 64 * 4#64 =
      h.level + BitVec.ofNat 64 (4 * (q.toNat / 2)) := by
    rw [fl_bv32_zext64_mul4, bv32_shr1_toNat]
  have hm_addr : h.mark + (q >>> (1 : Nat)).setWidth 64 =
      h.mark + BitVec.ofNat 64 (1 * (q.toNat / 2)) := by
    rw [fl_bv32_zext64_eq1, bv32_shr1_toNat]
  have hlv_get : (vs.level[q.toNat / 2]?.getD 0#32).toNat = (vs1.level[q.toNat / 2]'hv_lvl).toNat :=
    by rw [← hlvl1, List.getElem?_eq_getElem hv_lvl, Option.getD_some]
  have hmk_get : vs1.mark[q.toNat / 2]?.getD 0#8 = vs1.mark[q.toNat / 2]'hv_mrk := by
    rw [List.getElem?_eq_getElem hv_mrk, Option.getD_some]
  have hq_zero : (vs.level[q.toNat / 2]?.getD 0#32).toNat = 0 →
      vs.values[q.toNat]?.getD 0#8 = 0xFF#8 := fun _ =>
    hq_src.elim (fun h => h.2) fun ⟨m0, hm0, heq⟩ =>
      (hw0.vals_neg_iff _ hq_lt).mpr
        (heq ▸ hw0.trail_vals_true m0 (Nat.lt_trans hm0 ht'_lt))
  refine fl_zext32 <| head_wp_mul (va := (q >>> (1 : Nat)).setWidth 64) (vb := 4#64) rfl rfl <|
    fl_add64 <| wp_load_array (t := i32) (by decide) hl_addr hv_lvl (sep_f2 hm) <|
    head_wp_cmp_ugt (va := vs1.level[q.toNat / 2]'hv_lvl) (vb := 0#32) rfl rfl <|
    head_wp_jnz rfl (fun ht => ?_) (fun hf => head_wp_jump rfl rfl <|
      hJ h1 vs1 u m hok1 rfl hu_eq (fun _ hl => hl)
        (fl_mark_lit_skip hw0 hcl1 (Nat.le_of_lt ht'_lt) hq_lt hq_zero fun hp =>
          absurd (hlv_get ▸ hp) (of_decide_eq_false hf)) hm)
  have hlvl_pos : 0 < (vs.level[q.toNat / 2]?.getD 0#32).toNat :=
    hlv_get.symm ▸ of_decide_eq_true ht
  obtain ⟨m_ot, hm_ot_lt, hm_ot_eq⟩ := hq_src.elim (fun h => absurd h.1 (Nat.ne_of_gt hlvl_pos)) id
  refine fl_zext32 <| fl_add64 <| wp_load_array (t := i8) (by decide) hm_addr hv_mrk (sep_f1 hm) <|
    head_wp_trunc_lit (v := 0#8) (by decide) rfl <|
    head_wp_zext (va := vs1.mark[q.toNat / 2]'hv_mrk) rfl (by decide) <|
    head_wp_zext_lit (v := 0#32) (by decide) rfl <|
    fl_jnz_eq (fun heq => ?_) (fun hne => head_wp_jump rfl rfl <|
      hJ h1 vs1 u m hok1 rfl hu_eq (fun _ hl => hl)
        (fl_mark_lit_skip hw0 hcl1 (Nat.le_of_lt ht'_lt) hq_lt hq_zero fun _ =>
          ⟨fun hz => hne ((bv8_zext32_eq0_iff _).mpr (hmk_get ▸ hz)), m_ot, hm_ot_lt, hm_ot_eq⟩) hm)
  have hmrk0 : vs1.mark[q.toNat / 2]?.getD 0#8 = 0#8 :=
    hmk_get.symm ▸ (bv8_zext32_eq0_iff _).mp heq
  obtain ⟨hmcl_lt, hok2, hlen2, hpres2, hin2⟩ :=
    fl_push_step hw0 hcl1 hok1 (Nat.le_of_lt ht'_lt) hq_lt hmrk0 hlvl_pos
      ⟨m_ot, hm_ot_lt, hm_ot_eq⟩ ⟨m_ot, Nat.lt_trans hm_ot_lt ht'_cut, hm_ot_eq⟩
  have hmcl_ws : h1.min_clr_len.toNat < vs1.work_stk1.length := by
    rw [hok1.len.work_stk1_len, hmv1]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hmcl_lt hpre.lengths.cur_vars_le)
      (Nat.le_mul_of_pos_left _ (by decide))
  have hu1_to : (u + 1#64).toNat = u.toNat + 1 := by
    have hmv_lt := hpre.lengths.max_vars_lt; unfold dimacsBound at hmv_lt
    have hu_le : u.toNat ≤ h.max_vars.toNat := by
      rw [hu_eq]
      exact Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (flIdxs_length_le _ _ _) ht'_lt))
        (Nat.le_trans hpre.lengths.trail_end_le hpre.lengths.cur_vars_le)
    exact bv64_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt hu_le hmv_lt) 1)
      (by decide))
  let h2 := h1.set_min_clr_len (h1.min_clr_len + 1#64)
  let vs2 : ArrVals :=
    { vs1 with mark := vs1.mark.set (q.toNat / 2) 1#8,
               work_stk1 := vs1.work_stk1.set h1.min_clr_len.toNat (q >>> (1 : Nat)) }
  refine fl_zext32 <| fl_add64 <| head_wp_trunc_lit (v := 1#8) (by decide) rfl <|
    wp_store_array (t := i8) (by decide) hm_addr hv_mrk (sep_f1 hm) fun m1 hm1 => ?_
  have hm1' := sep_f1 hm1
  refine wp_join0 (FlRsnMem hp h h2 ext vs2 F R)
    (fun _ m3 hm3 => by
      rw [Blocks.get_here]
      exact fl_add64_imm <| head_wp_jump rfl rfl <|
        hJ h2 vs2 (u + 1#64) m3 hok2 rfl (by rw [hu1_to, hu_eq, hlen2]) hpres2 hin2 hm3)
    fun _ hJp =>
      fl_ld_hdr (by decide) (FullHdr.slice_min_clr_len h1) hm1' <|
      head_wp_cmp_ult (va := h1.min_clr_len) (vb := h.cur_vars) rfl rfl <|
      head_wp_jnz rfl (fun _ =>
        fl_ld_hdr (by decide) (FullHdr.slice_min_clr_len h1) hm1' <|
        head_wp_mul (va := h1.min_clr_len) (vb := 4#64) rfl rfl <| fl_add64 <|
        wp_store_array (t := i32) (by decide)
          (congrArg (h.work_stk1 + ·) (fl_mul4_eq h1.min_clr_len))
          hmcl_ws (sep_f4 hm1')
          fun m2 hm2 =>
          have hm2' := sep_u4 hm2
          fl_ld_hdr (by decide) (FullHdr.slice_min_clr_len h1) hm2' <| fl_add64_imm <|
          fl_st_hdr (by decide) (FullHdr.slice_min_clr_len h1)
            (FullHdr.set_min_clr_len_toBytes h1 _)
            hm2' fun m3 hm3 => head_wp_jump rfl rfl <| hJp m3 (by
              have htl : FlRsnTail hp h h1 ext vs1 F R = FlRsnTail hp h h2 ext vs2 F R := by
                dsimp only [FlRsnTail]; rw [hF hp h1 h2 rfl rfl rfl]; dsimp only [vs2]
                rw [← flRest_set_mark_ws1 h vs1 (vs1.mark.set (q.toNat / 2) 1#8)
                  (vs1.work_stk1.set h1.min_clr_len.toNat (q >>> (1 : Nat)))]
              rw [htl] at hm3; exact hm3))
        (fun hf => absurd hmcl_lt (of_decide_eq_false hf))

/-! ## 2. Trail Scan Helper (`flFindLitExpr`, `fl_find_lit_wp`) -/

@[expose] public noncomputable def flFindLitExpr (pMark pTrail cv t : BitVec 64) (err : Bool)
    (Jfind : Cont [i64, .bool, i32]) : Expr Val Cont [i64] :=
  let op64 (co : OpCode [i64, i64] [i64]) (a b : Arg Val i64) := Op.mk co (a, b, ())
  .group (sig := [[i64]]) (fun J64 => .cons (fun tc =>
    .jnz (.imm true)
      (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var tc.fst, .imm 0, ())) fun b0 =>
       .jnz (.var b0.fst) (.jump Jfind (.var tc.fst, .imm true, .imm 4294967295, ()))
         (.let_ (op64 (.sub i64) (.var tc.fst) (.imm 1)) fun tc1 =>
          .let_ (op64 (.mul i64) (.var tc1.fst) (.imm 4)) fun off =>
          .let_ (op64 (.add i64) (.var pTrail) (.var off.fst)) fun pa =>
          .load i32 (.var pa.fst) fun tl =>
          .let_ (Op.mk (.lshr i32) (.var tl, .imm 1, ())) fun tv =>
          .let_ (Op.mk (.zext 32 64) (.var tv.fst, ())) fun ztv =>
          .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var ztv.fst, .var cv, ())) fun boob =>
          .jnz (.var boob.fst) (.jump Jfind (.var tc1.fst, .imm true, .imm 4294967295, ()))
            (.let_ (Op.mk (.zext 32 64) (.var tv.fst, ())) fun ztv2 =>
             .let_ (op64 (.add i64) (.var pMark) (.var ztv2.fst)) fun pm =>
             .load i8 (.var pm.fst) fun mk =>
             .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun t0 =>
             .let_ (Op.mk (.zext 8 32) (.var mk, ())) fun zm =>
             .let_ (Op.mk (.zext 8 32) (.var t0.fst, ())) fun zt =>
             .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var zm.fst, .var zt.fst, ())) fun bnz =>
             .jnz (.var bnz.fst) (.jump Jfind (.var tc1.fst, .var err, .var tl, ()))
               (.jump J64.fst (.var tc1.fst, ())))))
      (.jump Jfind (.var tc.fst, .var err, .imm 4294967295, ()))) .nil)
    fun J64 => .jump J64.fst (.var t, ())

public theorem fl_find_lit_wp {Γ Q X}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp unres t : BitVec 64} {h h_lp : FullHdr} {ext : List (BitVec 64)} {vs vs_lp : ArrVals}
    {R : Mem 64 → Prop} {err : Bool} {m1 : Mem 64} {Jfind : Cont [i64, .bool, i32]}
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs)
    (hok_lp : FailedStateOk h h_lp vs vs_lp cut) (ht_le : t.toNat ≤ h.trail_end.toNat)
    (herr_f : err = false)
    (hunres_len : unres.toNat = (flIdxs vs_lp.mark vs.trail t.toNat).length)
    (hact_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (flLits vs_lp.mark vs.trail t.toNat)))
    (hm1 : (FlFocusMem hp h h_lp ext vs_lp ⋆ F hp h_lp ⋆ R) m1)
    (hJfind : ∀ (t' : BitVec 64) (err' : Bool) (lit' : BitVec 32) (m_f : Mem 64), m_f = m1 →
      (if err' then t'.toNat ≤ t.toNat
       else t'.toNat < t.toNat ∧ (vs.trail[t'.toNat]?.getD 0#32).toNat = lit'.toNat ∧
         lit'.toNat < 2 * h.cur_vars.toNat ∧ vs_lp.mark[lit'.toNat / 2]?.getD 0#8 ≠ 0#8 ∧
         unres.toNat = (flIdxs vs_lp.mark vs.trail (t'.toNat + 1)).length ∧
         (cnfOfClauses F_cur).EntailsClause
           (cnfClause (flLits vs_lp.mark vs.trail (t'.toNat + 1)))) →
      Jfind (t', err', lit', ()) m_f) :
    wp Γ Q X (flFindLitExpr h.mark h.trail h.cur_vars t err Jfind) m1 := by
  have hmv_lp : h_lp.max_vars = h.max_vars := by rw [hok_lp.hdr]; rfl
  have htrl_lp : vs_lp.trail = vs.trail := by rw [hok_lp.vals]
  obtain ⟨Rf, hm_find⟩ := flFindMem_ex hm1
  clear hm1; dsimp only [flFindLitExpr]
  refine wp_while_state1 (α := BitVec 64) id (fun tc => tc.toNat)
    (fun tc m_w => tc.toNat ≤ t.toNat ∧
      flIdxs vs_lp.mark vs.trail tc.toNat = flIdxs vs_lp.mark vs.trail t.toNat ∧ m_w = m1)
    (fun _ hJ => head_wp_jump rfl rfl (hJ t m1 ⟨Nat.le_refl _, rfl, rfl⟩))
    fun _ tc m_w ⟨htc_le, hfl_eq, hm_eq⟩ hcont => ?_
  rw [Blocks.get_here]; subst hm_eq
  refine head_wp_jnz rfl (fun _ => ?_) (fun h => Bool.noConfusion h)
  refine head_wp_cmp_eq (va := tc) (vb := 0#64) rfl rfl <| head_wp_jnz rfl
    (fun _ => head_wp_jump rfl rfl <| hJfind tc true 4294967295#32 m_w rfl htc_le) fun hf => ?_
  have htc_pos : 0 < tc.toNat :=
    Nat.pos_of_ne_zero fun hz => beq_eq_false_iff_ne.mp hf (BitVec.eq_of_toNat_eq hz)
  have htc1_to : (tc - 1#64).toNat = tc.toNat - 1 := fl_sub1_toNat htc_pos
  have htc1_lt : (tc - 1#64).toNat < tc.toNat := htc1_to.symm ▸ Nat.sub_lt htc_pos (by decide)
  have htc1_t : (tc - 1#64).toNat < t.toNat := Nat.lt_of_lt_of_le htc1_lt htc_le
  have htc1_te : (tc - 1#64).toNat < h.trail_end.toNat := Nat.lt_of_lt_of_le htc1_t ht_le
  have htc1_trl : (tc - 1#64).toNat < vs_lp.trail.length := by
    rw [hok_lp.len.trail_len, hmv_lp]
    exact Nat.lt_of_lt_of_le htc1_te
      (Nat.le_trans hpre.lengths.trail_end_le hpre.lengths.cur_vars_le)
  let tl := vs_lp.trail[(tc - 1#64).toNat]'htc1_trl
  have htl_eq : (vs.trail[(tc - 1#64).toNat]?.getD 0#32).toNat = tl.toNat := by
    have h1 : (tc - 1#64).toNat < vs.trail.length := htrl_lp ▸ htc1_trl
    rw [List.getElem?_eq_getElem h1, Option.getD_some]
    exact congrArg BitVec.toNat (fl_list_getElem_congr htrl_lp htc1_trl h1 rfl).symm
  have htl_lt : tl.toNat < 2 * h.cur_vars.toNat :=
    htl_eq ▸ hpre.core.trail_lits_lt (tc - 1#64).toNat htc1_te
  have htv_mrk : tl.toNat / 2 < vs_lp.mark.length := by
    rw [hok_lp.len.mark_len, hmv_lp]
    exact Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul htl_lt) hpre.lengths.cur_vars_le
  have hm_addr : h.mark + (tl >>> (1 : Nat)).setWidth 64 =
      h.mark + BitVec.ofNat 64 (1 * (tl.toNat / 2)) := by
    rw [fl_bv32_zext64_eq1, bv32_shr1_toNat]
  refine head_wp_sub (va := tc) (vb := 1#64) rfl rfl <|
    head_wp_mul (va := tc - 1#64) (vb := 4#64) rfl rfl <| fl_add64 <|
    wp_load_array (t := i32) (by decide)
      (congrArg (h.trail + ·) (fl_mul4_eq (tc - 1#64)))
      htc1_trl hm_find <|
    head_wp_lshr_imm (va := tl) (c := 1) rfl rfl <|
    fl_zext_uge_false (by rw [bv32_shr1_toNat]; exact Nat.div_lt_of_lt_mul htl_lt) <|
    fl_zext32 <| fl_add64 <|
    wp_load_array (t := i8) (by decide) hm_addr htv_mrk (sep_f1 hm_find) <|
    head_wp_trunc_lit (v := 0#8) (by decide) rfl <|
    head_wp_zext (va := vs_lp.mark[tl.toNat / 2]'htv_mrk) rfl (by decide) <|
    head_wp_zext_lit (v := 0#32) (by decide) rfl <|
    head_wp_cmp_ne (va := (vs_lp.mark[tl.toNat / 2]'htv_mrk).setWidth 32) (vb := 0#32) rfl rfl <|
    head_wp_jnz rfl (fun ht => head_wp_jump rfl rfl <| hJfind (tc - 1#64) err tl m_w rfl <| by
      rw [herr_f]
      have hsub1 : (tc - 1#64).toNat + 1 = tc.toNat := htc1_to.symm ▸ Nat.sub_add_cancel htc_pos
      have hmrk_nz : vs_lp.mark[tl.toNat / 2]?.getD 0#8 ≠ 0#8 := by
        rw [List.getElem?_eq_getElem htv_mrk, Option.getD_some]
        exact fun hz => bne_iff_ne.mp ht ((bv8_zext32_eq0_iff _).mpr hz)
      exact ⟨htc1_t, htl_eq, htl_lt, hmrk_nz,
        by rw [hsub1, hfl_eq]; exact hunres_len,
        by rw [hsub1, flLits_congr_idxs hfl_eq]; exact hact_ent⟩)
    fun hf => head_wp_jump rfl rfl <| hcont (tc - 1#64) m_w htc1_lt <| by
      have hmk0 : vs_lp.mark[(vs.trail[(tc - 1#64).toNat]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8 :=
        by
          rw [htl_eq, List.getElem?_eq_getElem htv_mrk, Option.getD_some]
          exact (bv8_zext32_eq0_iff _).mp (bne_eq_false_iff_eq.mp hf)
      have hfl_next : flIdxs vs_lp.mark vs.trail (tc - 1#64).toNat =
          flIdxs vs_lp.mark vs.trail t.toNat :=
        (flIdxs_eq_of_unmarked_above (Nat.le_of_lt htc1_lt) fun j hj1 hj2 => by
          have hj_eq : j = (tc - 1#64).toNat :=
            Nat.le_antisymm (Nat.le_of_lt_succ (htc1_to.symm ▸ (Nat.sub_add_cancel htc_pos).symm ▸
              hj2)) hj1
          exact hj_eq ▸ hmk0).symm.trans hfl_eq
      exact ⟨Nat.le_of_lt htc1_t, hfl_next, rfl⟩

/-! ## 3. Binary Reason Branch (`flRsnBinExpr`, `fl_rsn_bin_wp`) -/

@[expose] public noncomputable def flRsnBinExpr (hp pMark pLevel pWs1 cv unres ucnt t' : BitVec 64)
    (done brk : Bool) (nf unit' rsn : BitVec 32)
    (Jexit : Cont [i64, i64, .bool, i64, i32, .bool])
    (Jrsn : Cont [i64, .bool, .bool]) : Expr Val Cont [i64] :=
  let op64 (co : OpCode [i64, i64] [i64]) (a b : Arg Val i64) := Op.mk co (a, b, ())
  .let_ (Op.mk (.and i32) (.var rsn, .imm 2147483647, ())) fun ot =>
  .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var ot.fst, .var nf, ())) fun eqnf =>
  .jnz (.var eqnf.fst)
    (.jump Jexit (.var unres, .var ucnt, .imm true, .var t', .var unit', .var brk, ()))
    (.let_ (Op.mk (.lshr i32) (.var ot.fst, .imm 1, ())) fun ov =>
     .let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun zov =>
     .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var zov.fst, .var cv, ())) fun oob =>
     .jnz (.var oob.fst)
       (.jump Jexit (.var unres, .var ucnt, .var done, .var t', .var unit', .imm true, ()))
       (.group (sig := [[i64]]) (fun _ => .cons (fun u =>
           .jump Jrsn (.var u.fst, .var done, .var brk, ())) .nil) fun J86 =>
         .let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun x1 =>
         .let_ (op64 (.mul i64) (.var x1.fst) (.imm 4)) fun x2 =>
         .let_ (op64 (.add i64) (.var pLevel) (.var x2.fst)) fun x3 =>
         .load i32 (.var x3.fst) fun lv =>
         .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var lv, .imm 0, ())) fun x4 =>
         .jnz (.var x4.fst)
           (.let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun y1 =>
            .let_ (op64 (.add i64) (.var pMark) (.var y1.fst)) fun y2 =>
            .load i8 (.var y2.fst) fun mk =>
            .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun t0 =>
            .let_ (Op.mk (.zext 8 32) (.var mk, ())) fun zm =>
            .let_ (Op.mk (.zext 8 32) (.var t0.fst, ())) fun zt =>
            .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var zm.fst, .var zt.fst, ())) fun eqm =>
            .jnz (.var eqm.fst)
              (.let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun d1 =>
               .let_ (op64 (.add i64) (.var pMark) (.var d1.fst)) fun d2 =>
               .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun t1 =>
               .store (t := i8) (.var t1.fst) (.var d2.fst)
                 (.group (sig := [[]]) (fun _ => .cons (fun _ =>
                     .let_ (op64 (.add i64) (.var unres) (.imm 1)) fun u1 =>
                     .jump J86.fst (.var u1.fst, ())) .nil) fun J102 =>
                   .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m1 =>
                   .load i64 (.var m1.fst) fun lm1 =>
                   .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var lm1, .var cv, ())) fun b2 =>
                   .jnz (.var b2.fst)
                     (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m2 =>
                      .load i64 (.var m2.fst) fun lm2 =>
                      .let_ (op64 (.mul i64) (.var lm2) (.imm 4)) fun w1 =>
                      .let_ (op64 (.add i64) (.var pWs1) (.var w1.fst)) fun w2 =>
                      .store (t := i32) (.var ov.fst) (.var w2.fst)
                        (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m3 =>
                         .load i64 (.var m3.fst) fun lm3 =>
                         .let_ (op64 (.add i64) (.var lm3) (.imm 1)) fun lm4 =>
                         .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m4 =>
                         .store (t := i64) (.var lm4.fst) (.var m4.fst) (.jump J102.fst ())))
                     (.jump J102.fst ())))
              (.jump J86.fst (.var unres, ())))
           (.jump J86.fst (.var unres, ()))))

public theorem fl_rsn_bin_wp {Γ Q X}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp unres ucnt' t' : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)} {vs vs1 : ArrVals}
    {R : Mem 64 → Prop} {done brk : Bool} {nf lit' unit' rsn32 : BitVec 32} {m2 : Mem 64}
    {Jexit : Cont [i64, i64, .bool, i64, i32, .bool]} {Jrsn : Cont [i64, .bool, .bool]}
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs) (hcl1 : h.cur_level.toNat = 1)
    (hok1 : FailedStateOk h h1 vs vs1 cut)
    (ht'_lt : t'.toNat < h.trail_end.toNat) (ht'_cut : t'.toNat < cut)
    (htrl_t' : (vs.trail[t'.toNat]?.getD 0#32).toNat = lit'.toNat)
    (hmrk_t'_trl : vs1.mark[(vs.trail[t'.toNat]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8)
    (hunres_t'_s : unres.toNat = (flIdxs vs1.mark vs.trail t'.toNat).length + 1)
    (hunres_bd : unres.toNat ≤ h.cur_vars.toNat)
    (hact_t' : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (flLits vs1.mark vs.trail (t'.toNat + 1))))
    (hucnt'_le : ucnt'.toNat ≤ h.cur_vars.toNat)
    (htmp_ok' : ∀ k < ucnt'.toNat, (vs1.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs1.tmp_lits[k]?.getD 0#32).toNat]))
    (hri : (rsn32 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lit'.toNat, (rsn32 &&& 0x7FFFFFFF#32).toNat]) ∧
      (((vs.level[(rsn32 &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[(rsn32 &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 = 0xFF#8) ∨
        ∃ m_ot < t'.toNat,
          (vs.trail[m_ot]?.getD 0#32).toNat = (rsn32 &&& 0x7FFFFFFF#32).toNat ^^^ 1))
    (hm2 : (FlFocusMem hp h h1 ext vs1 ⋆ F hp h1 ⋆ R) m2)
    (hJexit : ∀ u uc dn tt un er mf,
      FlLoopInv F_cur cut hp h ext vs F R u uc dn tt er mf → Jexit (u, uc, dn, tt, un, er, ()) mf)
    (hJrsn : ∀ u' dn' er' m3,
      FlRsnPost F_cur cut t'.toNat hp h ext vs vs1.tmp_lits F R u' dn' er' m3 →
      Jrsn (u', dn', er', ()) m3) :
    wp Γ Q X (flRsnBinExpr hp h.mark h.level h.work_stk1 h.cur_vars unres ucnt' t' done brk
      nf unit' rsn32 Jexit Jrsn) m2 := by
  have _ := hunres_bd
  obtain ⟨hot_lt, hent_bin, hot_src⟩ := hri
  let ot32 := rsn32 &&& 0x7FFFFFFF#32
  have hm2r : FlRsnMem hp h h1 ext vs1 F R m2 := flRsnMem_eq ▸ hm2
  dsimp only [flRsnBinExpr]
  refine head_wp_and (va := rsn32) (vb := 0x7FFFFFFF#32) rfl rfl <| fl_jnz_eq
    (fun _ => head_wp_jump rfl rfl <| hJexit unres ucnt' true t' unit' brk m2
      ⟨h1, vs1, hok1, Nat.le_of_lt ht'_lt, hucnt'_le, htmp_ok', fun _ hd => Bool.noConfusion hd,
        hm2⟩)
    fun _ => head_wp_lshr_imm (va := ot32) (c := 1) rfl rfl <|
      fl_zext_uge_false (by rw [bv32_shr1_toNat]; exact Nat.div_lt_of_lt_mul hot_lt) <|
      wp_join_group (ts := [i64])
        (fun p m3 => ∃ h_b vs_b, FailedStateOk h h_b vs vs_b cut ∧ vs_b.tmp_lits = vs1.tmp_lits ∧
          p.1.toNat = (flIdxs vs_b.mark vs.trail t'.toNat).length + 1 ∧
          (∀ l ∈ flLits vs1.mark vs.trail t'.toNat, l ∈ flLits vs_b.mark vs.trail t'.toNat) ∧
          ((cnfOfClauses F_cur).EntailsClause (cnfClause [ot32.toNat ^^^ 1]) ∨
            ot32.toNat ∈ flLits vs_b.mark vs.trail t'.toNat) ∧ FlRsnMem hp h h_b ext vs_b F R m3)
        (fun _ p m3 ⟨h_b, vs_b, hok_b, htmp_b, hunres_b, hpres_b, hot_in, hm3⟩ => by
          rw [Blocks.get_here]
          have hent_b :=
            fl_resolve_step hmrk_t'_trl hact_t' hpres_b (by simpa [htrl_t'] using hent_bin)
            fun q hq => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              exact hq.elim (fun he => Or.inl (he ▸ htrl_t'.symm)) (fun he => Or.inr (he ▸ hot_in))
          exact head_wp_jump rfl rfl <| hJrsn p.1 done brk m3
            ⟨h_b, vs_b, hok_b, htmp_b, fun _ _ => ⟨hunres_b, hent_b⟩, flRsnMem_eq.symm ▸ hm3⟩)
        fun _ hJ86 => fl_rsn_mark_push_wp hF hpre hcl1 hok1 ht'_lt ht'_cut hunres_t'_s hot_lt
          hot_src hm2r fun h2 vs2 u2 m3 hok2 htmp2 hu2 hpres2 hot_in hm3 =>
          hJ86 (u2, ()) m3 ⟨h2, vs2, hok2, htmp2, hu2, hpres2, hot_in, hm3⟩

/-! ## 4. Large-Clause Reason Branch (`flRsnLargeExpr`, `fl_rsn_large_wp`) -/

@[expose] public noncomputable def flRsnLargeExpr (hp pMark pLevel pArena pWs1 cv unres ucnt t'
    : BitVec 64)
    (done brk : Bool) (nf lit' unit' rsn : BitVec 32)
    (Jexit : Cont [i64, i64, .bool, i64, i32, .bool])
    (Jrsn : Cont [i64, .bool, .bool]) : Expr Val Cont [i64] :=
  let op64 (co : OpCode [i64, i64] [i64]) (a b : Arg Val i64) := Op.mk co (a, b, ())
  .let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun z1 =>
  .let_ (op64 (.add i64) (.var z1.fst) (.imm 3)) fun r3 =>
  .let_ (op64 (.add i64) (.var hp) (.imm 48)) fun pa1 =>
  .load i64 (.var pa1.fst) fun al1 =>
  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var r3.fst, .var al1, ())) fun b0 =>
  .jnz (.var b0.fst)
    (.jump Jexit (.var unres, .var ucnt, .var done, .var t', .var unit', .imm true, ()))
    (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun z2 =>
     .let_ (op64 (.add i64) (.var z2.fst) (.imm 2)) fun r2 =>
     .let_ (op64 (.mul i64) (.var r2.fst) (.imm 4)) fun off2 =>
     .let_ (op64 (.add i64) (.var pArena) (.var off2.fst)) fun p2 =>
     .load i32 (.var p2.fst) fun rsz =>
     .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var rsz, .imm 3, ())) fun b1 =>
     .jnz (.var b1.fst)
       (.jump Jexit (.var unres, .var ucnt, .var done, .var t', .var unit', .imm true, ()))
       (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun z3 =>
        .let_ (op64 (.add i64) (.var z3.fst) (.imm 3)) fun r3' =>
        .let_ (Op.mk (.zext 32 64) (.var rsz, ())) fun zsz =>
        .let_ (op64 (.add i64) (.var r3'.fst) (.var zsz.fst)) fun rsz3 =>
        .let_ (op64 (.add i64) (.var hp) (.imm 48)) fun pa2 =>
        .load i64 (.var pa2.fst) fun al2 =>
        .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var rsz3.fst, .var al2, ())) fun b2 =>
        .jnz (.var b2.fst)
          (.jump Jexit (.var unres, .var ucnt, .var done, .var t', .var unit', .imm true, ()))
          (.group (sig := [[i64, .bool, .bool, i32]]) (fun _ => .cons (fun p =>
              .jump Jrsn (.var p.fst, .var p.snd.fst, .var p.snd.snd.fst, ())) .nil) fun J99 =>
            .group (sig := [[i64, i32]]) (fun J100 => .cons (fun p =>
              .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.snd.fst, .var rsz, ())) fun cmp =>
              .jnz (.var cmp.fst)
                (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun a1 =>
                 .let_ (op64 (.add i64) (.var a1.fst) (.imm 3)) fun a2 =>
                 .let_ (Op.mk (.zext 32 64) (.var p.snd.fst, ())) fun a3 =>
                 .let_ (op64 (.add i64) (.var a2.fst) (.var a3.fst)) fun a4 =>
                 .let_ (op64 (.mul i64) (.var a4.fst) (.imm 4)) fun a5 =>
                 .let_ (op64 (.add i64) (.var pArena) (.var a5.fst)) fun a6 =>
                 .load i32 (.var a6.fst) fun ot =>
                 .group (sig := [[i64, .bool, .bool]]) (fun _ => .cons (fun q =>
                     .let_ (Op.mk (.add i32) (.var p.snd.fst, .imm 1, ())) fun j1 =>
                     .jump J100.fst (.var q.fst, .var j1.fst, ())) .nil) fun J111 =>
                   .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var ot, .var lit', ())) fun nel =>
                   .jnz (.var nel.fst)
                     (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var ot, .var nf, ())) fun eqnf =>
                      .jnz (.var eqnf.fst)
                        (.jump J99.fst (.var p.fst, .imm true, .var brk, .var p.snd.fst, ()))
                        (.let_ (Op.mk (.lshr i32) (.var ot, .imm 1, ())) fun ov =>
                         .let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun zov =>
                         .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var zov.fst, .var cv, ()))
                           fun oob =>
                         .jnz (.var oob.fst)
                           (.jump J99.fst
                             (.var p.fst, .var done, .imm true, .var p.snd.fst, ()))
                           (.group (sig := [[i64]]) (fun _ => .cons (fun u =>
                               .jump J111.fst (.var u.fst, .var done, .var brk, ())) .nil)
                             fun J117 =>
                             .let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun x1 =>
                             .let_ (op64 (.mul i64) (.var x1.fst) (.imm 4)) fun x2 =>
                             .let_ (op64 (.add i64) (.var pLevel) (.var x2.fst)) fun x3 =>
                             .load i32 (.var x3.fst) fun lv =>
                             .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var lv, .imm 0, ())) fun x4 =>
                             .jnz (.var x4.fst)
                               (.let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun y1 =>
                                .let_ (op64 (.add i64) (.var pMark) (.var y1.fst)) fun y2 =>
                                .load i8 (.var y2.fst) fun mk =>
                                .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun t0 =>
                                .let_ (Op.mk (.zext 8 32) (.var mk, ())) fun zm =>
                                .let_ (Op.mk (.zext 8 32) (.var t0.fst, ())) fun zt =>
                                .let_ (Op.mk (.cmp .eq i32 .bool rfl)
                                    (.var zm.fst, .var zt.fst, ()))
                                  fun eqm =>
                                .jnz (.var eqm.fst)
                                  (.let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun d1 =>
                                   .let_ (op64 (.add i64) (.var pMark) (.var d1.fst)) fun d2 =>
                                   .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun t1 =>
                                   .store (t := i8) (.var t1.fst) (.var d2.fst)
                                     (.group (sig := [[]]) (fun _ => .cons (fun _ =>
                                         .let_ (op64 (.add i64) (.var p.fst) (.imm 1)) fun u1 =>
                                         .jump J117.fst (.var u1.fst, ())) .nil) fun J133 =>
                                       .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m1 =>
                                       .load i64 (.var m1.fst) fun lm1 =>
                                       .let_ (Op.mk (.cmp .ult i64 .bool rfl)
                                           (.var lm1, .var cv, ()))
                                         fun b3 =>
                                       .jnz (.var b3.fst)
                                         (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m2 =>
                                          .load i64 (.var m2.fst) fun lm2 =>
                                          .let_ (op64 (.mul i64) (.var lm2) (.imm 4)) fun w1 =>
                                          .let_ (op64 (.add i64) (.var pWs1) (.var w1.fst))
                                            fun w2 =>
                                          .store (t := i32) (.var ov.fst) (.var w2.fst)
                                            (.let_ (op64 (.add i64) (.var hp) (.imm 272))
                                              fun m3 =>
                                             .load i64 (.var m3.fst) fun lm3 =>
                                             .let_ (op64 (.add i64) (.var lm3) (.imm 1)) fun lm4 =>
                                             .let_ (op64 (.add i64) (.var hp) (.imm 272))
                                               fun m4 =>
                                             .store (t := i64) (.var lm4.fst) (.var m4.fst)
                                               (.jump J133.fst ())))
                                         (.jump J133.fst ())))
                                  (.jump J117.fst (.var p.fst, ())))
                               (.jump J117.fst (.var p.fst, ())))))
                     (.jump J111.fst (.var p.fst, .var done, .var brk, ())))
                (.jump J99.fst (.var p.fst, .var done, .var brk, .var p.snd.fst, ()))) .nil)
            fun J100 => .jump J100.fst (.var unres, .imm 0, ()))))

public theorem fl_rsn_large_wp {Γ Q X}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp unres ucnt' t' : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)} {vs vs1 : ArrVals}
    {R : Mem 64 → Prop} {done brk : Bool} {nf lit' unit' rsn32 : BitVec 32} {m2 : Mem 64}
    {Jexit : Cont [i64, i64, .bool, i64, i32, .bool]} {Jrsn : Cont [i64, .bool, .bool]}
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs) (hcl1 : h.cur_level.toNat = 1)
    (hok1 : FailedStateOk h h1 vs vs1 cut)
    (ht'_lt : t'.toNat < h.trail_end.toNat) (ht'_cut : t'.toNat < cut)
    (htrl_t' : (vs.trail[t'.toNat]?.getD 0#32).toNat = lit'.toNat)
    (hmrk_t'_trl : vs1.mark[(vs.trail[t'.toNat]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8)
    (hunres_t'_s : unres.toNat = (flIdxs vs1.mark vs.trail t'.toNat).length + 1)
    (hact_t' : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (flLits vs1.mark vs.trail (t'.toNat + 1))))
    (hrsn_eq : rsn32.toNat = (vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32).toNat)
    (href : (vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32).toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena
      (vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = false)
    (hall : ∀ l ∈ arenaClauseLits vs.arena
        (vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32).toNat,
      l = lit'.toNat ∨
      ((vs.level[l / 2]?.getD 0#32).toNat = 0 ∧ vs.values[l]?.getD 0#8 = 0xFF#8) ∨
      ∃ m_ot < t'.toNat, (vs.trail[m_ot]?.getD 0#32).toNat = l ^^^ 1)
    (hm2 : (FlFocusMem hp h h1 ext vs1 ⋆ F hp h1 ⋆ R) m2)
    (hJrsn : ∀ u' dn' er' m3,
      FlRsnPost F_cur cut t'.toNat hp h ext vs vs1.tmp_lits F R u' dn' er' m3 →
      Jrsn (u', dn', er', ()) m3) :
    wp Γ Q X (flRsnLargeExpr hp h.mark h.level h.arena h.work_stk1 h.cur_vars unres ucnt' t'
      done brk nf lit' unit' rsn32 Jexit Jrsn) m2 := by
  have hw0 := hpre.core; have hwf := hw0.arena.refs_wf _ href
  have har1 : vs1.arena = vs.arena := by rw [hok1.vals]
  have hal1 : h1.arena_len = h.arena_len := by rw [hok1.hdr]; rfl
  obtain ⟨hr2_lt, hrsz_eq, hrsn_bd, hlits_len⟩ :=
    fl_arena_clause_sz hpre.lengths hok1.len har1 hal1 hrsn_eq
      ⟨hwf.1, hwf.2.1, Nat.le_trans hwf.2.2.1 hwf.2.2.2.1⟩
  have hr3_to : (rsn32.setWidth 64 + 3#64).toNat = rsn32.toNat + 3 :=
    bv64_add3_toNat (by
      rw [fl_z64]
      exact Nat.lt_trans (Nat.add_lt_add_right rsn32.isLt 3) (by decide))
  let rsz := vs1.arena[(rsn32.setWidth 64 + 2#64).toNat]'hr2_lt
  have hrsz_ge3 : 3 ≤ rsz.toNat := by dsimp only [rsz]; rw [hrsz_eq]; exact hwf.2.1
  have hrsz_le : rsn32.toNat + 3 + rsz.toNat ≤ h.arena_len.toNat := by
    dsimp only [rsz]; rw [hrsz_eq, hrsn_eq]; exact Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
  have hr3_le : (rsn32.setWidth 64 + 3#64).toNat ≤ h.arena_len.toNat :=
    hr3_to.symm ▸ Nat.le_trans (Nat.le_add_right _ _) hrsz_le
  have hrsz3_le : (rsn32.setWidth 64 + 3#64 + rsz.setWidth 64).toNat ≤ h.arena_len.toNat := by
    rw [bv64_add3_zext_toNat (Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right rsn32.isLt 3)
      rsz.isLt) (by decide))]
    exact hrsz_le
  have hm2r : FlRsnMem hp h h1 ext vs1 F R m2 := flRsnMem_eq ▸ hm2
  clear hm2; dsimp only [flRsnLargeExpr]
  refine fl_zext32 <| fl_add64_imm <| fl_ld_hdr (by decide) (hal1 ▸ FullHdr.slice_arena_len h1) hm2r
    <| head_wp_cmp_ugt (va := rsn32.setWidth 64 + 3#64) (vb := h.arena_len) rfl rfl <|
    head_wp_jnz rfl (fun ht => absurd (of_decide_eq_true ht) (Nat.not_lt.mpr hr3_le)) fun _ =>
    fl_zext32 <| fl_add64_imm <| fl_ld_arena hr2_lt hm2r <|
    head_wp_cmp_ult (va := rsz) (vb := 3#32) rfl rfl <|
    head_wp_jnz rfl (fun ht => absurd (of_decide_eq_true ht) (Nat.not_lt.mpr hrsz_ge3)) fun _ =>
    fl_zext32 <| fl_add64_imm <| fl_zext32 <| fl_add64 <|
    fl_ld_hdr (by decide) (hal1 ▸ FullHdr.slice_arena_len h1) hm2r <|
    head_wp_cmp_ugt (va := rsn32.setWidth 64 + 3#64 + rsz.setWidth 64)
      (vb := h.arena_len) rfl rfl <|
    head_wp_jnz rfl (fun ht => absurd (of_decide_eq_true ht) (Nat.not_lt.mpr hrsz3_le)) fun _ => ?_
  refine wp_join_group (ts := [i64, .bool, .bool, i32])
    (fun p m3 => FlRsnPost F_cur cut t'.toNat hp h ext vs vs1.tmp_lits F R p.1 p.2.1 p.2.2.1 m3)
    (fun _ p m3 hst => by
      rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJrsn p.1 p.2.1 p.2.2.1 m3 hst))
    fun _ hJ99 => wp_while_state (α := BitVec 64 × BitVec 32) (fun st => (st.1, st.2, ()))
      (fun st => rsz.toNat - st.2.toNat)
      (fun st m3 => ∃ hj vsj, st.2.toNat ≤ rsz.toNat ∧ FailedStateOk h hj vs vsj cut ∧
        vsj.tmp_lits = vs1.tmp_lits ∧
        st.1.toNat = (flIdxs vsj.mark vs.trail t'.toNat).length + 1 ∧
        (∀ l ∈ flLits vs1.mark vs.trail t'.toNat, l ∈ flLits vsj.mark vs.trail t'.toNat) ∧
        (∀ q ∈ (arenaClauseLits vs.arena rsn32.toNat).take st.2.toNat,
          q = lit'.toNat ∨ (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨
          q ∈ flLits vsj.mark vs.trail t'.toNat) ∧ FlRsnMem hp h hj ext vsj F R m3)
      (fun _ hJ100 => head_wp_jump rfl rfl (hJ100 (unres, 0#32) m2
        ⟨h1, vs1, Nat.zero_le _, hok1, rfl, hunres_t'_s, fun _ hl => hl,
          fun _ hq => by simp at hq, hm2r⟩))
      fun _ st m3 ⟨hj, vsj, hj_le, hokj, htmpj, huj_eq, hpresj, hcovj, hm3⟩ hcont => ?_
  rw [Blocks.get_here]
  let uj := st.1; let j := st.2
  refine head_wp_cmp_ult (va := j) (vb := rsz) rfl rfl <|
    head_wp_jnz rfl (fun ht => ?_) fun hf => ?_
  · have hj_lt : j.toNat < rsz.toNat := of_decide_eq_true ht
    have har_j : vsj.arena = vs.arena := by rw [hokj.vals]
    obtain ⟨hot_ar, hot_ll, hot_get, hot_mem⟩ :=
      fl_arena_clause_lit hpre.lengths hokj.len har_j hrsn_eq hrsn_bd (hrsz_eq ▸ hj_lt)
    let ot32 := vsj.arena[(rsn32.setWidth 64 + 3#64 + j.setWidth 64).toNat]'hot_ar
    have hot_lt : ot32.toNat < 2 * h.cur_vars.toNat := hw0.arena.lits_lt _ href hng _ hot_mem
    have hot_ll' : j.toNat < (arenaClauseLits vs.arena rsn32.toNat).length := hrsn_eq ▸ hot_ll
    have hot_get' : (arenaClauseLits vs.arena rsn32.toNat)[j.toNat]'hot_ll' = ot32.toNat := by
      simpa only [hrsn_eq] using hot_get
    have hj1_to : (j + 1#32).toNat = j.toNat + 1 := bv32_add1_toNat hj_lt rsz.isLt
    let StepJ (u' : BitVec 64) (m4 : Mem 64) : Prop := ∃ hj' vsj',
      FailedStateOk h hj' vs vsj' cut ∧ vsj'.tmp_lits = vs1.tmp_lits ∧
      (∀ l ∈ flLits vs1.mark vs.trail t'.toNat, l ∈ flLits vsj'.mark vs.trail t'.toNat) ∧
      u'.toNat = (flIdxs vsj'.mark vs.trail t'.toNat).length + 1 ∧
      (∀ q ∈ (arenaClauseLits vs.arena rsn32.toNat).take (j.toNat + 1),
        q = lit'.toNat ∨ (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨
        q ∈ flLits vsj'.mark vs.trail t'.toNat) ∧ FlRsnMem hp h hj' ext vsj' F R m4
    refine fl_zext32 <| fl_add64_imm <| fl_zext32 <| fl_add64 <| fl_ld_arena hot_ar hm3 <|
      wp_join_group (ts := [i64, .bool, .bool]) (fun p m4 => StepJ p.1 m4)
        (fun _ p m4 ⟨hj', vsj', hokj', htmpj', hpresj', huj', hcovj1, hm4⟩ => by
          rw [Blocks.get_here]
          exact head_wp_add (va := j) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl <|
            hcont (p.1, j + 1#32) m4 (by
              change rsz.toNat - (j + 1#32).toNat < rsz.toNat - j.toNat
              rw [hj1_to]; exact Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _))
              ⟨hj', vsj', hj1_to.symm ▸ Nat.succ_le_of_lt hj_lt, hokj', htmpj', huj', hpresj',
                hj1_to.symm ▸ hcovj1, hm4⟩)
        fun _ hJ111 => head_wp_cmp_ne (va := ot32) (vb := lit') rfl rfl <| head_wp_jnz rfl
          (fun hne_b => fl_jnz_eq
            (fun _ => head_wp_jump rfl rfl <| hJ99 (uj, true, brk, j, ()) m3
              ⟨hj, vsj, hokj, htmpj, fun _ hd => Bool.noConfusion hd, flRsnMem_eq.symm ▸ hm3⟩)
            fun _ =>
              have hot_ne : ot32.toNat ≠ lit'.toNat :=
                fun he => bne_iff_ne.mp hne_b (BitVec.eq_of_toNat_eq he)
              head_wp_lshr_imm (va := ot32) (c := 1) rfl rfl <|
              fl_zext_uge_false (by rw [bv32_shr1_toNat]; exact Nat.div_lt_of_lt_mul hot_lt) <|
              wp_join_group (ts := [i64]) (fun p m4 => StepJ p.1 m4)
                (fun _ p m4 hst => by
                  rw [Blocks.get_here]
                  exact head_wp_jump rfl rfl (hJ111 (p.1, done, brk, ()) m4 hst))
                fun _ hJ117 => fl_rsn_mark_push_wp hF hpre hcl1 hokj ht'_lt ht'_cut huj_eq hot_lt
                  ((hall ot32.toNat hot_mem).resolve_left hot_ne) hm3
                  fun h2 vs2 u2 m4 hok2 htmp2 hu2 hpres2 hot_in hm4 =>
                    hJ117 (u2, ()) m4 ⟨h2, vs2, hok2, htmp2.trans htmpj,
                      fun l hl => hpres2 l (hpresj l hl), hu2,
                      fl_take_succ_list _ hot_ll' _
                        (fun q hq => (hcovj q hq).elim Or.inl fun h =>
                          Or.inr (h.elim Or.inl fun hm => Or.inr (hpres2 q hm)))
                        (hot_get' ▸ hot_in.elim (fun h0 => Or.inr (Or.inl h0))
                          (fun hm => Or.inr (Or.inr hm))), hm4⟩)
          fun heq_b => head_wp_jump rfl rfl <| hJ111 (uj, done, brk, ()) m3
            ⟨hj, vsj, hokj, htmpj, hpresj, huj_eq,
              fl_take_succ_list _ hot_ll' _ hcovj
                (hot_get' ▸ Or.inl (congrArg BitVec.toNat (bne_eq_false_iff_eq.mp heq_b))), hm3⟩
  · have hj_eq := Nat.le_antisymm hj_le (Nat.le_of_not_lt (of_decide_eq_false hf))
    have htake : (arenaClauseLits vs.arena rsn32.toNat).take j.toNat =
        arenaClauseLits vs.arena rsn32.toNat := by
      rw [hj_eq, hrsz_eq, hrsn_eq, ← hlits_len]; exact List.take_length
    have hent_cl := hw0.arena.entails _ href hng
    rw [← hrsn_eq] at hent_cl
    exact head_wp_jump rfl rfl <| hJ99 (uj, done, brk, j, ()) m3
      ⟨hj, vsj, hokj, htmpj, fun _ _ => ⟨huj_eq,
        fl_resolve_step hmrk_t'_trl hact_t' hpresj hent_cl
          (by simpa only [htrl_t'] using htake ▸ hcovj)⟩, flRsnMem_eq.symm ▸ hm3⟩

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
