/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbCallees
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# `FC.Head` WP Proofs for `kissat_def_certify_unit` Clear, Commit, & Phase 1
(`Proofs.Definition.FbPhase1`)

Small-footprint `O(1)` `FC.Head` WP proofs for:
1. `fb_tmk_clear_wp`: `for (ci = 0; ci < nv; ci++) tmk[exp[ci]] = 0;`
2. `fb_unit_commit_wp`: final `vals[unit]` check → `set_inconsistent` or `kissat_assign_at_level`
3. `fb_phase1_large_wp` & `fb_phase1_wp`: Phase 1 literal/variable registration scan.

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 0. Pure `Nat`/`BitVec`, Separation & `FC.Head` Micro-Kit -/

section Kit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem fp_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem fp_add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem fp_sub_step {n k : Nat} (h : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self k)
private theorem fp_shr1_32 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem fp_ofNat_shr1 (x : BitVec 32) :
    BitVec.ofNat 32 (x.toNat / 2) = x >>> (1 : Nat) :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, fp_shr1_32,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
private theorem fp_ofNat_add1 {x : BitVec 32} (h : (x + 1#32).toNat = x.toNat + 1) :
    BitVec.ofNat 32 (x.toNat + 1) = x + 1#32 :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt (h ▸ (x + 1#32).isLt)]
private theorem fp_2lt30 {n : Nat} (h : n < 2 * dimacsBound) : 2 * n < 2 ^ 30 :=
  Nat.mul_lt_mul_of_pos_left h (by decide)
private theorem fp_lt32 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 32 :=
  Nat.lt_trans h (by decide)
private theorem fp_lt64 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem fp_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem fp_addr1 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change idx.toNat = (BitVec.ofNat 64 (1 * n)).toNat
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt]
private theorem fp_getD {α : Type} (d : α) {xs : List α} {i : Nat} (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD d := by rw [List.getElem?_eq_getElem hi]; rfl

private theorem fp_assoc {A B C : Mem 64 → Prop} (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m :=
  sep_assoc A B C ▸ h
private theorem fp_unassoc {A B C : Mem 64 → Prop} (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m :=
  (sep_assoc A B C).symm ▸ h
private theorem fp_rot2 {A B C : Mem 64 → Prop} (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem fp_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem fp_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem fp_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ hm)
private theorem fp_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ hm); ⟨h1, sep_comm _ P ▸ h2⟩
private theorem fp_hdr_ld_base {hp : BitVec 64} {h0 : FullHdr} {val : BitVec 64} {off : Nat}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : h0.At hp = m1) :
    loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m1 := hh; rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem fp_hdr_st_base {hp : BitVec 64} {h0 h1 : FullHdr} {v0 v : BitVec 64} {off : Nat}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m1) : storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m1 := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2
private theorem fp_pull_ar_in {H V A W T S R : Mem 64 → Prop}
    (hm : (H ⋆ V ⋆ A ⋆ W ⋆ T ⋆ S ⋆ R) m) : (H ⋆ V ⋆ W ⋆ T ⋆ (A ⋆ S ⋆ R)) m := by
  have h : (H ⋆ V ⋆ A ⋆ W ⋆ T ⋆ S ⋆ R) = (H ⋆ V ⋆ W ⋆ T ⋆ (A ⋆ S ⋆ R)) := by
    have sw : ∀ X Y Z : Mem 64 → Prop, X ⋆ Y ⋆ Z = X ⋆ Z ⋆ Y := fun X Y Z => by
      rw [sep_assoc, sep_comm Y Z, ← sep_assoc]
    rw [sw (H ⋆ V) A W, sw (H ⋆ V ⋆ W) A T, sw (H ⋆ V ⋆ W ⋆ T) A S,
      sep_assoc (H ⋆ V ⋆ W ⋆ T), sep_assoc (H ⋆ V ⋆ W ⋆ T), sep_comm S A]
  exact h ▸ hm
private theorem fp_pull_ar_out {H V A W T S R : Mem 64 → Prop}
    (hm : (H ⋆ V ⋆ W ⋆ T ⋆ (A ⋆ S ⋆ R)) m) : (H ⋆ V ⋆ A ⋆ W ⋆ T ⋆ S ⋆ R) m := by
  have h : (H ⋆ V ⋆ A ⋆ W ⋆ T ⋆ S ⋆ R) = (H ⋆ V ⋆ W ⋆ T ⋆ (A ⋆ S ⋆ R)) := by
    have sw : ∀ X Y Z : Mem 64 → Prop, X ⋆ Y ⋆ Z = X ⋆ Z ⋆ Y := fun X Y Z => by
      rw [sep_assoc, sep_comm Y Z, ← sep_assoc]
    rw [sw (H ⋆ V) A W, sw (H ⋆ V ⋆ W) A T, sw (H ⋆ V ⋆ W ⋆ T) A S,
      sep_assoc (H ⋆ V ⋆ W ⋆ T), sep_assoc (H ⋆ V ⋆ W ⋆ T), sep_comm S A]
  exact h.symm ▸ hm

private theorem fp_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem fp_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem fp_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem fp_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl (fun ht => hT (eq_of_beq ht))
    (fun hf => hF (ne_of_beq_false hf))
private theorem fp_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))

end Kit

/-! ## 1. `tarjan_mark` Clear Loop -/

public noncomputable abbrev fbTmkClearExpr (wsortPtr tmkPtr : BitVec 64) (nv : BitVec 32)
    (K_after : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.group (fun L : Tup Cont [[i32]] =>
    Blocks.cons (fun p : Tup Val [i32] =>
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var p.fst, Arg.var nv, ()))
        fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p.fst, ())) fun p_2 =>
         Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 4, ())) fun p_3 =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var wsortPtr, Arg.var p_3.fst, ())) fun p_4 =>
         Expr.load i32 (Arg.var p_4.fst) fun wv =>
         Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var wv, ())) fun p_5 =>
         Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_5.fst, Arg.imm 4, ())) fun p_6 =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var p_6.fst, ())) fun p_7 =>
         Expr.store (t := i32) (Arg.imm 0) (Arg.var p_7.fst)
           (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p.fst, Arg.imm 1, ())) fun p_8 =>
            Expr.jump L.fst (Arg.var p_8.fst, ())))
        K_after)
      Blocks.nil)
    fun L => Expr.jump L.fst (Arg.imm 0, ())

public theorem fb_tmk_clear_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {wsortPtr tmkPtr : BitVec 64} {wsort tmk : List (BitVec 32)}
    {cur_vars max_vars : Nat} {nv : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {K_after : Expr Val Cont [Ty.bool]}
    (hcv_le : cur_vars ≤ max_vars) (_hmv_lt : max_vars < 2 * dimacsBound)
    (hws : wsort.length = 2 * max_vars) (htm : tmk.length = 2 * max_vars)
    (hnv_cv : nv.toNat ≤ cur_vars)
    (htreg : FbTmkReg nv.toNat cur_vars wsort tmk)
    (hm : (array (t := i32) wsortPtr wsort ⋆ array (t := i32) tmkPtr tmk ⋆ R) m)
    (hK : ∀ tmk' : List (BitVec 32), ∀ m' : Mem 64,
      tmk'.length = 2 * max_vars → TmkZeroArr tmk' cur_vars →
      (array (t := i32) wsortPtr wsort ⋆ array (t := i32) tmkPtr tmk' ⋆ R) m' →
      wp Γ Q X K_after m') :
    wp Γ Q X (fbTmkClearExpr wsortPtr tmkPtr nv K_after) m := by
  have hcv_2mv : cur_vars ≤ 2 * max_vars :=
    Nat.le_trans hcv_le (Nat.le_mul_of_pos_left max_vars (by decide : 0 < 2))
  dsimp only [fbTmkClearExpr]
  apply wp_while_state1 (fun k : BitVec 32 => k) (fun k => nv.toNat - k.toNat)
    (fun k m1 => k.toNat ≤ nv.toNat ∧ ∃ tmk1 : List (BitVec 32),
      tmk1.length = 2 * max_vars ∧ FbTmkClearInv k.toNat nv.toNat cur_vars wsort tmk1 ∧
      (array (t := i32) wsortPtr wsort ⋆ (array (t := i32) tmkPtr tmk1 ⋆ R)) m1)
  · intro J hJ
    exact head_wp_jump rfl rfl (hJ 0#32 m ⟨Nat.zero_le _, tmk, htm, fb_tmkClear_init htreg,
      fp_assoc hm⟩)
  · rintro J k m1 ⟨hk_le, tmk1, htm1, hcinv, hm1⟩ hcont
    rw [Blocks.get_here]
    refine fp_jnz_ult rfl rfl (fun hk_lt => ?_) (fun hnv_le => ?_)
    · have hk1 : (k + 1#32).toNat = k.toNat + 1 := fb_add1_toNat hk_lt nv.isLt
      have hwk_lt : k.toNat < wsort.length :=
        hws.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk_lt hnv_cv) hcv_2mv
      have hwv_lt : (wsort[k.toNat]'hwk_lt).toNat < cur_vars :=
        fp_getD 0#32 hwk_lt ▸ (hcinv.2.1 k.toNat (Nat.le_refl _) hk_lt).1
      have hcv_tm : cur_vars ≤ tmk1.length := htm1.symm ▸ hcv_2mv
      have htm_lt : (wsort[k.toNat]'hwk_lt).toNat < tmk1.length := Nat.lt_of_lt_of_le hwv_lt hcv_tm
      refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        wp_load_array (t := i32) (by decide) (fp_addr4 (fb_zext32_toNat k)) hwk_lt hm1 <|
        head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        wp_store_array (t := i32) (by decide) (fp_addr4 (fb_zext32_toNat _)) htm_lt (fp_rot2 hm1)
          fun m2 hm2 => head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
      exact hcont (k + 1#32) m2 (hk1.symm ▸ fp_sub_step hk_lt)
        ⟨hk1.symm ▸ Nat.succ_le_of_lt hk_lt, _, List.length_set.trans htm1,
          hk1.symm ▸ fb_tmkClear_step hcinv hk_lt hwk_lt hcv_tm, fp_rot2 hm2⟩
    · exact hK tmk1 m1 htm1 (fb_tmkClear_done (Nat.le_antisymm hk_le hnv_le ▸ hcinv))
        (fp_unassoc hm1)

/-! ## 2. Unit Commit Tail (`vals[unit]` → `set_inconsistent` or `kissat_assign_at_level`) -/

public noncomputable abbrev fbUnitCommitExpr (hp valsPtr : BitVec 64) (unit : BitVec 32) :
    Expr Val Cont [Ty.bool] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var unit, ())) fun p_1 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var valsPtr, Arg.var p_1.fst, ())) fun p_2 =>
  Expr.load i8 (Arg.var p_2.fst) fun uv =>
  Expr.group (fun _ : Tup Cont [[]] =>
    Blocks.cons (fun _ : Tup Val [] => Expr.ret (Arg.imm (t := Ty.bool) true, ())) Blocks.nil)
  fun Js_38 =>
  Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun p_3 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var uv, ())) fun p_4 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_3.fst, ())) fun p_5 =>
  Expr.let_ (Op.mk (OpCode.cmp .slt i32 .bool rfl) (Arg.var p_4.fst, Arg.var p_5.fst, ()))
    fun p_6 =>
  Expr.jnz (Arg.var p_6.fst)
    (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1024, ())) fun p_7 =>
     Expr.store (t := i64) (Arg.imm 1) (Arg.var p_7.fst) (Expr.jump Js_38.fst ()))
    (Expr.group (fun _ : Tup Cont [[]] =>
       Blocks.cons (fun _ : Tup Val [] => Expr.jump Js_38.fst ()) Blocks.nil)
     fun Js_242 =>
     Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun p_7 =>
     Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var uv, ())) fun p_8 =>
     Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_7.fst, ())) fun p_9 =>
     Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p_8.fst, Arg.var p_9.fst, ()))
       fun p_10 =>
     Expr.jnz (Arg.var p_10.fst)
       (Expr.call (as := [i64, i32, i32, i32]) (bs := []) "kissat_assign_at_level"
         (Arg.var hp, Arg.var unit, Arg.imm 4294967295, Arg.imm 0, ())
         (fun _ => Expr.jump Js_242.fst ()))
       (Expr.jump Js_242.fst ()))

public theorem fb_unit_commit_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hOps : FbFrameOps F)
    (hAssign : Γ.Has "kissat_assign_at_level" (fbAssignUnitSpecWith F))
    {hp : BitVec 64} {Fg : List (List Nat)} {h0 h1 : FullHdr} {vs0 vs1 : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {unit : BitVec 32}
    (hb1 : DefHdrBounds h1) (hlen1 : DefArrLensOk h1 defUnitArrs vs1)
    (hvals1 : DefValsOk Fg h1.cur_vars.toNat h1.trail_end.toNat vs1.values)
    (hext1 : DefUnitExt Fg false (h0, vs0) (h1, vs1))
    (htmk1 : TmkZeroArr vs1.tarjan_mark h0.cur_vars.toNat)
    (hpre1 : ∀ i < fidK6Base, vs1.scratch_buf[i]? = vs0.scratch_buf[i]?)
    (hunit : unit.toNat < 2 * h1.cur_vars.toNat)
    (hent : (cnfOfClauses Fg).EntailsClause (cnfClause [unit.toNat]))
    (hm : (Eq (h1.At hp) ⋆ ArrSet h1 defUnitArrs vs1 ⋆ F hp h1 ⋆ R) m)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DefUnitExt Fg false (h0, vs0) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat →
      (∀ i < fidK6Base, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (fbUnitCommitExpr hp h1.values unit) m := by
  have hvl_len : vs1.values.length = 2 * h1.max_vars.toNat := hlen1 .values (by decide)
  have hu_lt : unit.toNat < vs1.values.length :=
    hvl_len.symm ▸ Nat.lt_of_lt_of_le hunit (Nat.mul_le_mul_left 2 hb1.cur_vars_le)
  have huv_get : vs1.values[unit.toNat]'hu_lt = vs1.values[unit.toNat]?.getD 0#8 :=
    fp_getD 0#8 hu_lt
  have hdom : vs1.values[unit.toNat]'hu_lt = 0#8 ∨ vs1.values[unit.toNat]'hu_lt = 1#8 ∨
      vs1.values[unit.toNat]'hu_lt = 0xFF#8 := huv_get.symm ▸ hvals1.1 unit.toNat hunit
  have hm_w : (Eq (h1.At hp) ⋆ (array (t := i8) h1.values vs1.values ⋆
      (array (t := i32) h1.tmp_lits vs1.tmp_lits ⋆ array (t := i32) h1.arena vs1.arena ⋆
       array (t := i32) h1.wsort vs1.wsort ⋆ array (t := i32) h1.tarjan_mark vs1.tarjan_mark ⋆
       array (t := i32) h1.glue_used vs1.glue_used ⋆
       array (t := i32) h1.scratch_buf vs1.scratch_buf ⋆
       ArrSet h1 fbUnitNonWorkArrs vs1 ⋆ F hp h1 ⋆ R))) m := by
    have hm1 := hm; rw [arrSet_carve_unit_work, arrSet_fbWork_unfold] at hm1
    simpa only [sep_assoc] using hm1
  let Post : Mem 64 → Prop := fun m' => ∃ (h' : FullHdr) (vs' : ArrVals),
    DefUnitExt Fg false (h0, vs0) (h', vs') ∧ TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat ∧
    (∀ i < fidK6Base, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) ∧
    (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' ⋆ R) m'
  dsimp only [fbUnitCommitExpr]
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (fp_addr1 (fb_zext32_toNat unit)) hu_lt (fp_rot2 hm_w) ?_
  refine wp_join0 Post ?_ ?_
  · rintro _ m' ⟨h', vs', hext', htmk', hpre', hm'⟩
    rw [Blocks.get_here]; exact head_wp_ret rfl (hQ true h' vs' m' hext' htmk' hpre' hm')
  · intro Js_38 hJs_38
    refine head_wp_trunc_lit (by decide) rfl <| head_wp_sext rfl (by decide) <|
      head_wp_sext rfl (by decide) <| head_wp_cmp_slt rfl rfl <|
      head_wp_jnz rfl (fun hslt => ?_) (fun _ => ?_)
    · have hv255 : vs1.values[unit.toNat]?.getD 0#8 = 0xFF#8 :=
        huv_get ▸ (fb_bv8_slt_iff hdom).mp hslt
      have hstep : DefUnitStep Fg false (h1, vs1) (h1.set_inconsistent 1#64, vs1) :=
        DefUnitStep.setInconsistent unit hunit hv255 hent
      refine head_wp_add rfl rfl <| head_wp_store rfl rfl
        (fp_st_l (fp_assoc (fp_assoc hm)) (fp_hdr_st_base (by decide) h1.slice_inconsistent
          (h1.set_inconsistent_toBytes 1#64))) fun m1 hm1 => head_wp_jump rfl rfl <|
        hJs_38 m1 ⟨h1.set_inconsistent 1#64, vs1, DefUnitExt.tail hext1 hstep, htmk1, hpre1, ?_⟩
      have hm1' := fp_unassoc (fp_unassoc hm1)
      rw [ArrSet.congr_hdr (h := h1.set_inconsistent 1#64) (h' := h1) rfl]
      exact sep_mono (fun _ => sep_mono_r (fun _ hf => hOps.pres_inconsistent hf)) hm1'
    · refine wp_join0 Post ?_ ?_
      · intro _ m' hinv; rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs_38 m' hinv)
      · intro Js_242 hJs_242
        refine head_wp_trunc_lit (by decide) rfl <| head_wp_sext rfl (by decide) <|
          head_wp_sext rfl (by decide) <| fp_jnz_eq rfl rfl (fun heq0 => ?_)
            (fun _ => head_wp_jump rfl rfl (hJs_242 m ⟨h1, vs1, hext1, htmk1, hpre1, hm⟩))
        have hv0 : vs1.values[unit.toNat]?.getD 0#8 = 0#8 :=
          huv_get ▸ (fb_bv8_eq0_iff hdom).mp heq0
        have hte_lt : h1.trail_end.toNat < h1.cur_vars.toNat :=
          hvals1.2.2.2 unit.toNat hunit hv0
        refine head_wp_call rfl <| hAssign (hp, unit, 4294967295#32, 0#32, ()) m _ X
          ⟨h1, vs1, R, hb1, hlen1, hunit, hte_lt, hv0, rfl, hm, ?_⟩
        intro flags' qp' qn' hp' ps' phases' unass' qsi' qss' qf' ql' hl' m'
          hfl hqp hqn hhp hps hph _ h' vs' hm'
        have hstep : DefUnitStep Fg false (h1, vs1) (h', vs') :=
          DefUnitStep.assignL0 unit flags' qp' qn' vs1.q_stamp hp' ps' vs1.score phases'
            unass' (h1.unflushed + 1#64) qsi' qss' qf' ql' hl' hunit hv0 hent hfl hqp hqn
            (hlen1 .q_stamp (by decide)) hhp hps (hlen1 .score (by decide)) hph
        exact head_wp_jump rfl rfl (hJs_242 m' ⟨h', vs', DefUnitExt.tail hext1 hstep,
          htmk1, hpre1, hm'⟩)

/-! ## 3. Phase 1 Large Clause Loop (`@L853`) -/

@[expose] public noncomputable def fbPhase1LargeExpr (hp valsPtr arPtr wsortPtr tmkPtr : BitVec 64)
    (mv_s unit nv_in : BitVec 32) (ab_in : Bool) (w sz : BitVec 32)
    (L653 : Cont [i32, Ty.bool, Ty.bool, i32, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group (fun L853 : Tup Cont [[i32, i32, i32]] =>
    Blocks.cons (fun pl : Tup Val [i32, i32, i32] =>
      let v855 := pl.fst; let v856 := pl.snd.fst; let v857 := pl.snd.snd.fst
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var v857, Arg.var sz, ())) fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var w, ())) fun p_2 =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_2.fst, Arg.imm 3, ())) fun p_3 =>
         Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var v857, ())) fun p_4 =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_3.fst, Arg.var p_4.fst, ())) fun p_5 =>
         Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_5.fst, Arg.imm 4, ())) fun p_6 =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arPtr, Arg.var p_6.fst, ())) fun p_7 =>
         Expr.load i32 (Arg.var p_7.fst) fun lit_k =>
         Expr.group (fun _ : Tup Cont [[i32, Ty.bool, Ty.bool, i32]] =>
           Blocks.cons (fun pl2 : Tup Val [i32, Ty.bool, Ty.bool, i32] =>
             Expr.let_ (Op.mk (OpCode.add i32) (Arg.var v857, Arg.imm 1, ())) fun k1 =>
             Expr.jump L853.fst (Arg.var pl2.fst, Arg.var pl2.snd.snd.snd.fst, Arg.var k1.fst, ()))
           Blocks.nil)
         fun Js_866 =>
         Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var lit_k, Arg.var unit, ()))
           fun p_8 =>
         Expr.jnz (Arg.var p_8.fst)
           (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lit_k, ())) fun p_9 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var valsPtr, Arg.var p_9.fst, ())) fun p_10 =>
            Expr.load i8 (Arg.var p_10.fst) fun kv =>
            Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun p_11 =>
            Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var kv, ())) fun p_12 =>
            Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_11.fst, ())) fun p_13 =>
            Expr.let_ (Op.mk (OpCode.cmp .sgt i32 .bool rfl)
              (Arg.var p_12.fst, Arg.var p_13.fst, ())) fun p_14 =>
            Expr.jnz (Arg.var p_14.fst)
              (Expr.jump L653 (Arg.var v855, Arg.imm ab_in, Arg.imm true,
                Arg.var v856, Arg.var v857, ()))
              (Expr.group (fun _ : Tup Cont [[i32, Ty.bool, i32]] =>
                 Blocks.cons (fun pl3 : Tup Val [i32, Ty.bool, i32] =>
                   Expr.jump Js_866.fst (Arg.var pl3.fst, Arg.var pl3.snd.fst,
                     Arg.imm (t := Ty.bool) false, Arg.var pl3.snd.snd.fst, ()))
                 Blocks.nil)
               fun Js_1074 =>
               Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun p_15 =>
               Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var kv, ())) fun p_16 =>
               Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_15.fst, ())) fun p_17 =>
               Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl)
                 (Arg.var p_16.fst, Arg.var p_17.fst, ())) fun p_18 =>
               Expr.jnz (Arg.var p_18.fst)
                 (Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var lit_k, Arg.imm 1, ())) fun lv =>
                  Expr.group (fun _ : Tup Cont [[i32, Ty.bool]] =>
                    Blocks.cons (fun pl4 : Tup Val [i32, Ty.bool] =>
                      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var v856, Arg.imm 1, ())) fun u1 =>
                      Expr.jump Js_1074.fst
                        (Arg.var pl4.fst, Arg.var pl4.snd.fst, Arg.var u1.fst, ()))
                    Blocks.nil)
                  fun Js_1279 =>
                  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lv.fst, ())) fun pt1 =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pt1.fst, Arg.imm 4, ())) fun pt2 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var pt2.fst, ()))
                    fun pt3 =>
                  Expr.load i32 (Arg.var pt3.fst) fun tmkv =>
                  Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var tmkv, Arg.imm 0, ()))
                    fun p_19 =>
                  Expr.jnz (Arg.var p_19.fst)
                    (Expr.let_ (Op.mk (OpCode.cmp .uge i32 .bool rfl)
                       (Arg.var v855, Arg.var mv_s, ())) fun p_20 =>
                     Expr.jnz (Arg.var p_20.fst)
                       (Expr.jump L653 (Arg.var v855, Arg.imm true, Arg.imm false,
                         Arg.var v856, Arg.var v857, ()))
                       (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var v855, ())) fun pn1 =>
                        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 776, ()))
                          fun pn2 =>
                        Expr.load i64 (Arg.var pn2.fst) fun lcv =>
                        Expr.let_ (Op.mk (OpCode.cmp .uge i64 .bool rfl)
                          (Arg.var pn1.fst, Arg.var lcv, ())) fun pn3 =>
                        Expr.jnz (Arg.var pn3.fst)
                          (Expr.jump L653 (Arg.var v855, Arg.imm true, Arg.imm false,
                            Arg.var v856, Arg.var v857, ()))
                          (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var v855, ())) fun pw1 =>
                           Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pw1.fst, Arg.imm 4, ()))
                             fun pw2 =>
                           Expr.let_
                             (Op.mk (OpCode.add i64) (Arg.var wsortPtr, Arg.var pw2.fst, ()))
                             fun pw3 =>
                           Expr.store (t := i32) (Arg.var lv.fst) (Arg.var pw3.fst)
                             (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var v855, Arg.imm 1, ()))
                                fun nv1 =>
                              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lv.fst, ())) fun pm1 =>
                              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pm1.fst, Arg.imm 4, ()))
                                fun pm2 =>
                              Expr.let_ (Op.mk (OpCode.add i64)
                                (Arg.var tmkPtr, Arg.var pm2.fst, ())) fun pm3 =>
                              Expr.store (t := i32) (Arg.var nv1.fst) (Arg.var pm3.fst)
                                (Expr.jump Js_1279.fst (Arg.var nv1.fst, Arg.imm ab_in, ()))))))
                    (Expr.jump Js_1279.fst (Arg.var v855, Arg.imm ab_in, ())))
                 (Expr.jump Js_1074.fst (Arg.var v855, Arg.imm ab_in, Arg.var v856, ()))))
           (Expr.jump Js_866.fst
             (Arg.var v855, Arg.imm ab_in, Arg.imm false, Arg.var v856, ())))
        (Expr.jump L653
          (Arg.var v855, Arg.imm ab_in, Arg.imm false, Arg.var v856, Arg.var v857, ())))
      Blocks.nil)
    fun L853 => Expr.jump L853.fst (Arg.var nv_in, Arg.imm 0, Arg.imm 0, ())

private theorem fb_phase1_large_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {L653 : Cont [i32, Ty.bool, Ty.bool, i32, i32]}
    {hp : BitVec 64} {h : FullHdr} {Fg : List (List Nat)}
    {vals : List (BitVec 8)} {ar wsort tmk : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {mv_s unit nv_in w sz : BitVec 32} {ab_in : Bool}
    (hb : DefHdrBounds h) (hab : ab_in = false)
    (hvl : vals.length = 2 * h.max_vars.toNat) (har : ar.length = h.arena_cap.toNat)
    (hws : wsort.length = 2 * h.max_vars.toNat) (htm : tmk.length = 2 * h.max_vars.toNat)
    (hvals : DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vals)
    (hnv_mv : nv_in.toNat ≤ mv_s.toNat) (hnv_cv : nv_in.toNat ≤ h.cur_vars.toNat)
    (hcl : GateClauseOk ar h.cur_vars.toNat w.toNat)
    (hsz : sz = ar[w.toNat + 2]?.getD 0#32)
    (htreg : FbTmkReg nv_in.toNat h.cur_vars.toNat wsort tmk)
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort ⋆ array (t := i32) h.tarjan_mark tmk ⋆ R) m)
    (hL653 : ∀ (nv' u' k' : BitVec 32) (ab' sat' : Bool) (wsort' tmk' : List (BitVec 32))
      (m' : Mem 64),
      wsort'.length = 2 * h.max_vars.toNat → tmk'.length = 2 * h.max_vars.toNat →
      nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ h.cur_vars.toNat →
      FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' →
      (ab' = false → sat' = false → u'.toNat = 0 →
        ∀ q < sz.toNat,
          let ol := (ar[w.toNat + 3 + q]?.getD 0#32).toNat
          ol = unit.toNat ∨ vals[ol]?.getD 0#8 = 0xFF#8) →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆ R) m' →
      L653 (nv', ab', sat', u', k', ()) m') :
    wp Γ Q X (fbPhase1LargeExpr hp h.values h.arena h.wsort h.tarjan_mark mv_s unit nv_in ab_in
      w sz L653) m := by
  subst hab
  have har_lt64 : h.arena_cap.toNat < 2 ^ 64 := fp_lt64 hb.arena_cap_lt
  have hcv_le := hb.cur_vars_le
  have h2cv_2mv : 2 * h.cur_vars.toNat ≤ 2 * h.max_vars.toNat := Nat.mul_le_mul_left 2 hcv_le
  have hcv_2mv : h.cur_vars.toNat ≤ 2 * h.max_vars.toNat :=
    Nat.le_trans hcv_le (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  have h2cv_30 : 2 * h.cur_vars.toNat < 2 ^ 30 :=
    fp_2lt30 (Nat.lt_of_le_of_lt hcv_le hb.max_vars_lt)
  have hsz_end : w.toNat + 3 + sz.toNat ≤ ar.length := hsz.symm ▸ hcl.1
  have hlits_lt : ∀ q < sz.toNat, (ar[w.toNat + 3 + q]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
    fun q hq => hcl.2 q (hsz ▸ hq)
  dsimp only [fbPhase1LargeExpr]
  apply wp_while_state (α := BitVec 32 × BitVec 32 × BitVec 32)
    (fun st => (st.1, st.2.1, st.2.2, ())) (fun st => sz.toNat - st.2.2.toNat)
    (fun st m1 => st.2.2.toNat ≤ sz.toNat ∧ st.2.1.toNat ≤ st.2.2.toNat ∧
      st.1.toNat ≤ mv_s.toNat ∧ st.1.toNat ≤ h.cur_vars.toNat ∧
      ∃ wsort1 tmk1 : List (BitVec 32), wsort1.length = 2 * h.max_vars.toNat ∧
        tmk1.length = 2 * h.max_vars.toNat ∧ FbTmkReg st.1.toNat h.cur_vars.toNat wsort1 tmk1 ∧
        (st.2.1.toNat = 0 → ∀ q < st.2.2.toNat,
          let ol := (ar[w.toNat + 3 + q]?.getD 0#32).toNat
          ol = unit.toNat ∨ vals[ol]?.getD 0#8 = 0xFF#8) ∧
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
          array (t := i32) h.wsort wsort1 ⋆ array (t := i32) h.tarjan_mark tmk1 ⋆ R) m1)
  · intro J hJ
    exact head_wp_jump rfl rfl (hJ (nv_in, 0#32, 0#32) m
      ⟨Nat.zero_le _, Nat.zero_le _, hnv_mv, hnv_cv, wsort, tmk, hws, htm, htreg,
        fun _ _ hq => absurd hq (Nat.not_lt_zero _), hm⟩)
  · rintro J ⟨nv1, u1, k1⟩ m1 ⟨hk_le, hu_le, h1, h2, wsort1, tmk1, hws1, htm1, hreg1, hu0, hm1⟩
      hcont
    rw [Blocks.get_here]; dsimp only
    refine fp_jnz_ult rfl rfl (fun hk_lt => ?_) (fun hsz_le => head_wp_jump rfl rfl <|
      hL653 nv1 u1 k1 false false wsort1 tmk1 m1 hws1 htm1 h1 h2 hreg1
        (fun _ _ hz q hq => hu0 hz q (Nat.le_antisymm hk_le hsz_le ▸ hq)) hm1)
    have hk1 : (k1 + 1#32).toNat = k1.toNat + 1 := fb_add1_toNat hk_lt sz.isLt
    have ha_lt : w.toNat + 3 + k1.toNat < ar.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hsz_end
    have hw3_64 : (w.setWidth 64 + 3#64).toNat = w.toNat + 3 := by
      rw [fp_add64 (by
        rw [fb_zext32_toNat]
        exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (har ▸ hsz_end)) har_lt64),
        fb_zext32_toNat]; rfl
    have ha_add : (w.setWidth 64 + 3#64 + k1.setWidth 64).toNat = w.toNat + 3 + k1.toNat := by
      rw [fp_add64 (by rw [hw3_64, fb_zext32_toNat]; exact Nat.lt_trans (har ▸ ha_lt) har_lt64),
        hw3_64, fb_zext32_toNat]
    let lit_k := ar[w.toNat + 3 + k1.toNat]'ha_lt
    have hlit_get : lit_k = ar[w.toNat + 3 + k1.toNat]?.getD 0#32 := fp_getD 0#32 ha_lt
    have hlit_lt : lit_k.toNat < 2 * h.cur_vars.toNat := hlit_get.symm ▸ hlits_lt k1.toNat hk_lt
    refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
      head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_load rfl (fp_addr4 ha_add ▸ fp_ld_l hm1 fun h1' => fp_ld_l h1' fun h2' =>
        fp_ld_l h2' (fp_arr_r (t := i32) (by decide) ha_lt)) ?_
    let StepPost : BitVec 32 → BitVec 32 → Mem 64 → Prop := fun nv' u' m' =>
      nv'.toNat ≤ mv_s.toNat ∧ nv'.toNat ≤ h.cur_vars.toNat ∧ u'.toNat ≤ k1.toNat + 1 ∧
      ∃ wsort' tmk' : List (BitVec 32), wsort'.length = 2 * h.max_vars.toNat ∧
        tmk'.length = 2 * h.max_vars.toNat ∧ FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' ∧
        (u'.toNat = 0 → ∀ q < k1.toNat + 1,
          let ol := (ar[w.toNat + 3 + q]?.getD 0#32).toNat
          ol = unit.toNat ∨ vals[ol]?.getD 0#8 = 0xFF#8) ∧
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
          array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆ R) m'
    refine wp_join_group (ts := [i32, Ty.bool, Ty.bool, i32])
      (fun pl2 m' => StepPost pl2.1 pl2.2.2.2.1 m') ?_ ?_
    · rintro _ ⟨nv', _, _, u', ⟨⟩⟩ m' ⟨hn1, hn2, hu', wsort', tmk', hw', ht', hr', hu0', hm'⟩
      rw [Blocks.get_here]
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hcont (nv', u', k1 + 1#32) m' (hk1.symm ▸ fp_sub_step hk_lt)
          ⟨hk1.symm ▸ Nat.succ_le_of_lt hk_lt, hk1.symm ▸ hu', hn1, hn2,
            wsort', tmk', hw', ht', hr', hk1.symm ▸ hu0', hm'⟩
    · intro Js_866 hJs_866
      have hvl_lt : lit_k.toNat < vals.length := hvl.symm ▸ Nat.lt_of_lt_of_le hlit_lt h2cv_2mv
      have hval_get : vals[lit_k.toNat]'hvl_lt = vals[lit_k.toNat]?.getD 0#8 := fp_getD 0#8 hvl_lt
      have hdom : vals[lit_k.toNat]'hvl_lt = 0#8 ∨ vals[lit_k.toNat]'hvl_lt = 1#8 ∨
          vals[lit_k.toNat]'hvl_lt = 0xFF#8 := hval_get.symm ▸ hvals.1 lit_k.toNat hlit_lt
      refine fp_jnz_ne rfl rfl (fun _ => ?_) (fun hlit_eq => head_wp_jump rfl rfl <|
        hJs_866 (nv1, false, false, u1, ()) m1 ⟨h1, h2, Nat.le_trans hu_le (Nat.le_succ _),
          wsort1, tmk1, hws1, htm1, hreg1, fun hu1_z q hq =>
            (Nat.lt_succ_iff_lt_or_eq.mp hq).elim (hu0 hu1_z q) fun hqe =>
              Or.inl (hqe ▸ hlit_get ▸ congrArg BitVec.toNat hlit_eq), hm1⟩)
      refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_load rfl (fp_addr1 (fb_zext32_toNat lit_k) ▸ fp_ld_l hm1 fun h1' =>
          fp_ld_l h1' fun h2' => fp_ld_l h2' fun h3' =>
            fp_ld_l h3' (fp_arr_r (t := i8) (by decide) hvl_lt)) <|
        head_wp_trunc_lit (by decide) rfl <| head_wp_sext rfl (by decide) <|
        head_wp_sext rfl (by decide) <| head_wp_cmp_sgt rfl rfl <|
        head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl <|
          hL653 nv1 u1 k1 false true wsort1 tmk1 m1 hws1 htm1 h1 h2 hreg1
            (fun _ hs _ _ _ => False.elim (Bool.false_ne_true hs.symm)) hm1) (fun hnot_gt0 => ?_)
      have hnot_gt : ¬ (BitVec.slt (BitVec.signExtend 32 (BitVec.truncate 8 0#32))
          (BitVec.signExtend 32 (vals[lit_k.toNat]'hvl_lt)) = true) :=
        fun ht => Bool.false_ne_true (hnot_gt0.symm.trans ht)
      refine wp_join_group (ts := [i32, Ty.bool, i32])
        (fun pl3 m' => StepPost pl3.1 pl3.2.2.1 m') ?_ ?_
      · rintro _ ⟨nv', _, u', ⟨⟩⟩ m' hinv
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs_866 (nv', _, false, u', ()) m' hinv)
      · intro Js_1074 hJs_1074
        refine head_wp_trunc_lit (by decide) rfl <| head_wp_sext rfl (by decide) <|
          head_wp_sext rfl (by decide) <| fp_jnz_eq rfl rfl (fun _ => ?_) (fun hnot_eq0 => ?_)
        · have hu1 : (u1 + 1#32).toNat = u1.toNat + 1 :=
            fb_add1_toNat (Nat.lt_of_le_of_lt hu_le hk_lt) sz.isLt
          have hlv_cv : lit_k.toNat / 2 < h.cur_vars.toNat := Nat.div_lt_of_lt_mul hlit_lt
          have htm_lk : lit_k.toNat / 2 < tmk1.length :=
            htm1.symm ▸ Nat.lt_of_lt_of_le hlv_cv hcv_2mv
          refine head_wp_lshr_imm rfl rfl ?_
          refine wp_join_group (ts := [i32, Ty.bool]) (fun pl4 m' =>
            pl4.1.toNat ≤ mv_s.toNat ∧ pl4.1.toNat ≤ h.cur_vars.toNat ∧
            ∃ wsort' tmk' : List (BitVec 32), wsort'.length = 2 * h.max_vars.toNat ∧
              tmk'.length = 2 * h.max_vars.toNat ∧
              FbTmkReg pl4.1.toNat h.cur_vars.toNat wsort' tmk' ∧
              (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
                array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆ R) m')
            ?_ ?_
          · rintro _ ⟨nv', _, ⟨⟩⟩ m' ⟨hn1, hn2, wsort', tmk', hw', ht', hr', hm'⟩
            rw [Blocks.get_here]
            exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
              hJs_1074 (nv', _, u1 + 1#32, ()) m' ⟨hn1, hn2, hu1.symm ▸ Nat.succ_le_succ hu_le,
                wsort', tmk', hw', ht', hr',
                fun hz => absurd (hu1 ▸ hz) (Nat.succ_ne_zero _), hm'⟩
          · intro Js_1279 hJs_1279
            refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
              head_wp_load rfl (fp_addr4 ((fb_zext32_toNat _).trans (fp_shr1_32 lit_k)) ▸
                fp_ld_l hm1 (fp_arr_r (t := i32) (by decide) htm_lk)) <|
              fp_jnz_eq rfl rfl (fun htm_z0 => ?_) (fun _ => head_wp_jump rfl rfl <|
                hJs_1279 (nv1, false, ()) m1 ⟨h1, h2, wsort1, tmk1, hws1, htm1, hreg1, hm1⟩)
            refine fp_jnz_uge rfl rfl (fun _ => head_wp_jump rfl rfl <|
              hL653 nv1 u1 k1 true false wsort1 tmk1 m1 hws1 htm1 h1 h2 hreg1
                (fun ha _ _ _ _ => False.elim (Bool.false_ne_true ha.symm)) hm1)
              (fun hnv_lt_mv => ?_)
            refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
              head_wp_load rfl (fp_ld_l hm1 fun h1' => fp_ld_l h1' fun h2' => fp_ld_l h2' fun h3' =>
                fp_ld_l h3' fun h4' => fp_ld_l h4' (fp_hdr_ld_base (by decide) h.slice_cur_vars)) <|
              fp_jnz_uge rfl rfl (fun _ => head_wp_jump rfl rfl <|
                hL653 nv1 u1 k1 true false wsort1 tmk1 m1 hws1 htm1 h1 h2 hreg1
                  (fun ha _ _ _ _ => False.elim (Bool.false_ne_true ha.symm)) hm1)
              (fun hnv_lt_cv' => ?_)
            have hnv_lt_cv : nv1.toNat < h.cur_vars.toNat := fb_zext32_toNat nv1 ▸ hnv_lt_cv'
            have hnv1 : (nv1 + 1#32).toNat = nv1.toNat + 1 :=
              fb_add1_toNat hnv_lt_cv (Nat.lt_of_le_of_lt hcv_le (fp_lt32 hb.max_vars_lt))
            have hws_nv : nv1.toNat < wsort1.length :=
              hws1.symm ▸ Nat.lt_of_lt_of_le hnv_lt_cv hcv_2mv
            have htmk_z : tmk1[lit_k.toNat / 2]?.getD 0#32 = 0#32 :=
              (fp_getD 0#32 htm_lk).symm.trans htm_z0
            have hstep := fb_tmkReg_step hreg1
              (Nat.lt_of_lt_of_le hnv_lt_cv (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
              hlv_cv htmk_z hws_nv htm_lk h2cv_30
            rw [fp_ofNat_shr1 lit_k, fp_ofNat_add1 hnv1] at hstep
            refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
              head_wp_store rfl rfl (fp_addr4 (fb_zext32_toNat nv1) ▸
                fp_st_l hm1 fun h1' => fp_st_l h1' (fp_st_r _ (by decide) hws_nv)) fun m2 hm2 =>
              head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
              head_wp_add rfl rfl <| head_wp_store rfl rfl
                (fp_addr4 ((fb_zext32_toNat _).trans (fp_shr1_32 lit_k)) ▸
                  fp_st_l hm2 (fp_st_r _ (by decide) htm_lk)) fun m3 hm3 =>
              head_wp_jump rfl rfl <| hJs_1279 (nv1 + 1#32, false, ()) m3
                ⟨hnv1.symm ▸ Nat.succ_le_of_lt hnv_lt_mv, hnv1.symm ▸ Nat.succ_le_of_lt hnv_lt_cv,
                  _, _, List.length_set.trans hws1, List.length_set.trans htm1,
                  hnv1.symm ▸ hstep, hm3⟩
        · have hv255 : vals[lit_k.toNat]?.getD 0#8 = 0xFF#8 := by
            rw [← hval_get]
            rcases id hdom with h0 | h1v | h255
            · exact absurd ((fb_bv8_eq0_iff hdom).mpr h0) hnot_eq0
            · exact absurd ((fb_bv8_sgt_iff hdom).mpr h1v) hnot_gt
            · exact h255
          exact head_wp_jump rfl rfl <| hJs_1074 (nv1, false, u1, ()) m1
            ⟨h1, h2, Nat.le_trans hu_le (Nat.le_succ _), wsort1, tmk1, hws1, htm1, hreg1,
              fun hu1_z q hq => (Nat.lt_succ_iff_lt_or_eq.mp hq).elim (hu0 hu1_z q) fun hqe =>
                Or.inr (hqe ▸ hlit_get ▸ hv255), hm1⟩

/-! ## 4. Phase 1 Binary Entry Helper & Outer Scan Loop (`@L225`) -/

@[expose] public noncomputable def fbPhase1BinExpr (hp valsPtr wsortPtr tmkPtr : BitVec 64)
    (mv_s nv_in j_in w : BitVec 32) (ab_in : Bool)
    (L25 : Cont [i32, Ty.bool, Ty.bool, i32]) (Js_446 : Cont [i32, Ty.bool, Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var w, Arg.imm 2147483647, ())) fun bl =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var bl.fst, ())) fun p_17 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var valsPtr, Arg.var p_17.fst, ())) fun p_18 =>
  Expr.load i8 (Arg.var p_18.fst) fun bv =>
  Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun p_19 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var bv, ())) fun p_20 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_19.fst, ())) fun p_21 =>
  Expr.let_ (Op.mk (OpCode.cmp .slt i32 .bool rfl) (Arg.var p_20.fst, Arg.var p_21.fst, ()))
    fun p_22 =>
  Expr.jnz (Arg.var p_22.fst)
    (Expr.jump L25 (Arg.var nv_in, Arg.imm true, Arg.var ab_in, Arg.var j_in, ()))
    (Expr.group (fun _ : Tup Cont [[i32, Ty.bool]] =>
       Blocks.cons (fun pl3 : Tup Val [i32, Ty.bool] =>
         Expr.jump Js_446 (Arg.var pl3.fst, Arg.imm false, Arg.var pl3.snd.fst, ()))
       Blocks.nil)
     fun Js_656 =>
     Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun p_23 =>
     Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var bv, ())) fun p_24 =>
     Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_23.fst, ())) fun p_25 =>
     Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p_24.fst, Arg.var p_25.fst, ()))
       fun p_26 =>
     Expr.jnz (Arg.var p_26.fst)
       (Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var bl.fst, Arg.imm 1, ())) fun lv =>
        Expr.group (fun _ : Tup Cont [[i32, Ty.bool]] =>
          Blocks.cons (fun pl4 : Tup Val [i32, Ty.bool] =>
            Expr.jump Js_656.fst (Arg.var pl4.fst, Arg.var pl4.snd.fst, ()))
          Blocks.nil)
        fun Js_861 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lv.fst, ())) fun pt1 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pt1.fst, Arg.imm 4, ())) fun pt2 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var pt2.fst, ())) fun pt3 =>
        Expr.load i32 (Arg.var pt3.fst) fun tmkv =>
        Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var tmkv, Arg.imm 0, ())) fun p_27 =>
        Expr.jnz (Arg.var p_27.fst)
          (Expr.let_ (Op.mk (OpCode.cmp .uge i32 .bool rfl) (Arg.var nv_in, Arg.var mv_s, ()))
             fun p_28 =>
           Expr.jnz (Arg.var p_28.fst)
             (Expr.jump L25 (Arg.var nv_in, Arg.imm false, Arg.imm true, Arg.var j_in, ()))
             (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var nv_in, ())) fun pn1 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 776, ())) fun pn2 =>
              Expr.load i64 (Arg.var pn2.fst) fun lcv =>
              Expr.let_ (Op.mk (OpCode.cmp .uge i64 .bool rfl) (Arg.var pn1.fst, Arg.var lcv, ()))
                fun pn3 =>
              Expr.jnz (Arg.var pn3.fst)
                (Expr.jump L25 (Arg.var nv_in, Arg.imm false, Arg.imm true, Arg.var j_in, ()))
                (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var nv_in, ())) fun pw1 =>
                 Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pw1.fst, Arg.imm 4, ())) fun pw2 =>
                 Expr.let_ (Op.mk (OpCode.add i64) (Arg.var wsortPtr, Arg.var pw2.fst, ()))
                   fun pw3 =>
                 Expr.store (t := i32) (Arg.var lv.fst) (Arg.var pw3.fst)
                   (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var nv_in, Arg.imm 1, ())) fun nv1 =>
                    Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lv.fst, ())) fun pm1 =>
                    Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pm1.fst, Arg.imm 4, ())) fun pm2 =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var pm2.fst, ()))
                      fun pm3 =>
                    Expr.store (t := i32) (Arg.var nv1.fst) (Arg.var pm3.fst)
                      (Expr.jump Js_861.fst (Arg.var nv1.fst, Arg.var ab_in, ()))))))
          (Expr.jump Js_861.fst (Arg.var nv_in, Arg.var ab_in, ())))
       (Expr.jump Js_656.fst (Arg.var nv_in, Arg.var ab_in, ())))

private theorem fb_phase1_bin_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {L25 : Cont [i32, Ty.bool, Ty.bool, i32]} {Js_446 : Cont [i32, Ty.bool, Ty.bool]}
    {hp : BitVec 64} {h : FullHdr} {Fg : List (List Nat)}
    {vals : List (BitVec 8)} {wsort tmk : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {mv_s unit nv1 j1 w : BitVec 32}
    (hb : DefHdrBounds h) (hvl : vals.length = 2 * h.max_vars.toNat)
    (hws : wsort.length = 2 * h.max_vars.toNat) (htm : tmk.length = 2 * h.max_vars.toNat)
    (hvals : DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vals)
    (hnv_mv : nv1.toNat ≤ mv_s.toNat) (hnv_cv : nv1.toNat ≤ h.cur_vars.toNat)
    (htreg : FbTmkReg nv1.toNat h.cur_vars.toNat wsort tmk)
    (hbl_lt : (w &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses Fg).EntailsClause
      (cnfClause [unit.toNat, (w &&& 0x7FFFFFFF#32).toNat]))
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.wsort wsort ⋆ array (t := i32) h.tarjan_mark tmk ⋆ R) m)
    (hL25 : ∀ (nv' : BitVec 32) (ok' ab' : Bool) (wsort' tmk' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = 2 * h.max_vars.toNat → tmk'.length = 2 * h.max_vars.toNat →
      nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ h.cur_vars.toNat →
      FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' →
      (ok' = true → (cnfOfClauses Fg).EntailsClause (cnfClause [unit.toNat])) →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆ R) m' →
      L25 (nv', ok', ab', j1, ()) m')
    (hJ446 : ∀ (nv' : BitVec 32) (ab' : Bool) (wsort' tmk' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = 2 * h.max_vars.toNat → tmk'.length = 2 * h.max_vars.toNat →
      nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ h.cur_vars.toNat →
      FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆ R) m' →
      Js_446 (nv', false, ab', ()) m') :
    wp Γ Q X (fbPhase1BinExpr hp h.values h.wsort h.tarjan_mark
      mv_s nv1 j1 w false L25 Js_446) m := by
  have hcv_le := hb.cur_vars_le
  have h2cv_2mv : 2 * h.cur_vars.toNat ≤ 2 * h.max_vars.toNat := Nat.mul_le_mul_left 2 hcv_le
  have hcv_2mv : h.cur_vars.toNat ≤ 2 * h.max_vars.toNat :=
    Nat.le_trans hcv_le (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  have h2cv_30 : 2 * h.cur_vars.toNat < 2 ^ 30 :=
    fp_2lt30 (Nat.lt_of_le_of_lt hcv_le hb.max_vars_lt)
  let bl := w &&& 0x7FFFFFFF#32
  have hvl_lt : bl.toNat < vals.length := hvl.symm ▸ Nat.lt_of_lt_of_le hbl_lt h2cv_2mv
  have hval_get : vals[bl.toNat]'hvl_lt = vals[bl.toNat]?.getD 0#8 := fp_getD 0#8 hvl_lt
  have hdom : vals[bl.toNat]'hvl_lt = 0#8 ∨ vals[bl.toNat]'hvl_lt = 1#8 ∨
      vals[bl.toNat]'hvl_lt = 0xFF#8 := hval_get.symm ▸ hvals.1 bl.toNat hbl_lt
  let BinPost : Tup Val [i32, Ty.bool] → Mem 64 → Prop := fun pl m' =>
    pl.1.toNat ≤ mv_s.toNat ∧ pl.1.toNat ≤ h.cur_vars.toNat ∧
    ∃ wsort' tmk' : List (BitVec 32), wsort'.length = 2 * h.max_vars.toNat ∧
      tmk'.length = 2 * h.max_vars.toNat ∧ FbTmkReg pl.1.toNat h.cur_vars.toNat wsort' tmk' ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆ R) m'
  dsimp only [fbPhase1BinExpr]
  refine head_wp_and rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_load rfl (fp_addr1 (fb_zext32_toNat bl) ▸ fp_ld_l hm fun h1' =>
      fp_ld_l h1' fun h2' => fp_ld_l h2' (fp_arr_r (t := i8) (by decide) hvl_lt)) <|
    head_wp_trunc_lit (by decide) rfl <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_slt rfl rfl <|
    head_wp_jnz rfl (fun hslt => ?_) (fun _ => ?_)
  · have hv255 : vals[bl.toNat]?.getD 0#8 = 0xFF#8 :=
      hval_get ▸ (fb_bv8_slt_iff hdom).mp hslt
    exact head_wp_jump rfl rfl <| hL25 nv1 true false wsort tmk m hws htm hnv_mv hnv_cv htreg
      (fun _ => fb_entails_resolve_bin hent (hvals.2.2.1 bl.toNat hbl_lt hv255)) hm
  · refine wp_join_group (ts := [i32, Ty.bool]) BinPost ?_ ?_
    · rintro _ ⟨nv', ab', ⟨⟩⟩ m' ⟨hn1, hn2, ws', tm', hw', ht', hr', hm'⟩
      rw [Blocks.get_here]
      exact head_wp_jump rfl rfl (hJ446 nv' ab' ws' tm' m' hw' ht' hn1 hn2 hr' hm')
    · intro Js_656 hJs_656
      refine head_wp_trunc_lit (by decide) rfl <| head_wp_sext rfl (by decide) <|
        head_wp_sext rfl (by decide) <| fp_jnz_eq rfl rfl (fun _ => ?_)
          (fun _ => head_wp_jump rfl rfl <|
            hJs_656 (nv1, false, ()) m ⟨hnv_mv, hnv_cv, wsort, tmk, hws, htm, htreg, hm⟩)
      have hlv_cv : bl.toNat / 2 < h.cur_vars.toNat := Nat.div_lt_of_lt_mul hbl_lt
      have htm_bl : bl.toNat / 2 < tmk.length := htm.symm ▸ Nat.lt_of_lt_of_le hlv_cv hcv_2mv
      refine head_wp_lshr_imm rfl rfl ?_
      refine wp_join_group (ts := [i32, Ty.bool]) BinPost ?_ ?_
      · rintro _ ⟨nv', ab', ⟨⟩⟩ m' hinv
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs_656 (nv', ab', ()) m' hinv)
      · intro Js_861 hJs_861
        refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          head_wp_load rfl (fp_addr4 ((fb_zext32_toNat _).trans (fp_shr1_32 bl)) ▸
            fp_ld_l hm (fp_arr_r (t := i32) (by decide) htm_bl)) <|
          fp_jnz_eq rfl rfl (fun htm_z0 => ?_) (fun _ => head_wp_jump rfl rfl <|
            hJs_861 (nv1, false, ()) m ⟨hnv_mv, hnv_cv, wsort, tmk, hws, htm, htreg, hm⟩)
        refine fp_jnz_uge rfl rfl (fun _ => head_wp_jump rfl rfl <|
          hL25 nv1 false true wsort tmk m hws htm hnv_mv hnv_cv htreg
            (fun h0 => False.elim (Bool.false_ne_true h0)) hm) (fun hnv_lt_mv => ?_)
        refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
          head_wp_load rfl (fp_ld_l hm fun h1' => fp_ld_l h1' fun h2' => fp_ld_l h2' fun h3' =>
            fp_ld_l h3' (fp_hdr_ld_base (by decide) h.slice_cur_vars)) <|
          fp_jnz_uge rfl rfl (fun _ => head_wp_jump rfl rfl <|
            hL25 nv1 false true wsort tmk m hws htm hnv_mv hnv_cv htreg
              (fun h0 => False.elim (Bool.false_ne_true h0)) hm) (fun hnv_lt_cv' => ?_)
        have hnv_lt_cv : nv1.toNat < h.cur_vars.toNat := fb_zext32_toNat nv1 ▸ hnv_lt_cv'
        have hnv1 : (nv1 + 1#32).toNat = nv1.toNat + 1 :=
          fb_add1_toNat hnv_lt_cv (Nat.lt_of_le_of_lt hcv_le (fp_lt32 hb.max_vars_lt))
        have hws_nv : nv1.toNat < wsort.length := hws.symm ▸ Nat.lt_of_lt_of_le hnv_lt_cv hcv_2mv
        have htmk_z : tmk[bl.toNat / 2]?.getD 0#32 = 0#32 :=
          (fp_getD 0#32 htm_bl).symm.trans htm_z0
        have hstep := fb_tmkReg_step htreg
          (Nat.lt_of_lt_of_le hnv_lt_cv (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
          hlv_cv htmk_z hws_nv htm_bl h2cv_30
        rw [fp_ofNat_shr1 bl, fp_ofNat_add1 hnv1] at hstep
        refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          head_wp_store rfl rfl (fp_addr4 (fb_zext32_toNat nv1) ▸
            fp_st_l hm fun h1' => fp_st_l h1' (fp_st_r _ (by decide) hws_nv)) fun m1 hm1 =>
          head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
          head_wp_add rfl rfl <| head_wp_store rfl rfl
            (fp_addr4 ((fb_zext32_toNat _).trans (fp_shr1_32 bl)) ▸
              fp_st_l hm1 (fp_st_r _ (by decide) htm_bl)) fun m2 hm2 =>
          head_wp_jump rfl rfl <| hJs_861 (nv1 + 1#32, false, ()) m2
            ⟨hnv1.symm ▸ Nat.succ_le_of_lt hnv_lt_mv, hnv1.symm ▸ Nat.succ_le_of_lt hnv_lt_cv,
              _, _, List.length_set.trans hws, List.length_set.trans htm,
              hnv1.symm ▸ hstep, hm2⟩

@[expose] public noncomputable def fbPhase1LargeBranchExpr
    (hp valsPtr arPtr wsortPtr tmkPtr : BitVec 64)
    (mv_s unit v24 nv_in j_in w : BitVec 32) (ab_in : Bool)
    (L25 : Cont [i32, Ty.bool, Ty.bool, i32]) (Js_446 : Cont [i32, Ty.bool, Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var w, ())) fun p_17 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_17.fst, Arg.imm 2, ())) fun p_18 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_18.fst, Arg.imm 4, ())) fun p_19 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arPtr, Arg.var p_19.fst, ())) fun p_20 =>
  Expr.load i32 (Arg.var p_20.fst) fun sz =>
  Expr.group (fun _ : Tup Cont [[i32, Ty.bool, Ty.bool, i32, i32]] =>
    Blocks.cons (fun p653 : Tup Val [i32, Ty.bool, Ty.bool, i32, i32] =>
      Expr.jnz (Arg.var p653.snd.fst)
        (Expr.jump L25 (Arg.var p653.fst, Arg.imm false,
          Arg.var p653.snd.fst, Arg.var j_in, ()))
        (Expr.group (fun _ : Tup Cont [[Ty.bool, Ty.bool]] =>
           Blocks.cons (fun p660 : Tup Val [Ty.bool, Ty.bool] =>
             Expr.jump Js_446
               (Arg.var p653.fst, Arg.var p660.fst, Arg.var p660.snd.fst, ()))
           Blocks.nil)
         fun Js_660 =>
         Expr.jnz (Arg.var p653.snd.snd.fst)
           (Expr.jump Js_660.fst (Arg.imm false, Arg.var p653.snd.fst, ()))
           (Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl)
              (Arg.var p653.snd.snd.snd.fst, Arg.imm 0, ())) fun p_21 =>
            Expr.jnz (Arg.var p_21.fst)
              (Expr.jump L25 (Arg.var p653.fst, Arg.imm true,
                Arg.var p653.snd.fst, Arg.var j_in, ()))
              (Expr.let_ (Op.mk (OpCode.cmp .ugt i32 .bool rfl)
                 (Arg.var p653.snd.snd.snd.fst, Arg.var v24, ())) fun p_22 =>
               Expr.jnz (Arg.var p_22.fst)
                 (Expr.jump L25 (Arg.var p653.fst, Arg.imm false,
                   Arg.imm true, Arg.var j_in, ()))
                 (Expr.jump Js_660.fst
                   (Arg.imm false, Arg.var p653.snd.fst, ()))))))
    Blocks.nil)
  fun L653 =>
  fbPhase1LargeExpr hp valsPtr arPtr wsortPtr tmkPtr mv_s unit nv_in ab_in w sz L653.fst

private theorem fb_phase1_large_branch_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {L25 : Cont [i32, Ty.bool, Ty.bool, i32]} {Js_446 : Cont [i32, Ty.bool, Ty.bool]}
    {hp : BitVec 64} {h : FullHdr} {Fg : List (List Nat)}
    {vals : List (BitVec 8)} {ar wsort tmk : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {mv_s unit v24 nv1 j1 w : BitVec 32}
    (hb : DefHdrBounds h) (hvl : vals.length = 2 * h.max_vars.toNat)
    (har : ar.length = h.arena_cap.toNat) (hws : wsort.length = 2 * h.max_vars.toNat)
    (htm : tmk.length = 2 * h.max_vars.toNat)
    (hvals : DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vals)
    (hnv_mv : nv1.toNat ≤ mv_s.toNat) (hnv_cv : nv1.toNat ≤ h.cur_vars.toNat)
    (htreg : FbTmkReg nv1.toNat h.cur_vars.toNat wsort tmk)
    (hcl : GateClauseOk ar h.cur_vars.toNat w.toNat)
    (hlg : (cnfOfClauses Fg).EntailsClause (cnfClause (defArenaClauseLits ar w.toNat)))
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort ⋆ array (t := i32) h.tarjan_mark tmk ⋆ R) m)
    (hL25 : ∀ (nv' : BitVec 32) (ok' ab' : Bool) (ws' tm' : List (BitVec 32)) (m' : Mem 64),
      ws'.length = 2 * h.max_vars.toNat → tm'.length = 2 * h.max_vars.toNat →
      nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ h.cur_vars.toNat →
      FbTmkReg nv'.toNat h.cur_vars.toNat ws' tm' →
      (ok' = true → (cnfOfClauses Fg).EntailsClause (cnfClause [unit.toNat])) →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort ws' ⋆ array (t := i32) h.tarjan_mark tm' ⋆ R) m' →
      L25 (nv', ok', ab', j1, ()) m')
    (hJs : ∀ (nv' : BitVec 32) (ab' : Bool) (ws' tm' : List (BitVec 32)) (m' : Mem 64),
      ws'.length = 2 * h.max_vars.toNat → tm'.length = 2 * h.max_vars.toNat →
      nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ h.cur_vars.toNat →
      FbTmkReg nv'.toNat h.cur_vars.toNat ws' tm' →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort ws' ⋆ array (t := i32) h.tarjan_mark tm' ⋆ R) m' →
      Js_446 (nv', false, ab', ()) m') :
    wp Γ Q X (fbPhase1LargeBranchExpr hp h.values h.arena h.wsort h.tarjan_mark
      mv_s unit v24 nv1 j1 w false L25 Js_446) m := by
  have hw2_lt : w.toNat + 2 < ar.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _)
      (Nat.le_add_right _ _)) hcl.1
  have hw2_add : (w.setWidth 64 + 2#64).toNat = w.toNat + 2 := by
    rw [fp_add64 (by
      rw [fb_zext32_toNat]; exact Nat.lt_trans (har ▸ hw2_lt) (fp_lt64 hb.arena_cap_lt)),
      fb_zext32_toNat]; rfl
  dsimp only [fbPhase1LargeBranchExpr]
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| head_wp_load rfl (fp_addr4 hw2_add ▸ fp_ld_l hm fun h1' =>
      fp_ld_l h1' fun h2' => fp_ld_l h2' (fp_arr_r (t := i32) (by decide) hw2_lt)) ?_
  apply wp_unroll_group
  intro L653 hL653_raw
  have hsz_eq : ar[w.toNat + 2]'hw2_lt = ar[w.toNat + 2]?.getD 0#32 := fp_getD 0#32 hw2_lt
  refine fb_phase1_large_wp (L653 := L653) (R := R) (mv_s := mv_s) (unit := unit) (nv_in := nv1)
    (ab_in := false) (w := w) (sz := ar[w.toNat + 2]'hw2_lt)
    hb rfl hvl har hws htm hvals hnv_mv hnv_cv hcl hsz_eq htreg hm ?_
  intro nv' u' k' ab' sat' ws' tm' m' hws' htm' hn1 hn2 hr' hcov' hm'
  apply hL653_raw; rw [Blocks.get_here]
  refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl <|
    hL25 nv' false ab' ws' tm' m' hws' htm' hn1 hn2 hr'
      (fun h0 => False.elim (Bool.false_ne_true h0)) hm') (fun hab'_f => ?_)
  refine wp_join_group (ts := [Ty.bool, Ty.bool]) (fun pl m'' => pl.1 = false ∧
    ∃ ws'' tm'' : List (BitVec 32), ws''.length = 2 * h.max_vars.toNat ∧
      tm''.length = 2 * h.max_vars.toNat ∧ nv'.toNat ≤ mv_s.toNat ∧
      nv'.toNat ≤ h.cur_vars.toNat ∧ FbTmkReg nv'.toNat h.cur_vars.toNat ws'' tm'' ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort ws'' ⋆ array (t := i32) h.tarjan_mark tm'' ⋆ R) m'') ?_ ?_
  · rintro _ ⟨ok'', ab'', ⟨⟩⟩ m'' ⟨hok, ws'', tm'', hw'', ht'', h1', h2', hr'', hm''⟩
    subst hok; rw [Blocks.get_here]
    exact head_wp_jump rfl rfl (hJs nv' ab'' ws'' tm'' m'' hw'' ht'' h1' h2' hr'' hm'')
  · intro Js_660 hJs_660
    refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl <|
      hJs_660 (false, ab', ()) m' ⟨rfl, ws', tm', hws', htm', hn1, hn2, hr', hm'⟩)
      (fun hsat'_f => ?_)
    refine fp_jnz_eq rfl rfl (fun hu'_z0 => head_wp_jump rfl rfl <|
      hL25 nv' true ab' ws' tm' m' hws' htm' hn1 hn2 hr'
        (fun _ => fb_entails_large_all_false hvals hcl hlg (fun q hq =>
          hcov' hab'_f hsat'_f (congrArg BitVec.toNat hu'_z0) q (hsz_eq.symm ▸ hq))) hm')
      (fun _ => ?_)
    exact fp_jnz_ugt rfl rfl (fun _ => head_wp_jump rfl rfl <|
      hL25 nv' false true ws' tm' m' hws' htm' hn1 hn2 hr'
        (fun h0 => False.elim (Bool.false_ne_true h0)) hm')
      (fun _ => head_wp_jump rfl rfl <|
        hJs_660 (false, ab', ()) m' ⟨rfl, ws', tm', hws', htm', hn1, hn2, hr', hm'⟩)

@[expose] public noncomputable def fbPhase1Expr
    (hp valsPtr arPtr wsortPtr tmkPtr scrPtr : BitVec 64)
    (mv_s unit side_off side_cnt side_mask v24 : BitVec 32)
    (L25 : Cont [i32, Ty.bool, Ty.bool, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group (fun L225 : Tup Cont [[i32, Ty.bool, i32]] =>
    Blocks.cons (fun pl : Tup Val [i32, Ty.bool, i32] =>
      let v227 := pl.fst; let v228 := pl.snd.fst; let v229 := pl.snd.snd.fst
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var v229, Arg.var side_cnt, ()))
        fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.jnz (Arg.imm (t := Ty.bool) false)
          (Expr.jump L25 (Arg.var v227, Arg.imm false, Arg.var v228, Arg.var v229, ()))
          (Expr.jnz (Arg.var v228)
            (Expr.jump L25 (Arg.var v227, Arg.imm false, Arg.var v228, Arg.var v229, ()))
            (Expr.group (fun _ : Tup Cont [[i32, Ty.bool, Ty.bool]] =>
               Blocks.cons (fun pl1 : Tup Val [i32, Ty.bool, Ty.bool] =>
                 Expr.let_ (Op.mk (OpCode.add i32) (Arg.var v229, Arg.imm 1, ())) fun j1 =>
                 Expr.jump L225.fst (Arg.var pl1.fst, Arg.var pl1.snd.snd.fst, Arg.var j1.fst, ()))
               Blocks.nil)
             fun Js_231 =>
             Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var v229, Arg.imm 5, ())) fun p_2 =>
             Expr.let_ (Op.mk (OpCode.add i32) (Arg.var side_mask, Arg.var p_2.fst, ())) fun p_3 =>
             Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_3.fst, ())) fun p_4 =>
             Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_4.fst, Arg.imm 4, ())) fun p_5 =>
             Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_5.fst, ())) fun p_6 =>
             Expr.load i32 (Arg.var p_6.fst) fun ld =>
             Expr.let_ (Op.mk (OpCode.and i32) (Arg.var v229, Arg.imm 31, ())) fun p_7 =>
             Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld, Arg.var p_7.fst, ())) fun p_8 =>
             Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p_8.fst, Arg.imm 1, ())) fun p_9 =>
             Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var p_9.fst, Arg.imm 0, ()))
               fun p_10 =>
             Expr.jnz (Arg.var p_10.fst)
               (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var side_off, Arg.var v229, ())) fun p_11 =>
                Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_11.fst, ())) fun p_12 =>
                Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_12.fst, Arg.imm 4, ())) fun p_13 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_13.fst, ()))
                  fun p_14 =>
                Expr.load i32 (Arg.var p_14.fst) fun w =>
                Expr.group (fun _ : Tup Cont [[i32, Ty.bool, Ty.bool]] =>
                  Blocks.cons (fun pl2 : Tup Val [i32, Ty.bool, Ty.bool] =>
                    Expr.jump Js_231.fst
                      (Arg.var pl2.fst, Arg.var pl2.snd.fst, Arg.var pl2.snd.snd.fst, ()))
                  Blocks.nil)
                fun Js_446 =>
                Expr.let_ (Op.mk (OpCode.and i32) (Arg.var w, Arg.imm 2147483648, ())) fun p_15 =>
                Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl)
                  (Arg.var p_15.fst, Arg.imm 0, ())) fun p_16 =>
                Expr.jnz (Arg.var p_16.fst)
                  (fbPhase1BinExpr hp valsPtr wsortPtr tmkPtr mv_s v227 v229 w v228 L25 Js_446.fst)
                  (fbPhase1LargeBranchExpr hp valsPtr arPtr wsortPtr tmkPtr mv_s unit v24
                    v227 v229 w v228 L25 Js_446.fst))
               (Expr.jump Js_231.fst (Arg.var v227, Arg.imm false, Arg.var v228, ())))))
        (Expr.jump L25 (Arg.var v227, Arg.imm false, Arg.var v228, Arg.var v229, ())))
      Blocks.nil)
    fun L225 => Expr.jump L225.fst (Arg.imm 0, Arg.imm false, Arg.imm 0, ())

public theorem fb_phase1_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {L25 : Cont [i32, Ty.bool, Ty.bool, i32]}
    {hp : BitVec 64} {h : FullHdr} {Fg : List (List Nat)}
    {vals : List (BitVec 8)} {ar wsort tmk scr : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {mv_s unit side_off side_cnt side_mask v24 : BitVec 32}
    (hb : DefHdrBounds h)
    (hvl : vals.length = 2 * h.max_vars.toNat) (har : ar.length = h.arena_cap.toNat)
    (hws : wsort.length = 2 * h.max_vars.toNat) (htm : tmk.length = 2 * h.max_vars.toNat)
    (hscr : scr.length = h.scratch_cap.toNat)
    (hvals : DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vals)
    (htmk0 : TmkZeroArr tmk h.cur_vars.toNat) (h8k : m7DefMinCap ≤ h.scratch_cap.toNat)
    (hcnt : side_cnt.toNat ≤ m8NegOff) (hoff : side_off.toNat + side_cnt.toNat ≤ m8PosMask)
    (hmask : side_mask = 1024#32 ∨ side_mask = 1040#32 ∨
      side_mask = 4002#32 ∨ side_mask = 4066#32)
    (hcnt_m7 : (side_mask = 1024#32 ∨ side_mask = 1040#32) → side_cnt.toNat ≤ m7NegOff)
    (hent : ∀ i < side_cnt.toNat,
      DefEntryOk Fg ar h.cur_vars.toNat unit.toNat (scr[side_off.toNat + i]?.getD 0#32))
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hL25 : ∀ (nv' j' : BitVec 32) (ok' ab' : Bool) (wsort' tmk' : List (BitVec 32))
      (m' : Mem 64),
      wsort'.length = 2 * h.max_vars.toNat → tmk'.length = 2 * h.max_vars.toNat →
      nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ h.cur_vars.toNat →
      FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' →
      (ok' = true → (cnfOfClauses Fg).EntailsClause (cnfClause [unit.toNat])) →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m' →
      L25 (nv', ok', ab', j', ()) m') :
    wp Γ Q X (fbPhase1Expr hp h.values h.arena h.wsort h.tarjan_mark h.scratch_buf
      mv_s unit side_off side_cnt side_mask v24 L25) m := by
  let P1State : BitVec 32 → Mem 64 → Prop := fun nv' m' =>
    nv'.toNat ≤ mv_s.toNat ∧ nv'.toNat ≤ h.cur_vars.toNat ∧
    ∃ wsort' tmk' : List (BitVec 32), wsort'.length = 2 * h.max_vars.toNat ∧
      tmk'.length = 2 * h.max_vars.toNat ∧ FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m'
  dsimp only [fbPhase1Expr]
  apply wp_while_state (α := BitVec 32 × Bool × BitVec 32)
    (fun st => (st.1, st.2.1, st.2.2, ())) (fun st => side_cnt.toNat - st.2.2.toNat)
    (fun st m1 => st.2.2.toNat ≤ side_cnt.toNat ∧ P1State st.1 m1)
  · intro J hJ
    exact head_wp_jump rfl rfl (hJ (0#32, false, 0#32) m ⟨Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, wsort, tmk, hws, htm, fb_tmkReg_init h.cur_vars.toNat wsort tmk htmk0, hm⟩)
  · rintro J ⟨nv1, ab1, j1⟩ m1 ⟨hj_le, h1, h2, wsort1, tmk1, hws1, htm1, hreg1, hm1⟩ hcont
    rw [Blocks.get_here]; dsimp only
    refine fp_jnz_ult rfl rfl (fun hj_lt => ?_) (fun _ => head_wp_jump rfl rfl <|
      hL25 nv1 j1 false ab1 wsort1 tmk1 m1 hws1 htm1 h1 h2 hreg1
        (fun h0 => False.elim (Bool.false_ne_true h0)) hm1)
    refine head_wp_jnz rfl (fun hf => Bool.noConfusion hf) fun _ =>
      head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl <|
        hL25 nv1 j1 false ab1 wsort1 tmk1 m1 hws1 htm1 h1 h2 hreg1
          (fun h0 => False.elim (Bool.false_ne_true h0)) hm1) fun hab_f => ?_
    subst hab_f
    have hj1 : (j1 + 1#32).toNat = j1.toNat + 1 := fb_add1_toNat hj_lt side_cnt.isLt
    have hm_idx := fb_mask_widx (j := j1) hmask
      (fun hm' => Nat.lt_of_lt_of_le hj_lt (hcnt_m7 hm')) (Nat.lt_of_lt_of_le hj_lt hcnt)
    have hscr_m : (side_mask + (j1 >>> (5 : Nat))).toNat < scr.length :=
      hscr.symm ▸ Nat.lt_of_lt_of_le hm_idx (Nat.le_trans (by decide : fidK6Base ≤ m7DefMinCap) h8k)
    refine wp_join_group (ts := [i32, Ty.bool, Ty.bool]) (fun pl1 m' => P1State pl1.1 m') ?_ ?_
    · rintro _ ⟨nv', _, ab', ⟨⟩⟩ m' ⟨hn1, hn2, wsort', tmk', hw', ht', hr', hm'⟩
      rw [Blocks.get_here]
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hcont (nv', ab', j1 + 1#32) m' (hj1.symm ▸ fp_sub_step hj_lt)
          ⟨hj1.symm ▸ Nat.succ_le_of_lt hj_lt, hn1, hn2, wsort', tmk', hw', ht', hr', hm'⟩
    · intro Js_231 hJs_231
      refine head_wp_lshr_imm rfl rfl <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
        head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        head_wp_load rfl (fp_addr4 (fb_zext32_toNat _) ▸
          fp_ld_l hm1 (fp_arr_r (t := i32) (by decide) hscr_m)) <|
        head_wp_and rfl rfl <| head_wp_lshr rfl rfl <| head_wp_and rfl rfl <|
        fp_jnz_ne rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl <|
          hJs_231 (nv1, false, false, ()) m1 ⟨h1, h2, wsort1, tmk1, hws1, htm1, hreg1, hm1⟩)
      have hoff_lt : side_off.toNat + j1.toNat < m8PosMask :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) hoff
      have hoff_add : (side_off + j1).toNat = side_off.toNat + j1.toNat :=
        fp_add32 (Nat.lt_trans hoff_lt (by decide))
      have hscr_o : side_off.toNat + j1.toNat < scr.length :=
        hscr.symm ▸ Nat.lt_of_lt_of_le hoff_lt
          (Nat.le_trans (by decide : m8PosMask ≤ m7DefMinCap) h8k)
      let w := scr[side_off.toNat + j1.toNat]'hscr_o
      have hent_w : DefEntryOk Fg ar h.cur_vars.toNat unit.toNat w := by
        dsimp only [w]; rw [fp_getD 0#32 hscr_o]; exact hent j1.toNat hj_lt
      refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
        head_wp_add rfl rfl <|
        head_wp_load rfl (fp_addr4 ((fb_zext32_toNat _).trans hoff_add) ▸
          fp_ld_l hm1 (fp_arr_r (t := i32) (by decide) hscr_o)) ?_
      refine wp_join_group (ts := [i32, Ty.bool, Ty.bool]) (fun pl2 m' => P1State pl2.1 m') ?_ ?_
      · rintro _ ⟨nv', ok', ab', ⟨⟩⟩ m' hinv
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs_231 (nv', ok', ab', ()) m' hinv)
      · intro Js_446 hJs_446
        refine head_wp_and rfl rfl <| fp_jnz_ne rfl rfl (fun hw_bin => ?_) (fun hw_z => ?_)
        · have hw_bin' : (w &&& 0x80000000#32) ≠ 0#32 := hw_bin
          unfold DefEntryOk GateEntryOk at hent_w
          rw [ite_eq_left hw_bin', ite_eq_left hw_bin'] at hent_w
          exact fb_phase1_bin_wp (L25 := L25) (Js_446 := Js_446)
            (R := array (t := i32) h.arena ar ⋆ array (t := i32) h.scratch_buf scr ⋆ R)
            (mv_s := mv_s) (unit := unit) (nv1 := nv1) (j1 := j1) (w := w)
            hb hvl hws1 htm1 hvals h1 h2 hreg1 hent_w.1 hent_w.2 (fp_pull_ar_in hm1)
            (fun nv' ok' ab' ws' tm' m' hw' ht' hn1 hn2 hr' he' hm' =>
              hL25 nv' j1 ok' ab' ws' tm' m' hw' ht' hn1 hn2 hr' he' (fp_pull_ar_out hm'))
            (fun nv' ab' ws' tm' m' hw' ht' hn1 hn2 hr' hm' =>
              hJs_446 (nv', false, ab', ()) m'
                ⟨hn1, hn2, ws', tm', hw', ht', hr', fp_pull_ar_out hm'⟩)
        · have hw_nbin : ¬ ((w &&& 0x80000000#32) ≠ 0#32) := fun h => h hw_z
          unfold DefEntryOk GateEntryOk at hent_w
          rw [ite_eq_right hw_nbin, ite_eq_right hw_nbin] at hent_w
          exact fb_phase1_large_branch_wp (L25 := L25) (Js_446 := Js_446)
            (R := array (t := i32) h.scratch_buf scr ⋆ R)
            (mv_s := mv_s) (unit := unit) (v24 := v24) (nv1 := nv1) (j1 := j1) (w := w)
            hb hvl har hws1 htm1 hvals h1 h2 hreg1 hent_w.1 hent_w.2 (fp_assoc hm1)
            (fun nv' ok' ab' ws' tm' m' hw' ht' hn1 hn2 hr' he' hm' =>
              hL25 nv' j1 ok' ab' ws' tm' m' hw' ht' hn1 hn2 hr' he' (fp_unassoc hm'))
            (fun nv' ab' ws' tm' m' hw' ht' hn1 hn2 hr' hm' =>
              hJs_446 (nv', false, ab', ()) m' ⟨hn1, hn2, ws', tm', hw', ht', hr', fp_unassoc hm'⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
