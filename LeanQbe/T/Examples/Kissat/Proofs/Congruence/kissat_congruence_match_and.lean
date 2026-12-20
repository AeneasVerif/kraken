/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.MatchHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Pure `FC.Head` WP Proof of `kissat_congruence_match_and`
(`Proofs.Congruence.kissat_congruence_match_and`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Congruence LeanQbe.T.Examples.Kissat.Src.Congruence

/-! ## 0. Pure Bounds, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem ma_func_wp_congr {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private theorem ma_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem ma_z32_8 (x : BitVec 8) : (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem ma_z32_8_eq {x y : BitVec 8} (h : x.setWidth 32 = y.setWidth 32) : x = y :=
  BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat h; rwa [ma_z32_8, ma_z32_8] at this)
private theorem ma_add1_32 {x y : BitVec 32} (h : x.toNat < y.toNat) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)
private theorem ma_sub_step {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem ma_lt_2mv {x cv mv : Nat} (hx : x < 2 * cv) (hcv : cv ≤ mv) : x < 2 * mv :=
  Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left 2 hcv)
private theorem ma_shl1_64 {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem ma_addr64_4 (base idx : BitVec 64) :
    base + idx * 4 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * idx.toNat)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]
private theorem ma_addr32_4 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  ma_z64 idx ▸ ma_addr64_4 base (idx.setWidth 64)
private theorem ma_addr32_1 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [ma_z64, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
private theorem ma_addr_off1_4 (base : BitVec 64) (ent : BitVec 32) (h : ent.toNat + 1 < 2 ^ 64) :
    base + (ent.setWidth 64 + 1) * 4 = base + BitVec.ofNat 64 (i32.bytes * (ent.toNat + 1)) := by
  have heq : (ent.setWidth 64 + 1).toNat = ent.toNat + 1 := by
    rw [BitVec.toNat_add, ma_z64, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
  exact heq ▸ ma_addr64_4 base (ent.setWidth 64 + 1)
private theorem ma_addr_off2_4 (base : BitVec 64) (ent j : BitVec 32)
    (h : ent.toNat + 2 + j.toNat < 2 ^ 64) :
    base + (ent.setWidth 64 + 2 + j.setWidth 64) * 4 =
      base + BitVec.ofNat 64 (i32.bytes * (ent.toNat + 2 + j.toNat)) := by
  have he1 : (ent.setWidth 64 + 2).toNat = ent.toNat + 2 := by
    rw [BitVec.toNat_add, ma_z64, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)]
  have he2 : (ent.setWidth 64 + 2 + j.setWidth 64).toNat = ent.toNat + 2 + j.toNat := by
    rw [BitVec.toNat_add, he1, ma_z64, Nat.mod_eq_of_lt h]
  exact he2 ▸ ma_addr64_4 base (ent.setWidth 64 + 2 + j.setWidth 64)

private theorem ma_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h congMatchAndArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        (array (t := i32) h.repr vs.repr ⋆ (array (t := i8) h.values vs.values ⋆
          (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i8) h.lit_mark vs.lit_mark)))) :=
  by dsimp only [ArrSet, congMatchAndArrs, List.map, ArrSet.sepL, arrAtom]; rw [sep_emp]
private theorem ma_arrSet_upd (h : FullHdr) (vs : ArrVals)
    (repr' : List (BitVec 32)) (lm' : List (BitVec 8)) :
    ArrSet h congMatchAndArrs ((vs.set .repr repr').set .lit_mark lm') =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        (array (t := i32) h.repr repr' ⋆ (array (t := i8) h.values vs.values ⋆
          (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i8) h.lit_mark lm')))) := by
  rw [ma_arrSet_eq]; rfl

private def maHeap (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (repr' : List (BitVec 32)) (lm' : List (BitVec 8)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
    (array (t := i32) h.repr repr' ⋆ (array (t := i8) h.values vs.values ⋆
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i8) h.lit_mark lm')))) ⋆ R) m

private theorem ma_pull_repr {H S Rp Rest R : Mem 64 → Prop} :
    ((H ⋆ (S ⋆ (Rp ⋆ Rest))) ⋆ R) = (Rp ⋆ ((H ⋆ (S ⋆ Rest)) ⋆ R)) := by
  rw [← sep_assoc S Rp Rest, sep_comm S Rp, sep_assoc Rp S Rest,
    ← sep_assoc H Rp (S ⋆ Rest), sep_comm H Rp, sep_assoc Rp H (S ⋆ Rest), sep_assoc]
private theorem ma_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem ma_ld_r {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, S m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  ma_ld_l (sep_comm P S ▸ hm) hl
private theorem ma_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem ma_st_r {P S S' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, S m1 → storeOk m1 t a ∧ S' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ S') (storeMem m t a v) :=
  let ⟨hok, h'⟩ := ma_st_l (sep_comm P S ▸ hm) hs; ⟨hok, sep_comm S' P ▸ h'⟩

section HeapOps
variable {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
  {repr' : List (BitVec 32)} {lm' : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem ma_loadVal_scr {i : Nat} (hi : i < vs.scratch_buf.length)
    (hm : maHeap h hp vs repr' lm' R m) :
    loadVal m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) =
      some (vs.scratch_buf[i]'hi) :=
  ma_ld_l hm fun h1 => ma_ld_r h1 fun h2 => loadVal_array (by decide) hi h2
private theorem ma_loadVal_vals {i : Nat} (hi : i < vs.values.length)
    (hm : maHeap h hp vs repr' lm' R m) :
    loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some (vs.values[i]'hi) :=
  ma_ld_l hm fun h1 => ma_ld_r h1 fun h2 => ma_ld_r h2 fun h3 =>
    ma_ld_r h3 fun h4 => loadVal_array (by decide) hi h4
private theorem ma_loadVal_tmp {i : Nat} (hi : i < vs.tmp_lits.length)
    (hm : maHeap h hp vs repr' lm' R m) :
    loadVal m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.tmp_lits[i]'hi) :=
  ma_ld_l hm fun h1 => ma_ld_r h1 fun h2 => ma_ld_r h2 fun h3 =>
    ma_ld_r h3 fun h4 => ma_ld_r h4 fun h5 => loadVal_array (by decide) hi h5
private theorem ma_loadVal_lm {i : Nat} (hi : i < lm'.length)
    (hm : maHeap h hp vs repr' lm' R m) :
    loadVal m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) = some (lm'[i]'hi) :=
  ma_ld_l hm fun h1 => ma_ld_r h1 fun h2 => ma_ld_r h2 fun h3 =>
    ma_ld_r h3 fun h4 => ma_ld_r h4 fun h5 =>
      loadVal_array (by decide) hi (sep_comm (array (t := i32) h.tmp_lits vs.tmp_lits) _ ▸ h5)
private theorem ma_store_lm {i : Nat} (v : BitVec 8) (hi : i < lm'.length)
    (hm : maHeap h hp vs repr' lm' R m) :
    storeOk m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) ∧
    maHeap h hp vs repr' (lm'.set i v) R
      (storeMem m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) v) :=
  ma_st_l hm fun h1 => ma_st_r h1 fun h2 => ma_st_r h2 fun h3 =>
    ma_st_r h3 fun h4 => ma_st_r h4 fun h5 =>
      let ⟨hok, hs⟩ := store_array v (by decide) hi
        (sep_comm (array (t := i32) h.tmp_lits vs.tmp_lits) _ ▸ h5)
      ⟨hok, sep_comm (array (t := i8) h.lit_mark (lm'.set i v)) _ ▸ hs⟩
end HeapOps

section HeadKit
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}

private theorem ma_jnz_eq_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (.var va, (.imm vb, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem ma_jnz_eq_v {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (.var va, (.var vb, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem ma_jnz_ne_v {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (.var va, (.var vb, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem ma_jnz_ne_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (.var va, (.imm vb, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem ma_jnz_ult_v {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (.var va, (.var vb, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ma_jnz_ult_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (.var va, (.imm vb, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ma_jnz_ugt_v {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (.var va, (.var vb, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ma_jnz_ugt_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (.var va, (.imm vb, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ma_jnz_uge_v {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .uge (.bits n) .bool rfl, (.var va, (.var vb, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem ma_jnz_i8_cmp {o : CmpOp} {v : BitVec 8} {imm : BitVec 32}
    {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : o.evalBits (v.signExtend 32) ((imm.setWidth 8).signExtend 32) = true → wp Γ Q X e₁ m)
    (hF : o.evalBits (v.signExtend 32) ((imm.setWidth 8).signExtend 32) = false → wp Γ Q X e₂ m) :
    wp Γ Q X (
      .let_ ⟨.trunc 32 8, (.imm imm, ())⟩ fun z8 => .let_ ⟨.sext 8 32, (.var v, ())⟩ fun v32 =>
      .let_ ⟨.sext 8 32, (.var z8.1, ())⟩ fun z32 =>
      .let_ ⟨.cmp o i32 .bool rfl, (.var v32.1, (.var z32.1, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl hT hF
private theorem ma_jnz_u8_eq {v : BitVec 8} {imm : BitVec 32} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : v = imm.setWidth 8 → wp Γ Q X e₁ m) (hF : v ≠ imm.setWidth 8 → wp Γ Q X e₂ m) :
    wp Γ Q X (
      .let_ ⟨.trunc 32 8, (.imm imm, ())⟩ fun z8 => .let_ ⟨.zext 8 32, (.var v, ())⟩ fun v32 =>
      .let_ ⟨.zext 8 32, (.var z8.1, ())⟩ fun z32 =>
      .let_ ⟨.cmp .eq i32 .bool rfl, (.var v32.1, (.var z32.1, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_zext rfl (by decide) <| ma_jnz_eq_v
      (fun h => hT (ma_z32_8_eq h))
      (fun h => hF fun heq => h (congrArg (BitVec.setWidth 32) heq))
private theorem ma_wp_ldHdr {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {repr' : List (BitVec 32)} {lm' : List (BitVec 8)} {R : Mem 64 → Prop}
    {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : maHeap h hp vs repr' lm' R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, (.imm (BitVec.ofNat 64 off), ()))⟩ fun p =>
      .load i64 (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp
  have hm1 := sep_assoc (Eq (h.At hp)) _ R ▸ (show (Eq (h.At hp) ⋆ _ ⋆ R) m from hm)
  change (bytes hp h.toBytes ⋆ _) m at hm1
  rw [hsp, sep_assoc] at hm1
  exact wp_load_cell64 hm1 hk
private theorem ma_wp_ld32 {arr : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont [.bool]}
    (hl : loadVal m i32 (arr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (
      .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun i64v =>
      .let_ ⟨.mul i64, (.var i64v.1, (.imm 4, ()))⟩ fun off =>
      .let_ ⟨.add i64, (.var arr, (.var off.1, ()))⟩ fun p => .load i32 (.var p.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (by dsimp only [Arg.val]; rw [ma_addr32_4]; exact hl) hk
private theorem ma_wp_ldScr2 {arr : BitVec 64} {ent j : BitVec 32} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont [.bool]} (hsum : ent.toNat + 2 + j.toNat < 2 ^ 64)
    (hl : loadVal m i32 (arr + BitVec.ofNat 64 (i32.bytes * (ent.toNat + 2 + j.toNat))) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (
      .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun e0 =>
      .let_ ⟨.add i64, (.var e0.1, (.imm 2, ()))⟩ fun e1 =>
      .let_ ⟨.zext 32 64, (.var j, ())⟩ fun j0 =>
      .let_ ⟨.add i64, (.var e1.1, (.var j0.1, ()))⟩ fun e2 =>
      .let_ ⟨.mul i64, (.var e2.1, (.imm 4, ()))⟩ fun e3 =>
      .let_ ⟨.add i64, (.var arr, (.var e3.1, ()))⟩ fun e4 => .load i32 (.var e4.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (by dsimp only [Arg.val]; rw [ma_addr_off2_4 arr ent j hsum]; exact hl) hk
private theorem ma_wp_ld8 {arr : BitVec 64} {idx : BitVec 32} {v : BitVec 8}
    {k : BitVec 8 → Expr Val Cont [.bool]}
    (hl : loadVal m i8 (arr + BitVec.ofNat 64 (i8.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (
      .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun i64v =>
      .let_ ⟨.add i64, (.var arr, (.var i64v.1, ()))⟩ fun p => .load i8 (.var p.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_load rfl (by dsimp only [Arg.val]; rw [ma_addr32_1]; exact hl) hk
private theorem ma_wp_stLm {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {repr' : List (BitVec 32)} {lm' : List (BitVec 8)} {R : Mem 64 → Prop}
    {idx imm : BitVec 32} {k : Expr Val Cont [.bool]} (hi : idx.toNat < lm'.length)
    (hm : maHeap h hp vs repr' lm' R m)
    (hk : ∀ m', maHeap h hp vs repr' (lm'.set idx.toNat (imm.setWidth 8)) R m' → wp Γ Q X k m') :
    wp Γ Q X (
      .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun i64v =>
      .let_ ⟨.add i64, (.var h.lit_mark, (.var i64v.1, ()))⟩ fun p =>
      .let_ ⟨.trunc 32 8, (.imm imm, ())⟩ fun v8 =>
      .store (t := i8) (.var v8.1) (.var p.1) k) m :=
  let hs := ma_store_lm (imm.setWidth 8) hi hm
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    ⟨by dsimp only [Arg.val]; rw [ma_addr32_1]; exact hs.1,
      hk _ (by dsimp only [Arg.val]; rw [ma_addr32_1]; exact hs.2)⟩

private theorem ma_wp_clear_lm {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {repr' : List (BitVec 32)} {lm0 : List (BitVec 8)} {R : Mem 64 → Prop} {lim : BitVec 32}
    {ek : Expr Val Cont [.bool]} (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hlim_tl : lim.toNat ≤ vs.tmp_lits.length) (hlml : lm0.length = 2 * h.max_vars.toNat)
    (hnz0 : ∀ y, lm0[y]?.getD 0#8 ≠ 0#8 →
      ∃ p, p < lim.toNat ∧ (vs.tmp_lits[p]?.getD 0#32).toNat = y ∧ y < 2 * h.cur_vars.toNat)
    (hlt0 : ∀ p, p < lim.toNat → (vs.tmp_lits[p]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm0 : maHeap h hp vs repr' lm0 R m)
    (hdone : ∀ lm' m', lm'.length = 2 * h.max_vars.toNat → CongLitMarksClear h.max_vars.toNat lm' →
      maHeap h hp vs repr' lm' R m' → wp Γ Q X ek m') :
    wp Γ Q X (
      .group (sig := [[i32]]) (fun Jc => .cons (fun pc =>
        .let_ ⟨.cmp .ult i32 .bool rfl, (.var pc.1, (.var lim, ()))⟩ fun cc =>
        .jnz (.var cc.1) (
          .let_ ⟨.zext 32 64, (.var pc.1, ())⟩ fun c64 =>
          .let_ ⟨.mul i64, (.var c64.1, (.imm 4, ()))⟩ fun coff =>
          .let_ ⟨.add i64, (.var h.tmp_lits, (.var coff.1, ()))⟩ fun ctp =>
          .load i32 (.var ctp.1) fun cld =>
          .let_ ⟨.zext 32 64, (.var cld, ())⟩ fun cld64 =>
          .let_ ⟨.add i64, (.var h.lit_mark, (.var cld64.1, ()))⟩ fun clp =>
          .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8 =>
          .store (.var z8.1) (.var clp.1) (
            .let_ ⟨.add i32, (.var pc.1, (.imm 1, ()))⟩ fun c1 => .jump Jc.1 (.var c1.1, ()))
        ) ek) .nil) fun Jc => .jump Jc.1 (.imm 0, ())) m :=
  wp_while_state1 (α := BitVec 32) id (fun c => lim.toNat - c.toNat)
    (fun c mc => c.toNat ≤ lim.toNat ∧ ∃ lmc : List (BitVec 8),
      lmc.length = 2 * h.max_vars.toNat ∧
      (∀ y, lmc[y]?.getD 0#8 ≠ 0#8 →
        ∃ p, c.toNat ≤ p ∧ p < lim.toNat ∧
          (vs.tmp_lits[p]?.getD 0#32).toNat = y ∧ y < 2 * h.cur_vars.toNat) ∧
      maHeap h hp vs repr' lmc R mc)
    (fun _ hJc => head_wp_jump rfl rfl <| hJc 0#32 m
      ⟨Nat.zero_le _, lm0, hlml, fun y hy =>
        let ⟨p, hp, hpy, hyl⟩ := hnz0 y hy; ⟨p, Nat.zero_le _, hp, hpy, hyl⟩, hm0⟩)
    fun _ c mc ⟨hc_le, lmc, hlmlc, hnzc, hmc⟩ ihc => by
      dsimp only [id]
      refine ma_jnz_ult_v (fun hc_lt => ?_) fun hc_ge => by
        have hc_eq : c.toNat = lim.toNat := Nat.le_antisymm hc_le hc_ge
        rw [hc_eq] at hnzc
        have hclr := mh_congLitMarksClear_of_clear (mv := h.max_vars.toNat) fun y hy =>
          let ⟨p, hp1, hp2, _, hyl⟩ := hnzc y hy; ⟨p, hp1, hp2, ma_lt_2mv hyl hcv_le⟩
        exact hdone lmc mc hlmlc hclr hmc
      have hc_tl : c.toNat < vs.tmp_lits.length := Nat.lt_of_lt_of_le hc_lt hlim_tl
      have hval_lt : (vs.tmp_lits[c.toNat]'hc_tl).toNat < 2 * h.cur_vars.toNat := by
        have q := hlt0 c.toNat hc_lt
        rwa [List.getElem?_eq_getElem hc_tl, Option.getD_some] at q
      have hval_lm : (vs.tmp_lits[c.toNat]'hc_tl).toNat < lmc.length :=
        hlmlc.symm ▸ ma_lt_2mv hval_lt hcv_le
      have hc1 := ma_add1_32 hc_lt
      refine ma_wp_ld32 (ma_loadVal_tmp hc_tl hmc) <| ma_wp_stLm hval_lm hmc
        fun m_c hm_c => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          ihc (c + 1#32) m_c (hc1.symm ▸ ma_sub_step hc_lt)
            ⟨hc1.symm ▸ Nat.succ_le_of_lt hc_lt, lmc.set (vs.tmp_lits[c.toNat]'hc_tl).toNat 0#8,
              by rw [List.length_set, hlmlc], fun y hy => ?_, hm_c⟩
      have hy' : (lmc.set (vs.tmp_lits[c.toNat]?.getD 0#32).toNat 0#8)[y]?.getD 0#8 ≠ 0#8 := by
        rw [List.getElem?_eq_getElem hc_tl, Option.getD_some]; exact hy
      obtain ⟨p, hp1, hp2, hpy, _⟩ := mh_clear_lm_nz_step hc_lt
        (by rw [List.getElem?_eq_getElem hc_tl, Option.getD_some]; exact hval_lm)
        (fun z hz => let ⟨q, hq1, hq2, hqz, hzl⟩ := hnzc z hz
          ⟨q, hq1, hq2, hqz, hlmlc.symm ▸ ma_lt_2mv hzl hcv_le⟩) hy'
      exact ⟨p, hc1.symm ▸ hp1, hp2, hpy, hpy ▸ hlt0 p hp2⟩

end HeadKit

/-! ## 1. Loop Invariants & Step Lemmas -/

private def maLoop1Inv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (ua : BitVec 32)
    (R : Mem 64 → Prop) (marked k : BitVec 32) (m1 : Mem 64) : Prop :=
  k.toNat ≤ ua.toNat ∧ marked.toNat ≤ k.toNat ∧
  ∃ lm1 : List (BitVec 8),
    lm1.length = 2 * h.max_vars.toNat ∧
    (∀ x, x < 2 * h.max_vars.toNat → lm1[x]?.getD 0#8 = 0#8 ∨ lm1[x]?.getD 0#8 = 1#8) ∧
    (∀ x, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ p, p < k.toNat ∧ (vs.tmp_lits[p]?.getD 0#32).toNat = x ∧ x < 2 * h.cur_vars.toNat) ∧
    (∀ p, p < k.toNat → (vs.tmp_lits[p]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      lm1[(vs.tmp_lits[p]?.getD 0#32).toNat]?.getD 0#8 = 1#8) ∧
    mhLmCount lm1 (2 * h.cur_vars.toNat) 1#8 = marked.toNat ∧
    maHeap h hp vs vs.repr lm1 R m1

private def maLoop2Inv (F_cur : List (List Nat)) (h : FullHdr) (hp : BitVec 64)
    (vs : ArrVals) (scr0 : List (BitVec 32)) (ent ua marked mword : BitVec 32)
    (R : Mem 64 → Prop) (cnt j : BitVec 32) (mc : Mem 64) : Prop :=
  cnt.toNat ≤ marked.toNat ∧ j.toNat ≤ congGateArity mword ∧
  ∃ (repr2 : List (BitVec 32)) (lm2 : List (BitVec 8)),
    repr2.length = 2 * h.max_vars.toNat ∧ lm2.length = 2 * h.max_vars.toNat ∧
    CongReprInv F_cur (2 * h.cur_vars.toNat) repr2 ∧
    mhLmCount lm2 (2 * h.cur_vars.toNat) 1#8 + cnt.toNat = marked.toNat ∧
    (∀ x, x < 2 * h.max_vars.toNat →
      lm2[x]?.getD 0#8 = 0#8 ∨ lm2[x]?.getD 0#8 = 1#8 ∨ lm2[x]?.getD 0#8 = 2#8) ∧
    (∀ x, lm2[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, k < ua.toNat ∧ (vs.tmp_lits[k]?.getD 0#32).toNat = x) ∧
    (∀ k, k < ua.toNat → (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (lm2[(vs.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
       lm2[(vs.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 2#8)) ∧
    (∀ idx, idx < j.toNat → ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      evalLitVal α (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat = true ∨
      ∃ k, k < ua.toNat ∧ LitEquiv (cnfOfClauses F_cur)
        (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat (vs.tmp_lits[k]?.getD 0#32).toNat) ∧
    (∀ x, x < 2 * h.cur_vars.toNat → lm2[x]?.getD 0#8 = 2#8 →
      ∃ idx, idx < congGateArity mword ∧ LitEquiv (cnfOfClauses F_cur)
        (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat x) ∧
    maHeap h hp vs repr2 lm2 R mc

private def maLoop2Post (F_cur : List (List Nat)) (h : FullHdr) (hp : BitVec 64)
    (vs : ArrVals) (scr0 : List (BitVec 32)) (ent ua marked mword : BitVec 32)
    (R : Mem 64 → Prop) (ok : Bool) (cnt : BitVec 32) (mc : Mem 64) : Prop :=
  ∃ (repr2 : List (BitVec 32)) (lm2 : List (BitVec 8)),
    repr2.length = 2 * h.max_vars.toNat ∧ lm2.length = 2 * h.max_vars.toNat ∧
    CongReprInv F_cur (2 * h.cur_vars.toNat) repr2 ∧
    (∀ x, lm2[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, k < ua.toNat ∧ (vs.tmp_lits[k]?.getD 0#32).toNat = x) ∧
    (ok = true →
      mhLmCount lm2 (2 * h.cur_vars.toNat) 1#8 + cnt.toNat = marked.toNat ∧
      (∀ idx, idx < congGateArity mword → ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
        evalLitVal α (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat = true ∨
        ∃ k, k < ua.toNat ∧ LitEquiv (cnfOfClauses F_cur)
          (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat (vs.tmp_lits[k]?.getD 0#32).toNat) ∧
      (∀ x, x < 2 * h.cur_vars.toNat → lm2[x]?.getD 0#8 = 2#8 →
        ∃ idx, idx < congGateArity mword ∧ LitEquiv (cnfOfClauses F_cur)
          (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat x) ∧
      (∀ k, k < ua.toNat → (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        (lm2[(vs.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
         lm2[(vs.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 2#8))) ∧
    maHeap h hp vs repr2 lm2 R mc

private theorem ma_loop1_mark_step {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {ua marked k : BitVec 32} {R : Mem 64 → Prop} {lm1 : List (BitVec 8)} {m' : Mem 64}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hk_lt : k.toNat < ua.toNat)
    (hua_le : ua.toNat ≤ h.cur_vars.toNat)
    (hlml1 : lm1.length = 2 * h.max_vars.toNat) (hk_tl : k.toNat < vs.tmp_lits.length)
    (hl_lt : (vs.tmp_lits[k.toNat]'hk_tl).toNat < 2 * h.cur_vars.toNat)
    (hl_lm : (vs.tmp_lits[k.toNat]'hk_tl).toNat < lm1.length)
    (hl0_raw : lm1[(vs.tmp_lits[k.toNat]'hk_tl).toNat]'hl_lm = 0#8)
    (hcnt1 : mhLmCount lm1 (2 * h.cur_vars.toNat) 1#8 = marked.toNat)
    (hdom1 : ∀ x, x < 2 * h.max_vars.toNat → lm1[x]?.getD 0#8 = 0#8 ∨ lm1[x]?.getD 0#8 = 1#8)
    (hnz1 : ∀ x, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ p, p < k.toNat ∧ (vs.tmp_lits[p]?.getD 0#32).toNat = x ∧ x < 2 * h.cur_vars.toNat)
    (htmp1 : ∀ p, p < k.toNat → (vs.tmp_lits[p]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      lm1[(vs.tmp_lits[p]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hmr_le : marked.toNat ≤ k.toNat)
    (hm' : maHeap h hp vs vs.repr (lm1.set (vs.tmp_lits[k.toNat]'hk_tl).toNat 1#8) R m') :
    maLoop1Inv h hp vs ua R (marked + 1#32) (k + 1#32) m' := by
  have hk1 := ma_add1_32 hk_lt
  have hmk1 := ma_add1_32 (Nat.lt_of_le_of_lt hmr_le hk_lt)
  have hl0 : lm1[(vs.tmp_lits[k.toNat]'hk_tl).toNat]?.getD 0#8 = 0#8 := by
    rw [List.getElem?_eq_getElem hl_lm, Option.getD_some]; exact hl0_raw
  have hstep := mh_andMatch_loop1_mark_inv hlml1 hcv_le (Nat.lt_of_lt_of_le hk_lt hua_le) hl_lt
    (by rw [List.getElem?_eq_getElem hk_tl, Option.getD_some]) hl0 hcnt1 hdom1 hnz1 htmp1
  refine ⟨hk1.symm ▸ Nat.succ_le_of_lt hk_lt, hmk1.symm ▸ hk1.symm ▸ Nat.add_le_add_right hmr_le 1,
    lm1.set (vs.tmp_lits[k.toNat]'hk_tl).toNat 1#8, by rw [List.length_set, hlml1], hstep.1,
    fun x hx => let ⟨p, hp, hpx⟩ := hstep.2.1 x hx; ⟨p, hk1.symm ▸ hp, hpx⟩,
    fun p hp => hstep.2.2.1 p (hk1 ▸ hp), by rw [hstep.2.2.2, hmk1], hm'⟩

private theorem ma_loop1_nomark_step {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {ua marked k : BitVec 32} {R : Mem 64 → Prop} {lm1 : List (BitVec 8)} {m' : Mem 64}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hk_lt : k.toNat < ua.toNat)
    (hlml1 : lm1.length = 2 * h.max_vars.toNat) (hk_tl : k.toNat < vs.tmp_lits.length)
    (hl_lt : (vs.tmp_lits[k.toNat]'hk_tl).toNat < 2 * h.cur_vars.toNat)
    (hl_lm : (vs.tmp_lits[k.toNat]'hk_tl).toNat < lm1.length)
    (hne0 : lm1[(vs.tmp_lits[k.toNat]'hk_tl).toNat]'hl_lm ≠ 0#8)
    (hcnt1 : mhLmCount lm1 (2 * h.cur_vars.toNat) 1#8 = marked.toNat)
    (hdom1 : ∀ x, x < 2 * h.max_vars.toNat → lm1[x]?.getD 0#8 = 0#8 ∨ lm1[x]?.getD 0#8 = 1#8)
    (hnz1 : ∀ x, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ p, p < k.toNat ∧ (vs.tmp_lits[p]?.getD 0#32).toNat = x ∧ x < 2 * h.cur_vars.toNat)
    (htmp1 : ∀ p, p < k.toNat → (vs.tmp_lits[p]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      lm1[(vs.tmp_lits[p]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hmr_le : marked.toNat ≤ k.toNat) (hm' : maHeap h hp vs vs.repr lm1 R m') :
    maLoop1Inv h hp vs ua R marked (k + 1#32) m' := by
  have hk1 := ma_add1_32 hk_lt
  refine ⟨hk1.symm ▸ Nat.succ_le_of_lt hk_lt,
    hk1.symm ▸ Nat.le_trans hmr_le (Nat.le_succ _), lm1, hlml1, hdom1,
    fun x hx => let ⟨p, hp, hpx⟩ := hnz1 x hx; ⟨p, hk1.symm ▸ Nat.lt_succ_of_lt hp, hpx⟩,
    fun p hp => ?_, hcnt1, hm'⟩
  rw [hk1] at hp
  rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
  · exact htmp1 p hlt
  · refine ⟨by rw [List.getElem?_eq_getElem hk_tl, Option.getD_some]; exact hl_lt, ?_⟩
    rcases hdom1 (vs.tmp_lits[k.toNat]'hk_tl).toNat (ma_lt_2mv hl_lt hcv_le) with h0 | h1
    · rw [List.getElem?_eq_getElem hl_lm, Option.getD_some] at h0; exact absurd h0 hne0
    · rwa [List.getElem?_eq_getElem hk_tl, Option.getD_some]

/-! ## 2. Raw-Mode Structural Match (`raw = true`) -/

private theorem ma_raw_true_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr0 : List (BitVec 32)} {g_len eff_arity : Nat} {ent ua ea_bv lhs mword : BitVec 32}
    {R : Mem 64 → Prop} {mj : Mem 64}
    (hcv_bd : 2 * h.cur_vars.toNat < (0xFFFFFFFF#32).toNat)
    (hsc_bd : h.scratch_cap.toNat < dimacsBound)
    (hsl : vs.scratch_buf.length = h.scratch_cap.toNat) (hg_le : g_len ≤ h.scratch_cap.toNat)
    (htl : vs.tmp_lits.length = h.max_vars.toNat) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hua_le : ua.toNat ≤ h.cur_vars.toNat) (hua_ar : ua.toNat ≤ congGateArity mword)
    (hea_eq : ea_bv.toNat = congGateArity mword)
    (hge_g : ent.toNat + 2 + congGateArity mword ≤ g_len)
    (hscr_len : ent.toNat + 2 + congGateArity mword ≤ scr0.length)
    (hlhs : scr0[ent.toNat]? = some lhs)
    (hscr_eq : ∀ idx < g_len, vs.scratch_buf[idx]? = scr0[idx]?)
    (heff_ge2 : 2 ≤ eff_arity) (heff_le : eff_arity ≤ congGateArity mword)
    (heff_term : eff_arity < congGateArity mword →
      scr0[ent.toNat + 2 + eff_arity]? = some 0xFFFFFFFF#32)
    (heff_rhs : ∀ k < eff_arity, ∃ r : BitVec 32,
      scr0[ent.toNat + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧ r.toNat < 2 * h.cur_vars.toNat)
    (hand : AndGateDef (cnfOfClauses F_cur) lhs.toNat
      (((scr0.drop (ent.toNat + 2)).take eff_arity).map BitVec.toNat))
    (htmp_lt : ∀ k < ua.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm0 : maHeap h hp vs vs.repr vs.lit_mark R mj)
    (hfail : ∀ m', maHeap h hp vs vs.repr vs.lit_mark R m' → Q (false, ()) m')
    (hsucc : ∀ m',
      (∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
        evalLitVal α (scr0[ent.toNat]?.getD 0#32).toNat =
          (List.range ua.toNat).all fun k => evalLitVal α (vs.tmp_lits[k]?.getD 0#32).toNat) →
      maHeap h hp vs vs.repr vs.lit_mark R m' → Q (true, ()) m') :
    wp Γ Q X (
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
      .group (sig := [[i32]]) (fun Jl => .cons (fun j =>
      .let_ ⟨.cmp .ult i32 .bool rfl, (.var j.1, (.var ua, ()))⟩ fun cj =>
      .jnz (.var cj.1) (
        .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun e0 =>
        .let_ ⟨.add i64, (.var e0.1, (.imm 2, ()))⟩ fun e1 =>
        .let_ ⟨.zext 32 64, (.var j.1, ())⟩ fun j0 =>
        .let_ ⟨.add i64, (.var e1.1, (.var j0.1, ()))⟩ fun e2 =>
        .let_ ⟨.mul i64, (.var e2.1, (.imm 4, ()))⟩ fun e3 =>
        .let_ ⟨.add i64, (.var h.scratch_buf, (.var e3.1, ()))⟩ fun e4 =>
        .load i32 (.var e4.1) fun ld_s =>
        .let_ ⟨.zext 32 64, (.var j.1, ())⟩ fun j1 =>
        .let_ ⟨.mul i64, (.var j1.1, (.imm 4, ()))⟩ fun t0 =>
        .let_ ⟨.add i64, (.var h.tmp_lits, (.var t0.1, ()))⟩ fun t1 =>
        .load i32 (.var t1.1) fun ld_t =>
        .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld_s, (.var ld_t, ()))⟩ fun cne =>
        .jnz (.var cne.1) (.ret (.imm false, ())) (
          .let_ ⟨.add i32, (.var j.1, (.imm 1, ()))⟩ fun j2 => .jump Jl.1 (.var j2.1, ()))
      ) (.ret (.imm true, ()))) .nil) fun Jl => .jump Jl.1 (.imm 0, ())) .nil) fun Js =>
      .let_ ⟨.cmp .ult i32 .bool rfl, (.var ua, (.var ea_bv, ()))⟩ fun c1 =>
      .jnz (.var c1.1) (
        .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun e0 =>
        .let_ ⟨.add i64, (.var e0.1, (.imm 2, ()))⟩ fun e1 =>
        .let_ ⟨.zext 32 64, (.var ua, ())⟩ fun u0 =>
        .let_ ⟨.add i64, (.var e1.1, (.var u0.1, ()))⟩ fun e2 =>
        .let_ ⟨.mul i64, (.var e2.1, (.imm 4, ()))⟩ fun e3 =>
        .let_ ⟨.add i64, (.var h.scratch_buf, (.var e3.1, ()))⟩ fun e4 =>
        .load i32 (.var e4.1) fun ld =>
        .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld, (.imm 4294967295, ()))⟩ fun c2 =>
        .jnz (.var c2.1) (.ret (.imm false, ())) (.jump Js.1 ())
      ) (.jump Js.1 ())) mj := by
  have hsc_lt64 : h.scratch_cap.toNat < 2 ^ 64 := Nat.lt_trans hsc_bd (by decide)
  have hua_tl : ua.toNat ≤ vs.tmp_lits.length := htl.symm ▸ Nat.le_trans hua_le hcv_le
  refine wp_join_state_pure (α := Unit) (fun _ => ())
    (fun _ => ua.toNat < congGateArity mword →
      scr0[ent.toNat + 2 + ua.toNat]? = some 0xFFFFFFFF#32) ?_ ?_
  · intro _ _ hua_term
    refine wp_while_state_pure (α := BitVec 32) (fun j => (j, ())) (fun j => ua.toNat - j.toNat)
      (fun j => j.toNat ≤ ua.toNat ∧ ∀ idx < j.toNat,
        scr0[ent.toNat + 2 + idx]?.getD 0#32 = vs.tmp_lits[idx]?.getD 0#32)
      (fun _ hJ => head_wp_jump rfl rfl
        (hJ 0#32 ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩))
      fun _ j ⟨hj_le, hmatch⟩ ihj => ma_jnz_ult_v (fun hj_lt => by
        have hj_g : ent.toNat + 2 + j.toNat < g_len :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hj_lt hua_ar) _) hge_g
        have hj_sc : ent.toNat + 2 + j.toNat < vs.scratch_buf.length :=
          hsl.symm ▸ Nat.lt_of_lt_of_le hj_g hg_le
        have hj_lt64 : ent.toNat + 2 + j.toNat < 2 ^ 64 := Nat.lt_trans (hsl ▸ hj_sc) hsc_lt64
        have hj_tl : j.toNat < vs.tmp_lits.length := Nat.lt_of_lt_of_le hj_lt hua_tl
        have hj1 := ma_add1_32 hj_lt
        refine ma_wp_ldScr2 hj_lt64 (ma_loadVal_scr hj_sc hm0) <|
          ma_wp_ld32 (ma_loadVal_tmp hj_tl hm0) <| ma_jnz_ne_v
            (fun _ => head_wp_ret rfl (hfail mj hm0)) fun heq =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            ihj (j + 1#32) (hj1.symm ▸ ma_sub_step hj_lt)
              ⟨hj1.symm ▸ Nat.succ_le_of_lt hj_lt, fun idx hidx => ?_⟩
        rw [hj1] at hidx
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
        · exact hmatch idx hlt
        · rw [← hscr_eq (ent.toNat + 2 + j.toNat) hj_g, List.getElem?_eq_getElem hj_sc,
            List.getElem?_eq_getElem hj_tl, Option.getD_some, Option.getD_some]; exact heq)
      fun hj_ge => by
        have hj_eq : j.toNat = ua.toNat := Nat.le_antisymm hj_le hj_ge
        rw [hj_eq] at hmatch
        have hua_scr : ent.toNat + 2 + ua.toNat ≤ scr0.length :=
          Nat.le_trans (Nat.add_le_add_left hua_ar _) hscr_len
        have hpost := mh_andMatch_raw_post hcv_bd heff_ge2 heff_le hua_ar hua_scr hua_term
          heff_term heff_rhs htmp_lt hmatch hand
        exact head_wp_ret rfl <| hsucc mj (fun α hα => by
          rw [hlhs, Option.getD_some]; exact hpost.2.2 α hα) hm0
  · intro _ hJs
    refine ma_jnz_ult_v (fun hlt => ?_) fun hge =>
      head_wp_jump rfl rfl (hJs () fun hlt => absurd (hea_eq ▸ hlt) (Nat.not_lt.mpr hge))
    have hua_g : ent.toNat + 2 + ua.toNat < g_len :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hea_eq ▸ hlt) _) hge_g
    have hua_sc : ent.toNat + 2 + ua.toNat < vs.scratch_buf.length :=
      hsl.symm ▸ Nat.lt_of_lt_of_le hua_g hg_le
    refine ma_wp_ldScr2 (Nat.lt_trans (hsl ▸ hua_sc) hsc_lt64) (ma_loadVal_scr hua_sc hm0) <|
      ma_jnz_ne_i (fun _ => head_wp_ret rfl (hfail mj hm0)) fun heq =>
        head_wp_jump rfl rfl <| hJs () fun _ => by
          rw [← hscr_eq (ent.toNat + 2 + ua.toNat) hua_g, List.getElem?_eq_getElem hua_sc]
          exact congrArg some heq

/-! ## 3. Congruence-Mode Gate Matching Loop (`ma_loop2_wp`) -/

private theorem ma_loop2_wp {Γ : Env}
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {Q : Post [.bool]} {X : XPost} {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {scr0 : List (BitVec 32)} {g_len : Nat}
    {ent ua marked mword ea_bv : BitVec 32}
    {lm1 : List (BitVec 8)} {R : Mem 64 → Prop} {ml : Mem 64}
    {J2 : Cont [.bool, i32, i32]}
    (hJ2 : ∀ ok cnt j m, maLoop2Post F_cur h hp vs scr0 ent ua marked mword R ok cnt m →
      J2 (ok, cnt, j, ()) m)
    (hsc_bd : h.scratch_cap.toNat < dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hrl : vs.repr.length = 2 * h.max_vars.toNat)
    (hvl : vs.values.length = 2 * h.max_vars.toNat)
    (hsl : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hrepr : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hvals : CongValsSound F_cur h.cur_vars.toNat vs.values)
    (hg_le : g_len ≤ h.scratch_cap.toNat)
    (hge_g : ent.toNat + 2 + congGateArity mword ≤ g_len)
    (hea_eq : ea_bv.toNat = congGateArity mword)
    (hscr_eq : ∀ idx < g_len, vs.scratch_buf[idx]? = scr0[idx]?)
    (hrhs : ∀ k < congGateArity mword, ∃ r : BitVec 32,
      scr0[ent.toNat + 2 + k]? = some r ∧ r.toNat < 2 * h.cur_vars.toNat)
    (hlml1 : lm1.length = 2 * h.max_vars.toNat)
    (hdom1 : ∀ x, x < 2 * h.max_vars.toNat → lm1[x]?.getD 0#8 = 0#8 ∨ lm1[x]?.getD 0#8 = 1#8)
    (hnz1 : ∀ x, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ p, p < ua.toNat ∧ (vs.tmp_lits[p]?.getD 0#32).toNat = x ∧ x < 2 * h.cur_vars.toNat)
    (htmp1 : ∀ p, p < ua.toNat → (vs.tmp_lits[p]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      lm1[(vs.tmp_lits[p]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hcnt1 : mhLmCount lm1 (2 * h.cur_vars.toNat) 1#8 = marked.toNat)
    (hml : maHeap h hp vs vs.repr lm1 R ml) :
    wp Γ Q X (
      .group (sig := [[i32, i32]]) (fun Jw => .cons (fun p =>
        .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.2.1, (.var ea_bv, ()))⟩ fun c_lt =>
        .jnz (.var c_lt.1) (
          .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun e0 =>
          .let_ ⟨.add i64, (.var e0.1, (.imm 2, ()))⟩ fun e1 =>
          .let_ ⟨.zext 32 64, (.var p.2.1, ())⟩ fun j0 =>
          .let_ ⟨.add i64, (.var e1.1, (.var j0.1, ()))⟩ fun e2 =>
          .let_ ⟨.mul i64, (.var e2.1, (.imm 4, ()))⟩ fun e3 =>
          .let_ ⟨.add i64, (.var h.scratch_buf, (.var e3.1, ()))⟩ fun e4 =>
          .load i32 (.var e4.1) fun ld_g =>
          .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
            (.var h.repr, (.var ld_g, ())) fun er =>
          .let_ ⟨.zext 32 64, (.var er.1, ())⟩ fun er0 =>
          .let_ ⟨.add i64, (.var h.values, (.var er0.1, ()))⟩ fun vp =>
          .load i8 (.var vp.1) fun ev =>
          .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8 =>
          .let_ ⟨.sext 8 32, (.var ev, ())⟩ fun ev32 =>
          .let_ ⟨.sext 8 32, (.var z8.1, ())⟩ fun z32 =>
          .let_ ⟨.cmp .slt i32 .bool rfl, (.var ev32.1, (.var z32.1, ()))⟩ fun c_neg =>
          .jnz (.var c_neg.1) (.jump J2 (.imm false, (.var p.1, (.var p.2.1, ())))) (
            .group (sig := [[.bool, i32]]) (fun _ => .cons (fun pm2 =>
              .let_ ⟨.add i32, (.var p.2.1, (.imm 1, ()))⟩ fun j1 =>
              .jump Jw.1 (.var pm2.2.1, (.var j1.1, ()))) .nil) fun Jm2 =>
            .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8b =>
            .let_ ⟨.sext 8 32, (.var ev, ())⟩ fun ev32b =>
            .let_ ⟨.sext 8 32, (.var z8b.1, ())⟩ fun z32b =>
            .let_ ⟨.cmp .eq i32 .bool rfl, (.var ev32b.1, (.var z32b.1, ()))⟩ fun c_eq0 =>
            .jnz (.var c_eq0.1) (
              .let_ ⟨.zext 32 64, (.var er.1, ())⟩ fun er1 =>
              .let_ ⟨.add i64, (.var h.lit_mark, (.var er1.1, ()))⟩ fun lmp =>
              .load i8 (.var lmp.1) fun mv =>
              .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8c =>
              .let_ ⟨.zext 8 32, (.var mv, ())⟩ fun mv32 =>
              .let_ ⟨.zext 8 32, (.var z8c.1, ())⟩ fun z32c =>
              .let_ ⟨.cmp .eq i32 .bool rfl, (.var mv32.1, (.var z32c.1, ()))⟩ fun c_mv0 =>
              .jnz (.var c_mv0.1) (.jump J2 (.imm false, (.var p.1, (.var p.2.1, ())))) (
                .group (sig := [[i32]]) (fun _ => .cons (fun cnt2 =>
                  .jump Jm2.1 (.imm true, (.var cnt2.1, ()))) .nil) fun Js =>
                .let_ ⟨.trunc 32 8, (.imm 1, ())⟩ fun o8 =>
                .let_ ⟨.zext 8 32, (.var mv, ())⟩ fun mv32b =>
                .let_ ⟨.zext 8 32, (.var o8.1, ())⟩ fun o32 =>
                .let_ ⟨.cmp .eq i32 .bool rfl, (.var mv32b.1, (.var o32.1, ()))⟩ fun c_mv1 =>
                .jnz (.var c_mv1.1) (
                  .let_ ⟨.zext 32 64, (.var er.1, ())⟩ fun er2 =>
                  .let_ ⟨.add i64, (.var h.lit_mark, (.var er2.1, ()))⟩ fun lmp2 =>
                  .let_ ⟨.trunc 32 8, (.imm 2, ())⟩ fun two8 =>
                  .store (.var two8.1) (.var lmp2.1) (
                    .let_ ⟨.add i32, (.var p.1, (.imm 1, ()))⟩ fun cnt1 =>
                    .jump Js.1 (.var cnt1.1, ()))
                ) (.jump Js.1 (.var p.1, ())))
            ) (.jump Jm2.1 (.imm true, (.var p.1, ()))))
        ) (.jump J2 (.imm true, (.var p.1, (.var p.2.1, ()))))) .nil) fun Jw =>
      .jump Jw.1 (.imm 0, (.imm 0, ()))) ml := by
  have hsc_lt64 : h.scratch_cap.toNat < 2 ^ 64 := Nat.lt_trans hsc_bd (by decide)
  refine wp_while_state (α := BitVec 32 × BitVec 32)
    (fun s => (s.1, s.2, ())) (fun s => congGateArity mword - s.2.toNat)
    (fun s mc => maLoop2Inv F_cur h hp vs scr0 ent ua marked mword R s.1 s.2 mc) ?_ ?_
  · intro _ hJw
    refine head_wp_jump rfl rfl <| hJw (0#32, 0#32) ml
      ⟨Nat.zero_le _, Nat.zero_le _, vs.repr, lm1, hrl, hlml1, hrepr,
        by rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero]; exact hcnt1,
        fun x hx => (hdom1 x hx).elim Or.inl (fun h1 => Or.inr (Or.inl h1)),
        fun x hx => let ⟨p, hp, hpx, _⟩ := hnz1 x hx; ⟨p, hp, hpx⟩,
        fun k hk => ⟨(htmp1 k hk).1, Or.inl (htmp1 k hk).2⟩,
        fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun x hx h2 => by
          rcases hdom1 x (ma_lt_2mv hx hcv_le) with h0 | h1 <;> (rw [h2] at *; cases ‹_›),
        hml⟩
  · rintro _ ⟨cnt, j⟩ mc ⟨hcnt_le, hj_le, repr2, lm2, hrl2, hlml2, hrepr2,
      hcnt_m, hdom2, hnz2, htmp2, hclosed2, h2_rev, hmc⟩ ih2
    dsimp only
    refine ma_jnz_ult_v (fun hj_lt_ea => ?_) fun hj_ge_ea => by
      have hj_eq : j.toNat = congGateArity mword := Nat.le_antisymm hj_le (hea_eq ▸ hj_ge_ea)
      rw [hj_eq] at hclosed2
      exact head_wp_jump rfl rfl <| hJ2 true cnt j mc
        ⟨repr2, lm2, hrl2, hlml2, hrepr2, hnz2, fun _ => ⟨hcnt_m, hclosed2, h2_rev, htmp2⟩, hmc⟩
    have hj_lt : j.toNat < congGateArity mword := hea_eq ▸ hj_lt_ea
    have hj1 := ma_add1_32 hj_lt_ea
    obtain ⟨gl, hgl_eq, hgl_cv⟩ := hrhs j.toNat hj_lt
    have hj_g : ent.toNat + 2 + j.toNat < g_len :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) hge_g
    have hj_sc : ent.toNat + 2 + j.toNat < vs.scratch_buf.length :=
      hsl.symm ▸ Nat.lt_of_lt_of_le hj_g hg_le
    have hgl_buf : vs.scratch_buf[ent.toNat + 2 + j.toNat]'hj_sc = gl := by
      have hs := hscr_eq (ent.toNat + 2 + j.toNat) hj_g
      rw [List.getElem?_eq_getElem hj_sc, hgl_eq] at hs; exact Option.some.inj hs
    refine ma_wp_ldScr2 (Nat.lt_trans (hsl ▸ hj_sc) hsc_lt64)
      (hgl_buf ▸ ma_loadVal_scr hj_sc hmc) <| wp_call_of_spec _ _ ?_
    dsimp only [vals, Arg.val]; apply hFind
    refine ⟨F_cur, 2 * h.cur_vars.toNat, repr2, _, hrepr2, hgl_cv,
      (by dsimp only [maHeap] at hmc; exact ma_pull_repr ▸ hmc),
      fun r repr_f m_f hrl_f hrepr_f _ hr_lt heq_gl hm_f => ?_⟩
    have hmc_f : maHeap h hp vs repr_f lm2 R m_f := by
      dsimp only [maHeap]; exact ma_pull_repr.symm ▸ hm_f
    have hr_2mv : r.toNat < 2 * h.max_vars.toNat := ma_lt_2mv hr_lt hcv_le
    have hr_vl : r.toNat < vs.values.length := hvl.symm ▸ hr_2mv
    have hr_lm : r.toNat < lm2.length := hlml2.symm ▸ hr_2mv
    have hr_dom := hvals.domain r.toNat hr_lt
    rw [List.getElem?_eq_getElem hr_vl, Option.getD_some] at hr_dom
    refine ma_wp_ld8 (ma_loadVal_vals hr_vl hmc_f) <| ma_jnz_i8_cmp
      (fun _ => head_wp_jump rfl rfl <| hJ2 false cnt j m_f
        ⟨repr_f, lm2, hrl_f.trans hrl2, hlml2, hrepr_f, hnz2,
          fun hf => absurd hf (by decide), hmc_f⟩)
      fun hnslt => wp_join_state (α := Bool × BitVec 32) (fun s => (s.1, s.2, ()))
        (fun s mj => maLoop2Inv F_cur h hp vs scr0 ent ua marked mword R s.2 (j + 1#32) mj)
        (fun _ s mj hinv_nxt => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          ih2 (s.2, j + 1#32) mj (hj1.symm ▸ ma_sub_step hj_lt) hinv_nxt)
        fun _ hJm2 => ma_jnz_i8_cmp (fun _ => ?_) (fun hne0 => ?_)
    · refine ma_wp_ld8 (ma_loadVal_lm hr_lm hmc_f) <| ma_jnz_u8_eq
        (fun _ => head_wp_jump rfl rfl <| hJ2 false cnt j m_f
          ⟨repr_f, lm2, hrl_f.trans hrl2, hlml2, hrepr_f, hnz2,
            fun hf => absurd hf (by decide), hmc_f⟩)
        fun hmv_ne0 => wp_join_state1 (α := BitVec 32) id
          (fun cnt2 mj => maLoop2Inv F_cur h hp vs scr0 ent ua marked mword R cnt2 (j + 1#32) mj)
          (fun _ cnt2 mj hinv_nxt => head_wp_jump rfl rfl (hJm2 (true, cnt2) mj hinv_nxt))
          fun _ hJs => ma_jnz_u8_eq (fun hmv1 => ?_) (fun _ => ?_)
      · have hrlm1 : lm2[r.toNat]?.getD 0#8 = 1#8 := by
          rw [List.getElem?_eq_getElem hr_lm, Option.getD_some]; exact hmv1
        obtain ⟨kr, hkr_ua, hkr_eq⟩ := hnz2 r.toNat (by rw [hrlm1]; decide)
        have hst := mh_andMatch_loop2_mark_inv hlml2 hcv_le hj_lt hr_lt
          (by rw [hgl_eq, Option.getD_some]) heq_gl hrlm1 hcnt_m hkr_ua hkr_eq
          hdom2 hnz2 (fun k hk => (htmp2 k hk).2) h2_rev
        have hcl := mh_andMatch_closed_step hgl_eq heq_gl hclosed2 kr hkr_ua hkr_eq
        have hcnt_lt : cnt.toNat < marked.toNat := hcnt_m ▸ Nat.lt_add_of_pos_left hst.1
        have hcnt1_eq := ma_add1_32 hcnt_lt
        exact ma_wp_stLm hr_lm hmc_f fun m_s hm_s => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hJs (cnt + 1#32) m_s ⟨hcnt1_eq.symm ▸ Nat.succ_le_of_lt hcnt_lt,
            hj1.symm ▸ Nat.succ_le_of_lt hj_lt, repr_f, lm2.set r.toNat 2#8, hrl_f.trans hrl2,
            by rw [List.length_set, hlml2], hrepr_f,
            by rw [hcnt1_eq]; exact hst.2.2.2.1,
            hst.2.1, hst.2.2.1, fun k hk => ⟨(htmp2 k hk).1, hst.2.2.2.2.1 k hk⟩,
            fun idx hi => hcl idx (hj1 ▸ hi), hst.2.2.2.2.2, hm_s⟩
      · obtain ⟨kr, hkr_ua, hkr_eq⟩ := hnz2 r.toNat
          (by rwa [List.getElem?_eq_getElem hr_lm, Option.getD_some])
        have hcl := mh_andMatch_closed_step hgl_eq heq_gl hclosed2 kr hkr_ua hkr_eq
        exact head_wp_jump rfl rfl <| hJs cnt m_f ⟨hcnt_le, hj1.symm ▸ Nat.succ_le_of_lt hj_lt,
          repr_f, lm2, hrl_f.trans hrl2, hlml2, hrepr_f, hcnt_m, hdom2, hnz2, htmp2,
          fun idx hi => hcl idx (hj1 ▸ hi), h2_rev, hmc_f⟩
    · have hv_ne0 : vs.values[r.toNat]'hr_vl ≠ 0#8 := fun h0 => by
        rw [h0] at hne0; exact Bool.noConfusion hne0
      have hv1 : vs.values[r.toNat]?.getD 0#8 = 1#8 := by
        rw [List.getElem?_eq_getElem hr_vl, Option.getD_some]
        rcases hr_dom with h0 | h1 | hff
        · exact absurd h0 hv_ne0
        · exact h1
        · have hslt := (mh_sext32_slt0_iff (Or.inr (Or.inr hff))).mpr hff
          have hnslt' : ((vs.values[r.toNat]'hr_vl).signExtend 32).slt 0#32 = false := by
            rw [evalBits_slt_eq] at hnslt; exact hnslt
          exact Bool.noConfusion (hnslt'.symm.trans hslt)
      have hcl := mh_andMatch_closed_true_step hvals hr_lt hv1 hgl_eq heq_gl hclosed2
      exact head_wp_jump rfl rfl <| hJm2 (true, cnt) m_f ⟨hcnt_le,
        hj1.symm ▸ Nat.succ_le_of_lt hj_lt, repr_f, lm2, hrl_f.trans hrl2, hlml2, hrepr_f,
        hcnt_m, hdom2, hnz2, htmp2, fun idx hi => hcl idx (hj1 ▸ hi), h2_rev, hmc_f⟩

/-! ## 4. Main WP Soundness Theorem -/

public theorem kissat_congruence_match_and_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec) :
    ∀ a m Q X, congMatchAndSpec a m Q X →
      Func.wp Γ kissat_congruence_match_and_body a m Q X := by
  rintro ⟨hp, ent, ua, raw, ⟨⟩⟩ m0 Q X ⟨maxA, F_cur, h, vs, scr0, g_len, R,
    hmaxA, hmx, hcv_le, hsc_bd, hlen, hvals, hlm_clr, hrepr, hg_le, hscr_eq, hgat, htag,
    hraw_false, hraw_true, hua_le, hm0, hQ⟩
  obtain ⟨lhs, mword, eff_arity, hlhs, hmword, _, hge_g, _, _,
    heff_le, heff_term, heff_rhs, hand_ng⟩ := mh_andMatch_gate_facts hgat htag
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hrl : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have htl : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hlml : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hsc_lt64 : h.scratch_cap.toNat < 2 ^ 64 := Nat.lt_trans hsc_bd (by decide)
  have hcv_bd : 2 * h.cur_vars.toNat < (0xFFFFFFFF#32).toNat :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hcv_le hmx) (by decide))
      (by decide)
  have hcv2 : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    ma_shl1_64 (Nat.lt_trans hcv_bd (by decide))
  have hua_tl : ua.toNat ≤ vs.tmp_lits.length := htl.symm ▸ Nat.le_trans hua_le hcv_le
  have hscr_len : ent.toNat + 2 + congGateArity mword ≤ scr0.length := by
    have hpos : 0 < ent.toNat + 2 + congGateArity mword :=
      Nat.lt_of_lt_of_le (by decide : 0 < 2)
        (Nat.le_trans (Nat.le_add_left 2 _) (Nat.le_add_right _ _))
    have hidx : ent.toNat + 2 + congGateArity mword - 1 < g_len :=
      Nat.lt_of_lt_of_le (Nat.sub_lt hpos (by decide)) hge_g
    have hs := hscr_eq _ hidx
    rw [List.getElem?_eq_getElem (hsl.symm ▸ Nat.lt_of_lt_of_le hidx hg_le)] at hs
    exact Nat.le_of_not_lt fun hlt => by
      rw [List.getElem?_eq_none (Nat.le_sub_one_of_lt hlt)] at hs; cases hs
  have he1_g : ent.toNat + 1 < g_len :=
    Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hge_g)
  have he1_sc : ent.toNat + 1 < vs.scratch_buf.length := hsl.symm ▸ Nat.lt_of_lt_of_le he1_g hg_le
  have hmword_buf : vs.scratch_buf[ent.toNat + 1]'he1_sc = mword := by
    have hs := hscr_eq (ent.toNat + 1) he1_g
    rw [List.getElem?_eq_getElem he1_sc, hmword] at hs; exact Option.some.inj hs
  have hfail : ∀ repr' lm' m', repr'.length = 2 * h.max_vars.toNat →
      lm'.length = 2 * h.max_vars.toNat → CongLitMarksClear h.max_vars.toNat lm' →
      CongReprInv F_cur (2 * h.cur_vars.toNat) repr' →
      maHeap h hp vs repr' lm' R m' → Q (false, ()) m' := fun r' l' m' hr' hl' hclr' hrep' hm' =>
    hQ false r' l' m' hr' hl' hclr' hrep' (fun h => absurd h (by decide))
      (by rw [ma_arrSet_upd]; exact hm')
  have hm0' : maHeap h hp vs vs.repr vs.lit_mark R m0 := by
    dsimp only [maHeap]; rwa [ma_arrSet_eq] at hm0
  refine ma_func_wp_congr rfl ?_
  dsimp only [kissat_congruence_match_and_body]
  refine ma_wp_ldHdr (by decide) h.slice_cur_vars hm0' <|
    head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
    ma_jnz_ult_i (fun _ => head_wp_ret rfl (hfail _ _ _ hrl hlml hlm_clr hrepr hm0')) fun hua_ge2 =>
    ma_jnz_ugt_i (fun _ => head_wp_ret rfl (hfail _ _ _ hrl hlml hlm_clr hrepr hm0'))
      fun hua_le_max =>
    head_wp_zext rfl (by decide) <| ma_jnz_ugt_v
      (fun _ => head_wp_ret rfl (hfail _ _ _ hrl hlml hlm_clr hrepr hm0')) fun _ =>
    ma_wp_ldHdr (by decide) h.slice_scratch_buf hm0' <|
    ma_wp_ldHdr (by decide) h.slice_repr hm0' <|
    ma_wp_ldHdr (by decide) h.slice_values hm0' <|
    ma_wp_ldHdr (by decide) h.slice_tmp_lits hm0' <|
    ma_wp_ldHdr (by decide) h.slice_lit_mark hm0' <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| head_wp_load rfl
      (by dsimp only [Arg.val]; rw [ma_addr_off1_4 _ _ (Nat.lt_trans (hsl ▸ he1_sc) hsc_lt64)]
          exact hmword_buf ▸ ma_loadVal_scr he1_sc hm0') <|
    head_wp_and rfl rfl <| ma_jnz_ne_i
      (fun _ => head_wp_ret rfl (hfail _ _ _ hrl hlml hlm_clr hrepr hm0')) fun hng => ?_
  obtain ⟨heff_ge2, hand⟩ := hand_ng hng
  refine wp_join_state_pure (α := BitVec 32) (fun ea => (ea, ()))
    (fun ea => ea.toNat = congGateArity mword) ?_ ?_
  · intro _ ea_bv hea_eq
    refine ma_jnz_ult_i
      (fun _ => head_wp_ret rfl (hfail _ _ _ hrl hlml hlm_clr hrepr hm0')) fun _ =>
      ma_jnz_ugt_i (fun _ => head_wp_ret rfl (hfail _ _ _ hrl hlml hlm_clr hrepr hm0')) fun _ =>
      head_wp_zext rfl (by decide) <| ma_jnz_ugt_v
        (fun _ => head_wp_ret rfl (hfail _ _ _ hrl hlml hlm_clr hrepr hm0')) fun _ =>
      head_wp_jnz rfl (fun hrt => ma_jnz_ult_v
        (fun _ => head_wp_ret rfl (hfail _ _ _ hrl hlml hlm_clr hrepr hm0')) fun hua_ar =>
        ma_raw_true_wp hcv_bd hsc_bd hsl hg_le htl hcv_le hua_le (hea_eq ▸ hua_ar) hea_eq hge_g
          hscr_len hlhs hscr_eq heff_ge2 heff_le heff_term heff_rhs hand (hraw_true hrt) hm0'
          (fun m' hm' => hfail _ _ _ hrl hlml hlm_clr hrepr hm')
          fun m' hsound hm' => hQ true _ _ m' hrl hlml hlm_clr hrepr
            (fun _ => ⟨hua_ge2, hua_le_max, hsound⟩) (by rw [ma_arrSet_upd]; exact hm'))
      fun hrf => ?_
    have hrhs := hraw_false hrf
    rw [hmword, Option.getD_some] at hrhs
    have heff_eq := mh_eff_eq_arity_of_all_lt hcv_bd heff_le heff_term hrhs
    rw [heff_eq] at hand
    refine wp_while_state (α := BitVec 32 × BitVec 32)
      (fun s => (s.1, s.2, ())) (fun s => ua.toNat - s.2.toNat)
      (fun s ml => maLoop1Inv h hp vs ua R s.1 s.2 ml) ?_ ?_
    · intro _ hJ1
      refine head_wp_jump rfl rfl <| hJ1 (0#32, 0#32) m0
        ⟨Nat.zero_le _, Nat.zero_le _, vs.lit_mark, hlml, fun x hx => Or.inl (hlm_clr x hx),
          fun x hx => by
            by_cases hlt : x < 2 * h.max_vars.toNat
            · exact absurd (hlm_clr x hlt) hx
            · rw [List.getElem?_eq_none (hlml.symm ▸ Nat.le_of_not_lt hlt)] at hx
              exact absurd hx (by decide),
          fun _ hp => absurd hp (Nat.not_lt_zero _), ?_, hm0'⟩
      unfold mhLmCount; rw [show (0#32 : BitVec 32).toNat = 0 from rfl, List.countP_eq_zero]
      intro x hx; rw [List.mem_range] at hx; rw [hlm_clr x (ma_lt_2mv hx hcv_le)]; decide
    · rintro _ ⟨marked, k⟩ ml ⟨hk_le, hmr_le, lm1, hlml1, hdom1, hnz1, htmp1, hcnt1, hml⟩ ih1
      dsimp only
      refine ma_jnz_ult_v (fun hk_lt => ?_) (fun hk_ge => ?_)
      · have hk_tl : k.toNat < vs.tmp_lits.length := Nat.lt_of_lt_of_le hk_lt hua_tl
        have hk1 := ma_add1_32 hk_lt
        refine ma_wp_ld32 (ma_loadVal_tmp hk_tl hml) <| head_wp_zext rfl (by decide) <|
          ma_jnz_uge_v (fun _ =>
            ma_wp_clear_lm hcv_le (Nat.le_trans hk_le hua_tl) hlml1 hnz1
              (fun p hp => (htmp1 p hp).1) hml fun lm' m' hl' hclr' hm' =>
              head_wp_ret rfl (hfail vs.repr lm' m' hrl hl' hclr' hrepr hm'))
          fun hl_lt64 => by
            dsimp only [Arg.val] at hl_lt64
            have hl_lt : (vs.tmp_lits[k.toNat]'hk_tl).toNat < 2 * h.cur_vars.toNat := by
              rwa [ma_z64, hcv2] at hl_lt64
            have hl_lm : (vs.tmp_lits[k.toNat]'hk_tl).toNat < lm1.length :=
              hlml1.symm ▸ ma_lt_2mv hl_lt hcv_le
            exact wp_join_state1 (α := BitVec 32) id
              (fun mk' m' => maLoop1Inv h hp vs ua R mk' (k + 1#32) m')
              (fun _ mk' m' hinv => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
                ih1 (mk', k + 1#32) m' (hk1.symm ▸ ma_sub_step hk_lt) hinv)
              fun _ hJm => ma_wp_ld8 (ma_loadVal_lm hl_lm hml) <| ma_jnz_u8_eq
                (fun hl0 => ma_wp_stLm hl_lm hml fun m_s hm_s => head_wp_add rfl rfl <|
                  head_wp_jump rfl rfl <| hJm (marked + 1#32) m_s <|
                    ma_loop1_mark_step hcv_le hk_lt hua_le hlml1 hk_tl hl_lt hl_lm hl0 hcnt1
                      hdom1 hnz1 htmp1 hmr_le hm_s)
                fun hne0 => head_wp_jump rfl rfl <| hJm marked ml <|
                  ma_loop1_nomark_step hcv_le hk_lt hlml1 hk_tl hl_lt hl_lm hne0 hcnt1 hdom1 hnz1
                    htmp1 hmr_le hml
      · have hk_eq : k.toNat = ua.toNat := Nat.le_antisymm hk_le hk_ge
        rw [hk_eq] at hnz1 htmp1
        refine wp_join_state (α := Bool × BitVec 32 × BitVec 32)
          (fun s => (s.1, s.2.1, s.2.2, ()))
          (fun s mp => maLoop2Post F_cur h hp vs scr0 ent ua marked mword R s.1 s.2.1 mp) ?_ ?_
        · rintro _ ⟨ok, cnt, _⟩ mp ⟨repr2, lm2, hrl2, hlml2, hrepr2, hnz2, hok2, hmp⟩
          dsimp only
          exact ma_wp_clear_lm hcv_le hua_tl hlml2
            (fun y hy => let ⟨q, hq1, hq2⟩ := hnz2 y hy; ⟨q, hq1, hq2, hq2 ▸ (htmp1 q hq1).1⟩)
            (fun p hp => (htmp1 p hp).1) hmp fun lm3 m3 hlml3 hclr3 hmk3 =>
            wp_join_state_pure (α := Bool) (fun res => (res, ()))
              (fun res => res = true → ok = true ∧ cnt = marked)
              (fun _ res hres => head_wp_ret rfl <| by
                cases res
                · exact hfail repr2 lm3 m3 hrl2 hlml3 hclr3 hrepr2 hmk3
                · obtain ⟨hok_t, hcnt_t⟩ := hres rfl
                  obtain ⟨hcnt_m, hclosed, h2_rev, htmp2_ok⟩ := hok2 hok_t
                  have hsound := mh_andMatch_sound_post hcnt_m (by rw [hcnt_t]) hand hscr_len
                    hclosed h2_rev htmp2_ok
                  exact hQ true repr2 lm3 m3 hrl2 hlml3 hclr3 hrepr2
                    (fun _ => ⟨hua_ge2, hua_le_max, fun α hα => by
                      rw [hlhs, Option.getD_some]; exact hsound α hα⟩)
                    (by rw [ma_arrSet_upd]; exact hmk3))
              fun _ hJres => head_wp_jnz rfl
                (fun hok_t => ma_jnz_eq_v
                  (fun hcnt_t => head_wp_jump rfl rfl (hJres true fun _ => ⟨hok_t, hcnt_t⟩))
                  (fun _ => head_wp_jump rfl rfl (hJres false fun hf => absurd hf (by decide))))
                fun _ => head_wp_jump rfl rfl (hJres false fun hf => absurd hf (by decide))
        · intro _ hJ2
          exact ma_loop2_wp hFind (fun ok cnt j m hp => hJ2 (ok, cnt, j) m hp) hsc_bd hcv_le hrl
            hvl hsl hrepr hvals hg_le hge_g hea_eq hscr_eq hrhs hlml1 hdom1 hnz1 htmp1 hcnt1 hml
  · intro _ hJ
    refine head_wp_lshr_imm (c := 28) rfl (by decide) <| ma_jnz_eq_i
      (fun h3 => head_wp_and rfl rfl <| head_wp_jump rfl rfl <|
        hJ _ (congGateArity_of_eq3 (show mword >>> 28 = 3#32 from h3)).symm)
      fun hne3 => head_wp_and rfl rfl <| head_wp_jump rfl rfl <|
        hJ _ (congGateArity_of_ne3 (show mword >>> 28 ≠ 3#32 from hne3)).symm

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
