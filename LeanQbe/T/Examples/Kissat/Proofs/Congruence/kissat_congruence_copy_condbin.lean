/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_congruence_copy_condbin`
(`Proofs.Congruence.kissat_congruence_copy_condbin`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 0. Pure `Nat`/`BitVec`, Separation & `FC.Head` Micro-Kit -/

private abbrev CbPre (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
    array (t := i8) h.values vs.values

private abbrev CbMem (hp out : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (outx : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  CbPre hp h vs ⋆ array64 out outx ⋆ R

private def CbOutInv (F_cur : List (List Nat)) (hp out cap : BitVec 64) (lit : BitVec 32)
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (cnt : BitVec 64) (outx : List (BitVec 64)) (m : Mem 64) : Prop :=
  outx.length = cap.toNat ∧ cnt.toNat ≤ cap.toNat ∧
  (∀ k < cnt.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat (outx[k]?.getD 0#64)) ∧
  CbMem hp out h vs outx R m

private def CbLitsInv (h : FullHdr) (vs : ArrVals)
    (cr lit a b k : BitVec 32) (found : Bool) (bound : Nat) : Prop :=
  (k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2) ∧
  (1 ≤ k.toNat → a.toNat < 2 * h.cur_vars.toNat ∧ vs.values[a.toNat]?.getD 0#8 = 0#8) ∧
  (k.toNat = 2 → b.toNat < 2 * h.cur_vars.toNat ∧ vs.values[b.toNat]?.getD 0#8 = 0#8) ∧
  ∀ j < bound,
    let lj := (vs.arena[cr.toNat + 3 + j]?.getD 0#32).toNat
    vs.values[lj]?.getD 0#8 = 255#8 ∨ (found = true ∧ lj = lit.toNat) ∨
      (1 ≤ k.toNat ∧ lj = a.toNat) ∨ (k.toNat = 2 ∧ lj = b.toNat)

private theorem cb_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem cb_add_lt {a b c d : Nat} (h1 : b < c) (h2 : a + c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 a) h2
private theorem cb_lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem cb_eq_zero_of_lt1 {a : Nat} (h : a < 1) : a = 0 :=
  Nat.le_zero.mp (Nat.le_of_lt_succ h)
private theorem cb_two_mul_lt {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 : l + 1 ≤ 2 * mv := Nat.le_trans (Nat.succ_le_of_lt hl) (Nat.mul_le_mul_left 2 hcv)
  have h2 : 2 * l + 2 ≤ 4 * mv := by
    have := Nat.mul_le_mul_left 2 h1; rwa [Nat.mul_add, ← Nat.mul_assoc] at this
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2

private theorem cb_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem cb_z64_eq (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, cb_z64, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem cb_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem cb_add64_k (a : BitVec 64) (k : Nat) (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  have hk := Nat.lt_of_le_of_lt (Nat.le_add_left k a.toNat) h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]
private theorem cb_add64_1_lt {a b : BitVec 64} (h : a.toNat < b.toNat) :
    (a + 1#64).toNat = a.toNat + 1 :=
  cb_add64_k a 1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) b.isLt)
private theorem cb_sub64_1 {a : BitVec 64} (h : 1 ≤ a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64).toNat ≤ a.toNat from h))]; rfl
private theorem cb_add32_1_lt {a b : BitVec 32} (h : a.toNat < b.toNat) :
    (a + 1#32).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) b.isLt)]
private theorem cb_u32_shl1 (x : BitVec 32) :
    x.setWidth 64 <<< (1 : Nat) = BitVec.ofNat 64 (2 * x.toNat) :=
  BitVec.eq_of_toNat_eq <| by
    have hlt : 2 * x.toNat < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt (by decide)) (by decide)
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, cb_z64,
      Nat.mod_eq_of_lt hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
private theorem cb_lshr1_32 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem cb_u32_add2_toNat (x : BitVec 32) : (x.setWidth 64 + 2#64).toNat = x.toNat + 2 := by
  have hlt : (x.setWidth 64).toNat + 2 < 2 ^ 64 := by
    rw [cb_z64]; exact Nat.lt_trans (Nat.add_lt_add_right x.isLt 2) (by decide)
  rw [cb_add64_k _ 2 hlt, cb_z64]
private theorem cb_u32_add2_u32_toNat (x y : BitVec 32) :
    (x.setWidth 64 + 2#64 + y.setWidth 64).toNat = x.toNat + 2 + y.toNat := by
  rw [cb_add64 (by
    rw [cb_u32_add2_toNat, cb_z64]
    exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right x.isLt 2) y.isLt) (by decide)),
    cb_u32_add2_toNat, cb_z64]

private theorem cb_addr_mul (b idx : BitVec 64) (s : Nat) (hs : s < 2 ^ 64) :
    b + idx * BitVec.ofNat 64 s = b + BitVec.ofNat 64 (s * idx.toNat) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs,
      Nat.mul_comm]
private theorem cb_addr4_n (b : BitVec 64) (n : Nat) :
    b + BitVec.ofNat 64 n * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) := by
  congr 1; change BitVec.ofNat 64 n * 4#64 = BitVec.ofNat 64 (4 * n)
  rw [BitVec.ofNat_mul, BitVec.mul_comm]
private theorem cb_addr8 (b idx : BitVec 64) :
    b + idx * 8#64 = b + BitVec.ofNat 64 (8 * idx.toNat) :=
  cb_addr_mul b idx 8 (by decide)
private theorem cb_addr_i8 (b : BitVec 64) (idx : BitVec 32) :
    b + idx.setWidth 64 = b + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [cb_z64, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
private theorem cb_addr_ar2 (b : BitVec 64) (cr : BitVec 32) :
    b + (cr.setWidth 64 + 2#64) * 4#64 = b + BitVec.ofNat 64 (i32.bytes * (cr.toNat + 2)) := by
  rw [← cb_z64_eq, ← BitVec.ofNat_add]; exact cb_addr4_n b _
private theorem cb_addr_ar3j (b : BitVec 64) (cr j : BitVec 32) :
    b + (cr.setWidth 64 + 3#64 + j.setWidth 64) * 4#64 =
      b + BitVec.ofNat 64 (i32.bytes * (cr.toNat + 3 + j.toNat)) := by
  rw [← cb_z64_eq cr, ← cb_z64_eq j, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; exact cb_addr4_n b _

private theorem cb_arrset_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h congCopyCondbinArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (array (t := i32) h.watch_stk vs.watch_stk ⋆
          (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values))) := by
  change _ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ emp))) = _; rw [sep_emp]; rfl
private theorem cb_unpack {hp out : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {outx : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congCopyCondbinArrs vs ⋆ array64 out outx ⋆ R) m) :
    CbMem hp out h vs outx R m := by
  rw [cb_arrset_eq] at hm; unfold CbMem CbPre; simpa only [sep_assoc] using hm
private theorem cb_pack {hp out : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {outx : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CbMem hp out h vs outx R m) :
    (Eq (h.At hp) ⋆ ArrSet h congCopyCondbinArrs vs ⋆ array64 out outx ⋆ R) m := by
  rw [cb_arrset_eq]; unfold CbMem CbPre at hm; simpa only [sep_assoc] using hm
private theorem cb_carve_out {hp out : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {outx : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CbMem hp out h vs outx R m) : (array64 out outx ⋆ (CbPre hp h vs ⋆ R)) m := by
  have h1 : ((CbPre hp h vs ⋆ array64 out outx) ⋆ R) m := hm
  rw [sep_comm (CbPre hp h vs), sep_assoc] at h1; exact h1
private theorem cb_uncarve_out {hp out : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {outx : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 out outx ⋆ (CbPre hp h vs ⋆ R)) m) : CbMem hp out h vs outx R m := by
  rw [← sep_assoc, sep_comm (array64 out outx)] at hm; exact hm

private theorem cb_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem cb_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem cb_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    {i : Nat} {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P (array a xs) ▸ hm)
private theorem cb_arr64_r {P : Mem 64 → Prop} {a : BitVec 64} {xs : List (BitVec 64)}
    {i : Nat} {m : Mem 64} (hi : i < xs.length) (hm : (P ⋆ array64 a xs) m) :
    loadVal m i64 (a + BitVec.ofNat 64 (8 * i)) = some (xs[i]'hi) :=
  loadVal_array64 hi (sep_comm P (array64 a xs) ▸ hm)
private theorem cb_st64_r {P : Mem 64 → Prop} {a : BitVec 64} {xs : List (BitVec 64)}
    {i : Nat} {m : Mem 64} (v : BitVec 64) (hi : i < xs.length) (hm : (P ⋆ array64 a xs) m) :
    storeOk m i64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (P ⋆ array64 a (xs.set i v)) (storeMem m i64 (a + BitVec.ofNat 64 (8 * i)) v) :=
  let ⟨h1, h2⟩ := store_array64 v hi (sep_comm P (array64 a xs) ▸ hm)
  ⟨h1, sep_comm (array64 a _) P ▸ h2⟩

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {hp out : BitVec 64} {h : FullHdr} {vs : ArrVals}
  {outx : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem cb_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : CbMem hp out h vs outx R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨val, cb_ld_l hm fun h1 => cb_ld_l h1 fun h2 => cb_ld_l h2 fun h3 =>
    cb_ld_l h3 fun h4 => cb_ld_l h4 fun h5 => cb_ld_l h5 fun hh => by
      have hbl := FullHdr.toBytes_length h
      have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
      rw [hslice] at hsp; have hm1 : bytes hp h.toBytes _ := hh; rw [hsp] at hm1
      exact loadVal_cell64 hm1, hk⟩
private theorem cb_mem_wvec {i : Nat} (hi : i < vs.watch_vec.length)
    (hm : CbMem hp out h vs outx R m) :
    loadVal m i32 (h.watch_vec + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.watch_vec[i]'hi) :=
  cb_ld_l hm fun h1 => cb_ld_l h1 fun h2 => cb_ld_l h2 fun h3 =>
    cb_ld_l h3 fun h4 => cb_ld_l h4 fun h5 => cb_arr_r (by decide) hi h5
private theorem cb_mem_wstk {i : Nat} (hi : i < vs.watch_stk.length)
    (hm : CbMem hp out h vs outx R m) :
    loadVal m i32 (h.watch_stk + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.watch_stk[i]'hi) :=
  cb_ld_l hm fun h1 => cb_ld_l h1 fun h2 => cb_ld_l h2 fun h3 =>
    cb_ld_l h3 fun h4 => cb_arr_r (by decide) hi h4
private theorem cb_mem_arena {i : Nat} (hi : i < vs.arena.length)
    (hm : CbMem hp out h vs outx R m) :
    loadVal m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.arena[i]'hi) :=
  cb_ld_l hm fun h1 => cb_ld_l h1 fun h2 => cb_ld_l h2 fun h3 => cb_arr_r (by decide) hi h3
private theorem cb_mem_vals {i : Nat} (hi : i < vs.values.length)
    (hm : CbMem hp out h vs outx R m) :
    loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some (vs.values[i]'hi) :=
  cb_ld_l hm fun h1 => cb_ld_l h1 fun h2 => cb_arr_r (by decide) hi h2
private theorem cb_mem_out {i : Nat} (hi : i < outx.length) (hm : CbMem hp out h vs outx R m) :
    loadVal m i64 (out + BitVec.ofNat 64 (8 * i)) = some (outx[i]'hi) :=
  cb_ld_l hm fun h1 => cb_arr64_r hi h1
private theorem cb_mem_st_out {i : Nat} (hi : i < outx.length) (v : BitVec 64)
    (hm : CbMem hp out h vs outx R m) :
    storeOk m i64 (out + BitVec.ofNat 64 (8 * i)) ∧
      CbMem hp out h vs (outx.set i v) R (storeMem m i64 (out + BitVec.ofNat 64 (8 * i)) v) :=
  cb_st_l hm fun h1 => cb_st64_r v hi h1

private theorem cb_ld32 {base idx : BitVec 64} {val : BitVec 32} {n : Nat}
    {k : Val i32 → Expr Val Cont [i64]}
    (ha : base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n))
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some val)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨val, ha ▸ hl, hk⟩
private theorem cb_ld64 {base idx : BitVec 64} {val : BitVec 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hl : loadVal m i64 (base + BitVec.ofNat 64 (8 * idx.toNat)) = some val)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 8#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i64 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨val, cb_addr8 base idx ▸ hl, hk⟩
private theorem cb_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem cb_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem cb_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem cb_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem cb_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem cb_jnz_sext_sgt0 {v : BitVec 8} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : (0#32).slt (v.signExtend 32) = true → wp Γ Q X e₁ m)
    (hF : (0#32).slt (v.signExtend 32) = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p0 =>
      .let_ (Op.mk (.sext 8 32) (.var v, ())) fun p1 =>
      .let_ (Op.mk (.sext 8 32) (.var p0.1, ())) fun p2 =>
      .let_ (Op.mk (.cmp .sgt i32 .bool rfl) (.var p1.1, .var p2.1, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc_lit (by decide) rfl <| head_wp_sext (va := v) rfl (by decide) <|
    head_wp_sext_lit (v := 0#32) (by decide) rfl <|
    head_wp_cmp_sgt (va := v.signExtend 32) (vb := 0#32) rfl rfl <| head_wp_jnz rfl hT hF
private theorem cb_jnz_sext_eq0 {v : BitVec 8} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : v.signExtend 32 = 0#32 → wp Γ Q X e₁ m)
    (hF : v.signExtend 32 ≠ 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p0 =>
      .let_ (Op.mk (.sext 8 32) (.var v, ())) fun p1 =>
      .let_ (Op.mk (.sext 8 32) (.var p0.1, ())) fun p2 =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p1.1, .var p2.1, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc_lit (by decide) rfl <| head_wp_sext (va := v) rfl (by decide) <|
    head_wp_sext_lit (v := 0#32) (by decide) rfl <|
    cb_jnz_eq (va := v.signExtend 32) (vb := 0#32) rfl rfl hT hF
end HeadKit

private theorem arena_lit_mem_clauseLits (ar : List (BitVec 32)) (cr i : Nat)
    (hi : i < arenaClauseSize ar cr) (hbd : cr + 3 + arenaClauseSize ar cr ≤ ar.length) :
    (ar[cr + 3 + i]'(cb_add_lt hi hbd)).toNat ∈ arenaClauseLits ar cr := by
  unfold arenaClauseLits
  rw [List.mem_map]
  refine ⟨ar[cr + 3 + i]'(cb_add_lt hi hbd), ?_, rfl⟩
  have htake : (List.take (arenaClauseSize ar cr) (List.drop (cr + 3) ar))[i]? =
      some (ar[cr + 3 + i]'(cb_add_lt hi hbd)) := by
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop,
      List.getElem?_eq_getElem (cb_add_lt hi hbd)]
  exact List.mem_of_getElem? htake

private theorem arenaClauseLits_elem_exists {ar : List (BitVec 32)} {cr l : Nat}
    (hbd : cr + 3 + arenaClauseSize ar cr ≤ ar.length) (hl : l ∈ arenaClauseLits ar cr) :
    ∃ j : Nat, ∃ hj : j < arenaClauseSize ar cr, (ar[cr + 3 + j]'(cb_add_lt hj hbd)).toNat = l := by
  unfold arenaClauseLits at hl
  rw [List.mem_map] at hl
  obtain ⟨bv, hbv_mem, hbv_eq⟩ := hl
  obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hbv_mem
  have hlen_t : (List.take (arenaClauseSize ar cr) (List.drop (cr + 3) ar)).length =
      arenaClauseSize ar cr := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hbd)]
  have hj_sz : j < arenaClauseSize ar cr := hlen_t ▸ hj_lt
  refine ⟨j, hj_sz, ?_⟩
  have htake : (List.take (arenaClauseSize ar cr) (List.drop (cr + 3) ar))[j]? =
      some (ar[cr + 3 + j]'(cb_add_lt hj_sz hbd)) := by
    rw [List.getElem?_take_of_lt hj_sz, List.getElem?_drop,
      List.getElem?_eq_getElem (cb_add_lt hj_sz hbd)]
  have hget : some (List.take (arenaClauseSize ar cr) (List.drop (cr + 3) ar))[j] =
      some (ar[cr + 3 + j]'(cb_add_lt hj_sz hbd)) := by
    rw [← List.getElem?_eq_getElem hj_lt, htake]
  rw [hj_eq] at hget
  rw [(Option.some.inj hget).symm, hbv_eq]

private abbrev cbL1 {t1 t2 : Ty} (op : OpCode [t1] [t2]) (a : Arg Val t1)
    (k : Arg Val t2 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk op (a, ())) fun r => k (.var r.1)
private abbrev cbL2 {t1 t2 t3 : Ty} (op : OpCode [t1, t2] [t3]) (a : Arg Val t1) (b : Arg Val t2)
    (k : Arg Val t3 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk op (a, (b, ()))) fun r => k (.var r.1)
private abbrev cbC32 (o : CmpOp) (a b : Arg Val i32)
    (k : Arg Val .bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  cbL2 (.cmp o i32 .bool rfl) a b k
private abbrev cbC64 (o : CmpOp) (a b : Arg Val i64)
    (k : Arg Val .bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  cbL2 (.cmp o i64 .bool rfl) a b k

/-! ## 1. Sort & Dedup Suffix (`condbin_dedup_wp`) -/

private noncomputable abbrev condbinDedupAst (out cnt : BitVec 64) : Expr Val Cont [i64] :=
  cbC64 .ule (.var cnt) (.imm 1) fun p0 =>
  .jnz p0 (.ret (.var cnt, ()))
    (@Expr.call Val Cont [i64] "kissat_congruence_u64_sort" [i64, i64] []
      (.var out, .var cnt, ()) (fun _ =>
      .group (sig := [[i64, i64]])
        (fun Js => .cons (fun p =>
          cbC64 .ult (.var p.2.1) (.var cnt) fun p1 =>
          .jnz p1
            (.group (sig := [[i64]])
              (fun _Js1 => .cons (fun p2 =>
                cbL2 (.add i64) (.var p.2.1) (.imm 1) fun pn =>
                .jump Js.1 (.var p2.1, pn, ())) .nil)
              fun Js1 =>
              cbL2 (.mul i64) (.var p.2.1) (.imm 8) fun p2 =>
              cbL2 (.add i64) (.var out) p2 fun p3 => .load i64 p3 fun ld =>
              cbL2 (.sub i64) (.var p.1) (.imm 1) fun p4 =>
              cbL2 (.mul i64) p4 (.imm 8) fun p5 =>
              cbL2 (.add i64) (.var out) p5 fun p6 => .load i64 p6 fun ld1 =>
              cbC64 .ne (.var ld) (.var ld1) fun p7 =>
              .jnz p7
                (cbL2 (.mul i64) (.var p.1) (.imm 8) fun p8 =>
                cbL2 (.add i64) (.var out) p8 fun p9 =>
                cbL2 (.mul i64) (.var p.2.1) (.imm 8) fun p10 =>
                cbL2 (.add i64) (.var out) p10 fun p11 => .load i64 p11 fun ld2 =>
                .store (.var ld2) p9
                  (cbL2 (.add i64) (.var p.1) (.imm 1) fun pq => .jump Js1.1 (pq, ())))
                (.jump Js1.1 (.var p.1, ())))
            (.ret (.var p.1, ()))) .nil)
        fun Js => .jump Js.1 (.imm 1, .imm 1, ())) .auto)

private theorem condbin_dedup_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSort : Γ.Has "kissat_congruence_u64_sort" congU64SortSpec)
    {F_cur : List (List Nat)} {h : FullHdr} {hp out cap cnt : BitVec 64} {lit : BitVec 32}
    {vs : ArrVals} {out1 : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hcap_bd : cap.toNat < 2 ^ 61) (hout1 : CbOutInv F_cur hp out cap lit h vs R cnt out1 m1)
    (hQ : ∀ (cnt' : BitVec 64) (out' : List (BitVec 64)) (m' : Mem 64),
      out'.length = cap.toNat → cnt'.toNat ≤ cap.toNat → SortedRange64 out' 0 cnt'.toNat →
      (∀ k < cnt'.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat (out'[k]?.getD 0#64)) →
      (Eq (h.At hp) ⋆ ArrSet h congCopyCondbinArrs vs ⋆ array64 out out' ⋆ R) m' →
      Q (cnt', ()) m') :
    wp Γ Q X (condbinDedupAst out cnt) m1 := by
  obtain ⟨hlen1, hcnt1, helms1, hm1⟩ := hout1
  refine cb_jnz_ule (va := cnt) (vb := 1#64) rfl rfl (fun hle1 =>
    head_wp_ret rfl <| hQ cnt out1 m1 hlen1 hcnt1
    (fun i j _ hij hj => by
      have hj0 : j = 0 := cb_eq_zero_of_lt1 (Nat.lt_of_lt_of_le hj hle1)
      have hi0 : i = 0 := Nat.le_zero.mp (hj0 ▸ hij)
      rw [hi0, hj0]; exact BitVec.le_refl _)
    helms1 (cb_pack hm1)) fun hgt1 =>
    head_wp_call rfl <| hSort (out, cnt, ()) m1 _ X
      ⟨out1, CbPre hp h vs ⋆ R, hlen1.symm ▸ hcnt1, hlen1.symm ▸ hcap_bd, cb_carve_out hm1,
        fun out2 m2 hlen2 _ hperm2 hsort2 hm2 => ?_⟩
  have hlen2' : out2.length = cap.toNat := hlen2.trans hlen1
  have helms2 : ∀ k < cnt.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat
      (out2[k]?.getD 0#64) := fun k hk => by
    obtain ⟨j, hj, hkj⟩ := hperm2 k hk; rw [hkj]; exact helms1 j hj
  refine wp_while_state (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List (BitVec 64))
    (fun st => (st.1, st.2.1, ())) (fun st => cnt.toNat - st.2.1.toNat)
    (fun st md =>
      1 ≤ st.1.toNat ∧ st.1.toNat ≤ st.2.1.toNat ∧ st.2.1.toNat ≤ cnt.toNat ∧
      st.2.2.length = cap.toNat ∧ SortedRange64 st.2.2 0 st.1.toNat ∧
      (∀ k, st.2.1.toNat ≤ k → k < st.2.2.length → st.2.2[k]? = out2[k]?) ∧
      (∀ k < st.1.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat (st.2.2[k]?.getD 0#64)) ∧
      (0 < st.1.toNat → st.2.1.toNat < cnt.toNat →
        st.2.2[st.1.toNat - 1]?.getD 0#64 ≤ out2[st.2.1.toNat]?.getD 0#64) ∧
      CbMem hp out h vs st.2.2 R md)
    (fun Jd hJd => head_wp_jump rfl rfl <| hJd (1#64, 1#64, out2) m2
      ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_of_lt hgt1, hlen2',
        fun i j _ hij hj => by
          have hj0 : j = 0 := cb_eq_zero_of_lt1 hj
          have hi0 : i = 0 := Nat.le_zero.mp (hj0 ▸ hij)
          rw [hi0, hj0]; exact BitVec.le_refl _,
        fun _ _ _ => rfl, fun k hk => helms2 k (Nat.lt_trans hk hgt1),
        fun _ hi => hsort2 0 1 (Nat.zero_le _) (Nat.le_succ 0) hi, cb_uncarve_out hm2⟩)
    (fun Jd ⟨q, i, outd⟩ md ⟨hq1, hqi, hic, hld, hsd, htaild, helmd, hprevd, hmd⟩ ihd => ?_)
  rw [Blocks.get_here]; dsimp only
  refine cb_jnz_ult rfl rfl (fun hi_lt => ?_)
    (fun _ => head_wp_ret rfl <|
      hQ q outd md hld (Nat.le_trans (Nat.le_trans hqi hic) hcnt1) hsd helmd (cb_pack hmd))
  have hq_sub : (q - 1#64).toNat = q.toNat - 1 := cb_sub64_1 hq1
  have hi_add : (i + 1#64).toNat = i.toNat + 1 := cb_add64_1_lt hi_lt
  have hi_out : i.toNat < outd.length := hld.symm ▸ Nat.lt_of_lt_of_le hi_lt hcnt1
  have hi_out2 : i.toNat < out2.length := hlen2'.symm ▸ Nat.lt_of_lt_of_le hi_lt hcnt1
  have hq_out : q.toNat < outd.length := Nat.lt_of_le_of_lt hqi hi_out
  have hq1_out : q.toNat - 1 < outd.length :=
    Nat.lt_trans (Nat.sub_lt hq1 (by decide)) hq_out
  have htail_val : outd[i.toNat]'hi_out = out2[i.toNat]'hi_out2 := Option.some.inj <| by
    rw [← List.getElem?_eq_getElem hi_out, ← List.getElem?_eq_getElem hi_out2]
    exact htaild i.toNat (Nat.le_refl _) hi_out
  refine wp_join_state (ts := [i64]) (α := BitVec 64 × List (BitVec 64))
    (fun st => (st.1, ()))
    (fun st md' =>
      1 ≤ st.1.toNat ∧ st.1.toNat ≤ i.toNat + 1 ∧ st.2.length = cap.toNat ∧
      SortedRange64 st.2 0 st.1.toNat ∧
      (∀ k, i.toNat + 1 ≤ k → k < st.2.length → st.2[k]? = out2[k]?) ∧
      (∀ k < st.1.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat (st.2[k]?.getD 0#64)) ∧
      (0 < st.1.toNat → i.toNat + 1 < cnt.toNat →
        st.2[st.1.toNat - 1]?.getD 0#64 ≤ out2[i.toNat + 1]?.getD 0#64) ∧
      CbMem hp out h vs st.2 R md')
    (fun _ ⟨q', outd'⟩ md' ⟨hq'1, hq'i, hld', hsd', htaild', helmd', hprevd', hmd'⟩ => by
      rw [Blocks.get_here]; dsimp only
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ihd (q', i + 1#64, outd') md'
        (hi_add.symm ▸ cb_sub_succ hi_lt)
        ⟨hq'1, hi_add.symm ▸ hq'i, hi_add.symm ▸ Nat.succ_le_of_lt hi_lt, hld', hsd',
          fun k hk1 hk2 => htaild' k (hi_add ▸ hk1) hk2, helmd',
          fun hqp hi2 => by rw [hi_add] at hi2 ⊢; exact hprevd' hqp hi2, hmd'⟩)
    fun Jq hJq => cb_ld64 (cb_mem_out hi_out hmd) <| head_wp_sub rfl rfl <|
      cb_ld64 (hq_sub.symm ▸ cb_mem_out hq1_out hmd) <|
      cb_jnz_ne (va := outd[i.toNat]'hi_out) (vb := outd[q.toNat - 1]'hq1_out) rfl rfl
        (fun _ =>
          head_wp_mul rfl rfl <| head_wp_add rfl rfl <| cb_ld64 (cb_mem_out hi_out hmd) <|
          head_wp_store rfl (cb_addr8 out q) (cb_mem_st_out hq_out _ hmd) fun m' hm' =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <| by
            have hq_add : (q + 1#64).toNat = q.toNat + 1 :=
              cb_add64_1_lt (Nat.lt_of_le_of_lt hqi hi_lt)
            let outd' := outd.set q.toNat (outd[i.toNat]'hi_out)
            have heq_q : outd'[q.toNat]? = out2[i.toNat]? := by
              dsimp only [outd']
              rw [List.getElem?_set_self hq_out, htail_val, ← List.getElem?_eq_getElem hi_out2]
            refine hJq (q + 1#64, outd') m'
              ⟨hq_add.symm ▸ Nat.le_trans hq1 (Nat.le_succ _),
                hq_add.symm ▸ Nat.succ_le_succ hqi, List.length_set.trans hld,
                hq_add.symm ▸ sortedRange64_dedup_step hqi hi_out hsd fun hqp => ?_,
                fun k hk1 hk2 => (List.getElem?_set_ne (Nat.ne_of_lt
                  (Nat.lt_of_le_of_lt hqi (Nat.lt_of_succ_le hk1)))).trans
                  (htaild k (Nat.le_trans (Nat.le_succ _) hk1) (List.length_set ▸ hk2)),
                fun k hk => ?_, fun _ hi2 => ?_, hm'⟩
            · have hp := hprevd hqp hi_lt
              rw [List.getElem?_eq_getElem hq1_out, Option.getD_some,
                List.getElem?_eq_getElem hi_out2, Option.getD_some, ← htail_val] at hp
              rw [List.getElem?_eq_getElem hq1_out, Option.getD_some,
                List.getElem?_eq_getElem hi_out, Option.getD_some]; exact hp
            · rw [hq_add] at hk
              by_cases hkq : k = q.toNat
              · rw [hkq, heq_q]; exact helms2 i.toNat hi_lt
              · dsimp only [outd']; rw [List.getElem?_set_ne (Ne.symm hkq)]
                exact helmd k (cb_lt_of_lt_succ_ne hk hkq)
            · rw [hq_add, Nat.add_sub_cancel, heq_q]
              exact hsort2 i.toNat (i.toNat + 1) (Nat.zero_le _) (Nat.le_succ _) hi2)
        (fun heq_iq => head_wp_jump rfl rfl <| by
          have heq2 : outd[q.toNat - 1]?.getD 0#64 = out2[i.toNat]?.getD 0#64 := by
            rw [List.getElem?_eq_getElem hq1_out, heq_iq.symm, htail_val,
              ← List.getElem?_eq_getElem hi_out2]
          exact hJq (q, outd) md ⟨hq1, Nat.le_trans hqi (Nat.le_succ _), hld, hsd,
            fun k hk1 hk2 => htaild k (Nat.le_trans (Nat.le_succ _) hk1) hk2, helmd,
            fun _ hi2 => heq2.symm ▸ hsort2 i.toNat (i.toNat + 1) (Nat.zero_le _)
              (Nat.le_succ _) hi2, hmd⟩)

/-! ## 2. Conditional-Binary Emission (`condbin_emit_wp`) -/

private noncomputable abbrev condbinEmitAst (Jcr2 : Cont [i64]) (out cnt cap : BitVec 64)
    (lit a b k : BitVec 32) (found ok : Bool) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun _Js => .cons (fun p => .jump Jcr2 (.var p.1, ())) .nil) fun Js =>
  .jnz (.var ok)
    (.jnz (.var found)
      (cbC32 .eq (.var k) (.imm 2) fun pk => .jnz pk
        (cbL2 (.lshr i32) (.var a) (.imm 1) fun pa =>
        cbL2 (.lshr i32) (.var b) (.imm 1) fun pb => cbC32 .ne pa pb fun pab => .jnz pab
          (cbL2 (.lshr i32) (.var a) (.imm 1) fun pa2 =>
          cbL2 (.lshr i32) (.var lit) (.imm 1) fun pl => cbC32 .ne pa2 pl fun pal => .jnz pal
            (cbL2 (.lshr i32) (.var b) (.imm 1) fun pb2 =>
            cbL2 (.lshr i32) (.var lit) (.imm 1) fun pl2 => cbC32 .ne pb2 pl2 fun pbl => .jnz pbl
              (cbC64 .uge (.var cnt) (.var cap) fun pcap => .jnz pcap (.ret (.imm 0, ()))
                (.group (sig := [[i32]])
                  (fun _Js1 => .cons (fun phi =>
                    .group (sig := [[i32]])
                      (fun _Js2 => .cons (fun plo =>
                        cbL2 (.mul i64) (.var cnt) (.imm 8) fun po1 =>
                        cbL2 (.add i64) (.var out) po1 fun po2 =>
                        cbL1 (.zext 32 64) (.var phi.1) fun pz1 =>
                        cbL2 (.shl i64) pz1 (.imm 32) fun psh =>
                        cbL1 (.zext 32 64) (.var plo.1) fun pz2 =>
                        cbL2 (.or i64) psh pz2 fun pw =>
                        .store pw po2
                          (cbL2 (.add i64) (.var cnt) (.imm 1) fun pc => .jump Js.1 (pc, ()))) .nil)
                      fun Jlo => cbC32 .ult (.var b) (.var a) fun c =>
                        .jnz c (.jump Jlo.1 (.var a, ())) (.jump Jlo.1 (.var b, ()))) .nil)
                  fun Jhi => cbC32 .ult (.var b) (.var a) fun c =>
                    .jnz c (.jump Jhi.1 (.var b, ())) (.jump Jhi.1 (.var a, ()))))
              (.jump Js.1 (.var cnt, ())))
            (.jump Js.1 (.var cnt, ())))
          (.jump Js.1 (.var cnt, ())))
        (.jump Js.1 (.var cnt, ())))
      (.jump Js.1 (.var cnt, ())))
    (.jump Js.1 (.var cnt, ()))

private theorem condbin_emit_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {Jcr2 : Cont [i64]}
    {F_cur : List (List Nat)} {h : FullHdr} {hp out cnt cap : BitVec 64}
    {lit a b k cr csz32 : BitVec 32} {found ok : Bool} {vs : ArrVals} {out1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hvs : CongValsSound F_cur h.cur_vars.toNat vs.values)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cr.toNat = false)
    (hcsz_eq : arenaClauseSize vs.arena cr.toNat = csz32.toNat)
    (hcbnd : cr.toNat + 3 + csz32.toNat ≤ vs.arena.length)
    (hout1 : CbOutInv F_cur hp out cap lit h vs R cnt out1 m2)
    (hok : ok = true → CbLitsInv h vs cr lit a b k found csz32.toNat)
    (hQ : ∀ (cnt' : BitVec 64) (out' : List (BitVec 64)) (m' : Mem 64),
      out'.length = cap.toNat → cnt'.toNat ≤ cap.toNat → SortedRange64 out' 0 cnt'.toNat →
      (∀ k < cnt'.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat (out'[k]?.getD 0#64)) →
      (Eq (h.At hp) ⋆ ArrSet h congCopyCondbinArrs vs ⋆ array64 out out' ⋆ R) m' →
      Q (cnt', ()) m')
    (hJcr2 : ∀ (st : BitVec 64 × List (BitVec 64)) (m' : Mem 64),
      CbOutInv F_cur hp out cap lit h vs R st.1 st.2 m' → Jcr2 (st.1, ()) m') :
    wp Γ Q X (condbinEmitAst Jcr2 out cnt cap lit a b k found ok) m2 := by
  refine wp_join_state (ts := [i64]) (α := BitVec 64 × List (BitVec 64))
    (fun st => (st.1, ())) (fun st m' => CbOutInv F_cur hp out cap lit h vs R st.1 st.2 m')
    (fun _ st m' hs => by rw [Blocks.get_here]; exact hJcr2 st m' hs) fun Jcr3 hJcr3 => ?_
  have hskip : wp Γ Q X (.jump Jcr3 (.var cnt, ())) m2 :=
    head_wp_jump rfl rfl (hJcr3 (cnt, out1) m2 hout1)
  have ne_div2 : ∀ x y : BitVec 32, x >>> (1 : Nat) ≠ y >>> (1 : Nat) → x.toNat / 2 ≠ y.toNat / 2 :=
    fun x y hne heq => hne (BitVec.eq_of_toNat_eq (by rw [cb_lshr1_32, cb_lshr1_32, heq]))
  refine head_wp_jnz (vc := ok) rfl (fun hok_t => head_wp_jnz (vc := found) rfl (fun _ =>
    cb_jnz_eq (va := k) (vb := 2#32) rfl rfl (fun hk2 =>
      head_wp_lshr_imm (va := a) rfl rfl <| head_wp_lshr_imm (va := b) rfl rfl <|
      cb_jnz_ne (va := a >>> (1 : Nat)) (vb := b >>> (1 : Nat)) rfl rfl (fun hne_ab' =>
      head_wp_lshr_imm (va := a) rfl rfl <| head_wp_lshr_imm (va := lit) rfl rfl <|
      cb_jnz_ne (va := a >>> (1 : Nat)) (vb := lit >>> (1 : Nat)) rfl rfl (fun hne_al' =>
      head_wp_lshr_imm (va := b) rfl rfl <| head_wp_lshr_imm (va := lit) rfl rfl <|
      cb_jnz_ne (va := b >>> (1 : Nat)) (vb := lit >>> (1 : Nat)) rfl rfl (fun hne_bl' =>
      cb_jnz_uge (va := cnt) (vb := cap) rfl rfl
        (fun _ => head_wp_ret rfl <| hQ 0#64 out1 m2 hout1.1 (Nat.zero_le _)
          (fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _))
          (fun _ hm => absurd hm (Nat.not_lt_zero _)) (cb_pack hout1.2.2.2))
        (fun hcnt_lt => ?_))
      (fun _ => hskip)) (fun _ => hskip)) (fun _ => hskip)) (fun _ => hskip))
    (fun _ => hskip)) (fun _ => hskip)
  obtain ⟨_, ha_inv, hb_inv, hcov_j⟩ := hok hok_t
  have hk_n : k.toNat = 2 := by rw [hk2]; rfl
  have ha_lt := (ha_inv (hk_n.symm ▸ (by decide))).1
  have hb_lt := (hb_inv hk_n).1
  have hne_ab := ne_div2 a b hne_ab'
  have hne_al := ne_div2 a lit hne_al'
  have hne_bl := ne_div2 b lit hne_bl'
  have hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat, a.toNat, b.toNat]) := by
    refine cg_unassigned_clause_entails har hvs hcr_mem hng
      (unass := [lit.toNat, a.toNat, b.toNat]) ?_
    intro l hl
    obtain ⟨j, hj, hlj⟩ := arenaClauseLits_elem_exists (hcsz_eq.symm ▸ hcbnd) hl
    have hj_c : j < csz32.toNat := hcsz_eq ▸ hj
    have hc := hcov_j j hj_c; dsimp only at hc
    rw [List.getElem?_eq_getElem (cb_add_lt hj_c hcbnd), Option.getD_some, hlj] at hc
    rcases hc with h255 | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl h255
    · exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun hi32 => (hi32, ()))
    (fun hi32 => (b.toNat < a.toNat ∧ hi32 = b) ∨ (a.toNat ≤ b.toNat ∧ hi32 = a))
    (fun _ hi32 hhi => by
      rw [Blocks.get_here]; dsimp only
      refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun lo32 => (lo32, ()))
        (fun lo32 => (b.toNat < a.toNat ∧ lo32 = a) ∨ (a.toNat ≤ b.toNat ∧ lo32 = b))
        (fun _ lo32 hlo => by
          rw [Blocks.get_here]; dsimp only
          have helem : CondBinElemOk F_cur h.cur_vars.toNat lit.toNat
              ((BitVec.setWidth 64 hi32 <<< 32) ||| BitVec.setWidth 64 lo32) := by
            rcases hhi with ⟨hba, rfl⟩ | ⟨hnba, rfl⟩
            · rcases hlo with ⟨_, rfl⟩ | ⟨hn, _⟩
              · exact condBinElemOk_mk_swap ha_lt hb_lt hne_ab hne_al hne_bl hent
              · exact absurd hba (Nat.not_lt.mpr hn)
            · rcases hlo with ⟨hba, _⟩ | ⟨_, rfl⟩
              · exact absurd hba (Nat.not_lt.mpr hnba)
              · exact condBinElemOk_mk ha_lt hb_lt hne_ab hne_al hne_bl hent
          have hcnt1' : (cnt + 1#64).toNat = cnt.toNat + 1 := cb_add64_1_lt hcnt_lt
          have hci : cnt.toNat < out1.length := hout1.1.symm ▸ hcnt_lt
          exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
            head_wp_shl_imm rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_or rfl rfl <|
            head_wp_store rfl (cb_addr8 out cnt) (cb_mem_st_out hci _ hout1.2.2.2) fun m' hm' =>
            head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
              hJcr3 (cnt + 1#64, out1.set cnt.toNat _) m'
                ⟨List.length_set.trans hout1.1, hcnt1'.symm ▸ Nat.succ_le_of_lt hcnt_lt,
                  fun m hm => by
                    rw [hcnt1'] at hm
                    by_cases hmc : m = cnt.toNat
                    · rw [hmc, List.getElem?_set_self hci, Option.getD_some]; exact helem
                    · rw [List.getElem?_set_ne (Ne.symm hmc)]
                      exact hout1.2.2.1 m (cb_lt_of_lt_succ_ne hm hmc), hm'⟩)
        fun _ hJlo => cb_jnz_ult rfl rfl
          (fun hlt => head_wp_jump rfl rfl (hJlo a (Or.inl ⟨hlt, rfl⟩)))
          (fun hle => head_wp_jump rfl rfl (hJlo b (Or.inr ⟨hle, rfl⟩))))
    fun _ hJhi => cb_jnz_ult rfl rfl
      (fun hlt => head_wp_jump rfl rfl (hJhi b (Or.inl ⟨hlt, rfl⟩)))
      (fun hle => head_wp_jump rfl rfl (hJhi a (Or.inr ⟨hle, rfl⟩)))

/-! ## 3. Clause Literal-Scan Loop (`condbin_lits_wp`) -/

private noncomputable abbrev condbinLitsAst (Jl : Cont [i32, i32, i32, .bool, .bool, i32])
    (arenaPtr valuesPtr : BitVec 64) (cr lit csz : BitVec 32) : Expr Val Cont [i64] :=
  .group (sig := [[i32, i32, i32, .bool, i32]])
    (fun Js3 => .cons (fun p47 =>
      cbC32 .ult (.var p47.2.2.2.2.1) (.var csz) fun p48 =>
      .jnz p48
        (cbL1 (.zext 32 64) (.var cr) fun p49 =>
        cbL2 (.add i64) p49 (.imm 3) fun p50 =>
        cbL1 (.zext 32 64) (.var p47.2.2.2.2.1) fun p51 =>
        cbL2 (.add i64) p50 p51 fun p52 =>
        cbL2 (.mul i64) p52 (.imm 4) fun p53 =>
        cbL2 (.add i64) (.var arenaPtr) p53 fun p54 => .load i32 p54 fun ld =>
        cbL1 (.zext 32 64) (.var ld) fun p55 =>
        cbL2 (.add i64) (.var valuesPtr) p55 fun p56 => .load i8 p56 fun ld8 =>
        cbL1 (.trunc 32 8) (.imm 0) fun p57 =>
        cbL1 (.sext 8 32) (.var ld8) fun p58 => cbL1 (.sext 8 32) p57 fun p59 =>
        cbC32 .sgt p58 p59 fun p60 =>
        .jnz p60
          (.jump Jl (.var p47.1, .var p47.2.1, .var p47.2.2.1, .var p47.2.2.2.1,
            .imm false, .var p47.2.2.2.2.1, ()))
          (.group (sig := [[i32, i32, i32, .bool, .bool]])
            (fun _Js => .cons (fun p =>
              cbL2 (.add i32) (.var p47.2.2.2.2.1) (.imm 1) fun p61 =>
              .jump Js3.1 (.var p.1, .var p.2.1, .var p.2.2.1, .var p.2.2.2.1, p61, ())) .nil)
            fun Js4 =>
            cbL1 (.trunc 32 8) (.imm 0) fun p61 =>
            cbL1 (.sext 8 32) (.var ld8) fun p62 => cbL1 (.sext 8 32) p61 fun p63 =>
            cbC32 .eq p62 p63 fun p64 =>
            .jnz p64
              (.group (sig := [[i32, i32, i32, .bool, .bool]])
                (fun _Js => .cons (fun p =>
                  .jump Js4.1 (.var p.1, .var p.2.1, .var p.2.2.1, .var p.2.2.2.1,
                    .var p.2.2.2.2.1, ())) .nil)
                fun Js5 =>
                cbC32 .eq (.var ld) (.var lit) fun plit =>
                .jnz plit
                  (.jump Js5.1 (.var p47.1, .var p47.2.1, .var p47.2.2.1,
                    .imm true, .imm true, ()))
                  (.group (sig := [[i32, i32, i32, .bool]])
                    (fun _Js => .cons (fun p =>
                      .jump Js5.1 (.var p.1, .var p.2.1, .var p.2.2.1,
                        .var p47.2.2.2.1, .var p.2.2.2.1, ())) .nil)
                    fun Js6 =>
                    cbC32 .eq (.var p47.2.2.1) (.imm 0) fun pk0 =>
                    .jnz pk0
                      (.jump Js6.1 (.var ld, .var p47.2.1, .imm 1, .imm true, ()))
                      (cbC32 .eq (.var p47.2.2.1) (.imm 1) fun pk1 =>
                      .jnz pk1
                        (.jump Js6.1 (.var p47.1, .var ld, .imm 2, .imm true, ()))
                        (.jump Jl (.var p47.1, .var p47.2.1, .var p47.2.2.1,
                          .var p47.2.2.2.1, .imm false, .var p47.2.2.2.2.1, ())))))
              (.jump Js4.1 (.var p47.1, .var p47.2.1, .var p47.2.2.1,
                .var p47.2.2.2.1, .imm true, ()))))
        (.jump Jl (.var p47.1, .var p47.2.1, .var p47.2.2.1, .var p47.2.2.2.1,
          .imm true, .var p47.2.2.2.2.1, ()))) .nil)
    fun Js3 => .jump Js3.1 (.imm 0, .imm 0, .imm 0, .imm false, .imm 0, ())

private theorem condbin_lits_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Jl : Cont [i32, i32, i32, .bool, .bool, i32]}
    {F_cur : List (List Nat)} {h : FullHdr} {hp out : BitVec 64}
    {lit cr csz32 : BitVec 32} {vs : ArrVals} {out1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hal : h.arena_len.toNat ≤ h.arena_cap.toNat) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hval_len : vs.values.length = 2 * h.max_vars.toNat)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hvs : CongValsSound F_cur h.cur_vars.toNat vs.values)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cr.toNat = false)
    (hcsz_eq : arenaClauseSize vs.arena cr.toNat = csz32.toNat)
    (hcbnd : cr.toNat + 3 + csz32.toNat ≤ h.arena_len.toNat)
    (hm1 : CbMem hp out h vs out1 R m1)
    (hJl : ∀ (a b k : BitVec 32) (found ok : Bool) (i : BitVec 32),
      (ok = true → CbLitsInv h vs cr lit a b k found csz32.toNat) →
      Jl (a, b, k, found, ok, i, ()) m1) :
    wp Γ Q X (condbinLitsAst Jl h.arena h.values cr lit csz32) m1 := by
  have har_bd : cr.toNat + 3 + csz32.toNat ≤ vs.arena.length :=
    har_len.symm ▸ Nat.le_trans hcbnd hal
  refine wp_while_state_pure (ts := [i32, i32, i32, .bool, i32])
    (α := BitVec 32 × BitVec 32 × BitVec 32 × Bool × BitVec 32)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, ()))
    (fun st => csz32.toNat - st.2.2.2.2.toNat)
    (fun st => st.2.2.2.2.toNat ≤ csz32.toNat ∧
      CbLitsInv h vs cr lit st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.toNat)
    (fun Jli hJli => head_wp_jump rfl rfl <| hJli (0#32, 0#32, 0#32, false, 0#32)
      ⟨Nat.zero_le _, Or.inl rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
    (fun Jli ⟨a, b, k, found, i⟩ ⟨hi_le, hk_dom, ha_inv, hb_inv, hcov⟩ ihl => ?_)
  dsimp only [Blocks.get_here]
  dsimp only at hi_le hk_dom ha_inv hb_inv hcov
  refine cb_jnz_ult (va := i) (vb := csz32) rfl rfl (fun hi_lt => ?_) (fun hi_ge =>
    head_wp_jump rfl rfl <| hJl a b k found true i fun _ =>
      Nat.le_antisymm hi_le hi_ge ▸ ⟨hk_dom, ha_inv, hb_inv, hcov⟩)
  have hcr3_bd : cr.toNat + 3 + i.toNat < vs.arena.length := cb_add_lt hi_lt har_bd
  let l32 := vs.arena[cr.toNat + 3 + i.toNat]'hcr3_bd
  have hl32_lt : l32.toNat < 2 * h.cur_vars.toNat :=
    har.lits_lt cr.toNat hcr_mem hng _
      (arena_lit_mem_clauseLits vs.arena cr.toNat i.toNat (hcsz_eq.symm ▸ hi_lt)
        (hcsz_eq.symm ▸ har_bd))
  have hl32_val : l32.toNat < vs.values.length :=
    hval_len.symm ▸ Nat.lt_of_lt_of_le hl32_lt (Nat.mul_le_mul_left 2 hcv)
  let v8 := vs.values[l32.toNat]'hl32_val
  have hv8_dom : v8 = 0#8 ∨ v8 = 1#8 ∨ v8 = 255#8 := by
    have hd := hvs.domain l32.toNat hl32_lt
    rwa [List.getElem?_eq_getElem hl32_val, Option.getD_some] at hd
  have hstep_i : (i + 1#32).toNat = i.toNat + 1 := cb_add32_1_lt hi_lt
  have hl_at : (vs.arena[cr.toNat + 3 + i.toNat]?.getD 0#32).toNat = l32.toNat := by
    rw [List.getElem?_eq_getElem hcr3_bd, Option.getD_some]
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| cb_ld32 (cb_addr_ar3j h.arena cr i) (cb_mem_arena hcr3_bd hm1) <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_load rfl (cb_addr_i8 h.values l32 ▸ cb_mem_vals hl32_val hm1) <|
    cb_jnz_sext_sgt0 (v := v8)
      (fun _ => head_wp_jump rfl rfl <| hJl a b k found false i fun h => Bool.noConfusion h)
      fun hv_nsgt => ?_
  refine wp_join_state_pure (ts := [i32, i32, i32, .bool, .bool])
    (α := BitVec 32 × BitVec 32 × BitVec 32 × Bool)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2, true, ()))
    (fun st => CbLitsInv h vs cr lit st.1 st.2.1 st.2.2.1 st.2.2.2 (i.toNat + 1))
    (fun _ ⟨a', b', k', f'⟩ hinv' => by
      rw [Blocks.get_here]; dsimp only
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ihl (a', b', k', f', i + 1#32) (hstep_i.symm ▸ cb_sub_succ hi_lt)
          ⟨hstep_i.symm ▸ Nat.succ_le_of_lt hi_lt, hstep_i.symm ▸ hinv'⟩)
    fun Js_step hJs_step => cb_jnz_sext_eq0 (v := v8)
      (fun hv_sext => by
        have hv0 : v8 = 0#8 := by
          rcases hv8_dom with h0 | h1 | h255
          · exact h0
          · rw [h1] at hv_sext; exact absurd hv_sext (by decide)
          · rw [h255] at hv_sext; exact absurd hv_sext (by decide)
        have hv_at : vs.values[l32.toNat]?.getD 0#8 = 0#8 := by
          rw [List.getElem?_eq_getElem hl32_val, Option.getD_some]; exact hv0
        refine wp_join_state_pure (ts := [i32, i32, i32, .bool, .bool])
          (α := BitVec 32 × BitVec 32 × BitVec 32 × Bool)
          (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2, true, ()))
          (fun st => CbLitsInv h vs cr lit st.1 st.2.1 st.2.2.1 st.2.2.2 (i.toNat + 1))
          (fun _ st hst => by rw [Blocks.get_here]; exact hJs_step st hst)
          fun Jv0 hJv0 => cb_jnz_eq (va := l32) (vb := lit) rfl rfl
            (fun hlit_eq => head_wp_jump rfl rfl <| hJv0 (a, b, k, true)
              ⟨hk_dom, ha_inv, hb_inv, fun j hj => by
                by_cases hji : j = i.toNat
                · subst hji; dsimp only; rw [hl_at]
                  exact Or.inr (Or.inl ⟨rfl, congrArg BitVec.toNat hlit_eq⟩)
                · rcases hcov j (cb_lt_of_lt_succ_ne hj hji) with h | ⟨_, h⟩ | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl ⟨rfl, h⟩)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr h))⟩)
            fun _ => wp_join_state_pure (ts := [i32, i32, i32, .bool])
              (α := BitVec 32 × BitVec 32 × BitVec 32)
              (fun st => (st.1, st.2.1, st.2.2, true, ()))
              (fun st => CbLitsInv h vs cr lit st.1 st.2.1 st.2.2 found (i.toNat + 1))
              (fun _ st hst => by
                rw [Blocks.get_here]; exact hJv0 (st.1, st.2.1, st.2.2, found) hst)
              fun Jk hJk => cb_jnz_eq (va := k) (vb := 0#32) rfl rfl
                (fun hk0 => head_wp_jump rfl rfl <| hJk (l32, b, 1#32)
                  ⟨Or.inr (Or.inl rfl), fun _ => ⟨hl32_lt, hv_at⟩,
                    fun h => absurd h (show (1#32 : BitVec 32).toNat ≠ 2 by decide), fun j hj => by
                      by_cases hji : j = i.toNat
                      · subst hji; dsimp only; rw [hl_at]
                        exact Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, rfl⟩))
                      · rcases hcov j (cb_lt_of_lt_succ_ne hj hji) with h | h | ⟨hk1, _⟩ | ⟨hk2, _⟩
                        · exact Or.inl h
                        · exact Or.inr (Or.inl h)
                        · rw [hk0] at hk1; exact absurd hk1 (by decide)
                        · rw [hk0] at hk2; exact absurd hk2 (by decide)⟩)
                fun _ => cb_jnz_eq (va := k) (vb := 1#32) rfl rfl
                  (fun hk1 => head_wp_jump rfl rfl <| hJk (a, l32, 2#32)
                    ⟨Or.inr (Or.inr rfl), fun _ => ha_inv (hk1.symm ▸ Nat.le_refl _),
                      fun _ => ⟨hl32_lt, hv_at⟩, fun j hj => by
                        by_cases hji : j = i.toNat
                        · subst hji; dsimp only; rw [hl_at]
                          exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
                        · rcases hcov j (cb_lt_of_lt_succ_ne hj hji) with h | h | ⟨_, ha⟩ | ⟨hk2, _⟩
                          · exact Or.inl h
                          · exact Or.inr (Or.inl h)
                          · exact Or.inr (Or.inr (Or.inl
                              ⟨show 1 ≤ (2#32 : BitVec 32).toNat by decide, ha⟩))
                          · rw [hk1] at hk2; exact absurd hk2 (by decide)⟩)
                  fun _ => head_wp_jump rfl rfl <|
                    hJl a b k found false i fun h => Bool.noConfusion h)
      fun hv_ne0 => head_wp_jump rfl rfl <| by
        have hv255 : v8 = 255#8 := by
          rcases hv8_dom with h0 | h1 | h255
          · rw [h0] at hv_ne0; exact absurd rfl hv_ne0
          · rw [h1] at hv_nsgt; exact absurd hv_nsgt (by decide)
          · exact h255
        exact hJs_step (a, b, k, found) ⟨hk_dom, ha_inv, hb_inv, fun j hj => by
          by_cases hji : j = i.toNat
          · subst hji; dsimp only; rw [hl_at]
            exact Or.inl (by rw [List.getElem?_eq_getElem hl32_val, Option.getD_some]; exact hv255)
          · exact hcov j (cb_lt_of_lt_succ_ne hj hji)⟩

/-! ## 4. Canonical Top-Level WP Theorem (`kissat_congruence_copy_condbin_wp`) -/

/-- Canonical WP soundness proof for `kissat_congruence_copy_condbin`. -/
public theorem kissat_congruence_copy_condbin_wp (Γ : Env)
    (hSort : Γ.Has "kissat_congruence_u64_sort" congU64SortSpec) :
    ∀ a m Q X, congCopyCondbinSpec a m Q X →
      Func.wp Γ kissat_congruence_copy_condbin_body a m Q X := by
  rintro ⟨hp, lit, out, cap, ⟨⟩⟩ m0 Q X
    ⟨F_cur, h, vs, out0, R, hbd, hlen, har, hmws, hvs, _, hdm, hlit, hcap_len, hcap_bd, hm0, hQ⟩
  dsimp only [Func.wp, kissat_congruence_copy_condbin_body]
  have hm0 := cb_unpack hm0
  have hcv := hbd.cur_vars_le
  have hal := hbd.arena_len_le
  have hwc := hbd.wcap_lt; unfold dimacsBound at hwc
  have hwl := hbd.wlen_le
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hwstk_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have h2l1 : 2 * lit.toNat + 1 < vs.watch_vec.length := hwv_len.symm ▸ cb_two_mul_lt hlit hcv
  have h2l0 : 2 * lit.toNat < vs.watch_vec.length := Nat.lt_trans (Nat.lt_succ_self _) h2l1
  rw [ModeWatchesInv, ite_eq_right (fun h0 => absurd h0 hdm)] at hmws
  have hwsl := hmws.slices lit.toNat hlit
  have hwb := hmws.layout.bounds lit.toNat hlit
  have h1_w : (vs.watch_vec[2 * lit.toNat]'h2l0).toNat = watchOff vs.watch_vec lit.toNat := by
    simp only [watchOff, List.getElem?_eq_getElem h2l0, Option.getD_some]
  have h2_w : (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat = watchSize vs.watch_vec lit.toNat := by
    simp only [watchSize, List.getElem?_eq_getElem h2l1, Option.getD_some]
  let ofs0 : BitVec 64 := (vs.watch_vec[2 * lit.toNat]'h2l0).setWidth 64
  let end0 : BitVec 64 := ofs0 + (vs.watch_vec[2 * lit.toNat + 1]'h2l1).setWidth 64
  have hofs0 : ofs0.toNat = watchOff vs.watch_vec lit.toNat := (cb_z64 _).trans h1_w
  have hend0_lt64 : watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hwb hwl) hwc) (by decide)
  have hend0 : end0.toNat = watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat := by
    dsimp only [end0, ofs0]
    rw [cb_add64 (by rw [cb_z64, cb_z64, h1_w, h2_w]; exact hend0_lt64), cb_z64, cb_z64, h1_w, h2_w]
  have hend0_le : end0.toNat ≤ vs.watch_stk.length :=
    hwstk_len.symm ▸ hend0.symm ▸ Nat.le_trans hwb hwl
  have ha_wvec0 : h.watch_vec + (lit.setWidth 64 <<< (1 : Nat)) * 4#64 =
      h.watch_vec + BitVec.ofNat 64 (i32.bytes * (2 * lit.toNat)) := by
    rw [cb_u32_shl1]; exact cb_addr4_n h.watch_vec _
  have ha_wvec1 : h.watch_vec + ((lit.setWidth 64 <<< (1 : Nat)) + 1#64) * 4#64 =
      h.watch_vec + BitVec.ofNat 64 (i32.bytes * (2 * lit.toNat + 1)) := by
    rw [cb_u32_shl1, ← BitVec.ofNat_add]; exact cb_addr4_n h.watch_vec _
  refine cb_ld_hdr (by decide) h.slice_watch_vec hm0 <|
    cb_ld_hdr (by decide) h.slice_watch_stk hm0 <|
    cb_ld_hdr (by decide) h.slice_arena hm0 <|
    cb_ld_hdr (by decide) h.slice_values hm0 <|
    cb_ld_hdr (by decide) h.slice_arena_len hm0 <|
    head_wp_zext rfl (by decide) <| head_wp_shl_imm rfl rfl <|
    cb_ld32 ha_wvec0 (cb_mem_wvec h2l0 hm0) <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| cb_ld32 ha_wvec1 (cb_mem_wvec h2l1 hm0) <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl ?_
  refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 64))
    (fun st => (st.1, st.2.1, ()))
    (fun st m1 => CbOutInv F_cur hp out cap lit h vs R st.2.1 st.2.2 m1)
    (fun _ ⟨_, cnt, out1⟩ m1 hout1 => by
      rw [Blocks.get_here]; dsimp only
      exact condbin_dedup_wp hSort hcap_bd hout1 hQ)
    fun Js hJs => wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 64))
      (fun st => (st.1, st.2.1, ())) (fun st => end0.toNat - st.1.toNat)
      (fun st m1 => ofs0.toNat ≤ st.1.toNat ∧ st.1.toNat ≤ end0.toNat ∧
        DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
          lit.toNat st.1.toNat (end0.toNat - st.1.toNat) ∧
        CbOutInv F_cur hp out cap lit h vs R st.2.1 st.2.2 m1)
      (fun Jw hJw => head_wp_jump rfl rfl <| hJw (ofs0, 0#64, out0) m0
        ⟨Nat.le_refl _, hofs0.symm ▸ hend0.symm ▸ Nat.le_add_right _ _,
          by rw [hend0, hofs0, Nat.add_sub_cancel_left]; exact hwsl,
          hcap_len, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _), hm0⟩)
      fun Jw ⟨p, cnt, out1⟩ m1 ⟨hpo, hpe, hslice, hout1⟩ ihw => ?_
  rw [Blocks.get_here]; dsimp only
  refine cb_jnz_ult (va := p) (vb := end0) rfl rfl (fun hp_lt => ?_)
    (fun _ => head_wp_jump rfl rfl <| hJs (p, cnt, out1) m1 hout1)
  have hp_stk : p.toNat < vs.watch_stk.length := Nat.lt_of_lt_of_le hp_lt hend0_le
  obtain ⟨w0, hw0, hw_case⟩ := @cg_slice_pop_step F_cur h.cur_vars.toNat
    h.arena_len.toNat vs.arena vs.watch_stk h.dense_mode lit.toNat p.toNat (end0.toNat - p.toNat)
    (by rw [ite_eq_right (fun h0 => absurd h0 hdm)]; exact hslice) (Nat.sub_pos_of_lt hp_lt)
  rw [ite_eq_right (fun h0 => absurd h0 hdm)] at hw_case
  have hw0_at : vs.watch_stk[p.toNat]'hp_stk = w0 :=
    Option.some.inj <| (List.getElem?_eq_getElem hp_stk).symm.trans hw0
  refine cb_ld32 (cb_addr_mul h.watch_stk p 4 (by decide))
    (hw0_at ▸ cb_mem_wstk hp_stk hout1.2.2.2) <|
    wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 64))
      (fun st => (st.1, st.2.1, ()))
      (fun st m2 => p.toNat < st.1.toNat ∧ st.1.toNat ≤ end0.toNat ∧
        DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
          lit.toNat st.1.toNat (end0.toNat - st.1.toNat) ∧
        CbOutInv F_cur hp out cap lit h vs R st.2.1 st.2.2 m2)
      (fun _ ⟨p', cnt', out2⟩ m2 ⟨hpp', hp'e, hsl', hout2⟩ => by
        rw [Blocks.get_here]; dsimp only
        exact head_wp_jump rfl rfl <| ihw (p', cnt', out2) m2 (Nat.sub_lt_sub_left hp_lt hpp')
          ⟨Nat.le_trans hpo (Nat.le_of_lt hpp'), hp'e, hsl', hout2⟩)
      fun Jstep hJstep => head_wp_and rfl rfl <| cb_jnz_ne rfl rfl
        (fun hbin => head_wp_add rfl rfl <| head_wp_jump rfl rfl <| by
          rcases hw_case with ⟨_, _, hsl1⟩ | ⟨h0, _⟩
          · have hp1 : (p + 1#64).toNat = p.toNat + 1 := cb_add64_1_lt hp_lt
            refine hJstep (p + 1#64, cnt, out1) m1
              ⟨hp1.symm ▸ Nat.lt_succ_self _, hp1.symm ▸ Nat.succ_le_of_lt hp_lt, ?_, hout1⟩
            rw [hp1]; simpa only [Nat.sub_add_eq] using hsl1
          · exact absurd h0 hbin)
        fun hnl => head_wp_add rfl rfl <| cb_jnz_uge (vb := end0) rfl rfl
          (fun _ => head_wp_jump rfl rfl <| hJs (p, cnt, out1) m1 hout1) fun _ => by
            rcases hw_case with ⟨hbin, _⟩ | ⟨_, h2rem, cr, hcr_at, hcr_mem, hsl2⟩
            · exact absurd hnl hbin
            · have hp2_le : p.toNat + 2 ≤ end0.toNat :=
                Nat.add_comm 2 p.toNat ▸ Nat.add_le_of_le_sub hpe h2rem
              have hp1_lt : p.toNat + 1 < end0.toNat :=
                Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hp2_le
              have hp1_stk : p.toNat + 1 < vs.watch_stk.length := Nat.lt_of_lt_of_le hp1_lt hend0_le
              have hp1 : (p + 1#64).toNat = p.toNat + 1 := cb_add64_1_lt hp_lt
              have hp2 : (p + 2#64).toNat = p.toNat + 2 :=
                cb_add64_k p 2 (Nat.lt_of_le_of_lt hp2_le end0.isLt)
              have hcr_val : vs.watch_stk[p.toNat + 1]'hp1_stk = cr :=
                Option.some.inj <| (List.getElem?_eq_getElem hp1_stk).symm.trans hcr_at
              refine head_wp_add rfl rfl <|
                cb_ld32 (hp1 ▸ cb_addr_mul h.watch_stk (p + 1#64) 4 (by decide))
                  (hcr_val ▸ cb_mem_wstk hp1_stk hout1.2.2.2) <|
                head_wp_add rfl rfl <| wp_join_state (ts := [i64])
                  (α := BitVec 64 × List (BitVec 64))
                  (fun st => (st.1, ()))
                  (fun st m2 => CbOutInv F_cur hp out cap lit h vs R st.1 st.2 m2)
                  (fun _ ⟨cnt', out2⟩ m2 hout2 => by
                    rw [Blocks.get_here]; dsimp only
                    refine head_wp_jump rfl rfl <| hJstep (p + 2#64, cnt', out2) m2
                      ⟨hp2.symm ▸ Nat.lt_add_of_pos_right (by decide), hp2.symm ▸ hp2_le, ?_, hout2⟩
                    rw [hp2]; rw [ite_eq_right (fun h0 => absurd h0 hdm)] at hsl2
                    simpa only [Nat.sub_add_eq] using hsl2)
                  fun Jcr hJcr => head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
                    cb_jnz_ult rfl rfl (fun hcr2_bv => ?_)
                      (fun _ => head_wp_jump rfl rfl <| hJcr (cnt, out1) m1 hout1)
              have hcr2 : cr.toNat + 2 < h.arena_len.toNat := cb_u32_add2_toNat cr ▸ hcr2_bv
              have hcr2_ar : cr.toNat + 2 < vs.arena.length :=
                har_len.symm ▸ Nat.lt_of_lt_of_le hcr2 hal
              have hcr0_ar : cr.toNat < vs.arena.length :=
                Nat.lt_of_le_of_lt (Nat.le_add_right cr.toNat 2) hcr2_ar
              let hdr32 := vs.arena[cr.toNat]'hcr0_ar
              let csz32 := vs.arena[cr.toNat + 2]'hcr2_ar
              have ha_cr0 : h.arena + cr.setWidth 64 * 4#64 =
                  h.arena + BitVec.ofNat 64 (i32.bytes * cr.toNat) :=
                cb_z64 cr ▸ cb_addr_mul h.arena (cr.setWidth 64) 4 (by decide)
              refine head_wp_zext rfl (by decide) <|
                cb_ld32 ha_cr0 (cb_mem_arena hcr0_ar hout1.2.2.2) <|
                head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
                cb_ld32 (cb_addr_ar2 h.arena cr) (cb_mem_arena hcr2_ar hout1.2.2.2) <|
                wp_join_state (ts := [i64]) (α := BitVec 64 × List (BitVec 64))
                  (fun st => (st.1, ()))
                  (fun st m2 => CbOutInv F_cur hp out cap lit h vs R st.1 st.2 m2)
                  (fun _ st m2 hs => by rw [Blocks.get_here]; exact hJcr st m2 hs)
                  fun Jcr2 hJcr2 =>
                    let hskip2 := head_wp_jump rfl rfl <| hJcr2 (cnt, out1) m1 hout1
                    head_wp_or (va := 524288#32) (vb := 4194304#32) rfl rfl <|
                    head_wp_and (va := hdr32) (vb := 4718592#32) rfl rfl <|
                    cb_jnz_eq (va := hdr32 &&& 4718592#32) (vb := 0#32) rfl rfl
                      (fun hflg0 => cb_jnz_uge rfl rfl
                        (fun _ => head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
                          head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
                          cb_jnz_ult (va := cr.setWidth 64 + 2#64 + csz32.setWidth 64)
                            (vb := h.arena_len) rfl rfl (fun hcbnd_bv => ?_) fun _ => hskip2)
                        fun _ => hskip2)
                      fun _ => hskip2
              have hng : arenaClauseGarb vs.arena cr.toNat = false := by
                unfold arenaClauseGarb arenaHdr
                rw [List.getElem?_eq_getElem hcr0_ar, Option.getD_some]
                change (hdr32 &&& 524288#32 != 0#32) = false
                have h52 : (hdr32 &&& 524288#32) = 0#32 := by
                  have hd : (4718592#32 &&& 524288#32) = 524288#32 := by decide
                  rw [← hd, ← BitVec.and_assoc, hflg0, BitVec.zero_and]
                rw [h52]; rfl
              have hcsz_eq : arenaClauseSize vs.arena cr.toNat = csz32.toNat := by
                unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2_ar, Option.getD_some]
              have hcbnd : cr.toNat + 3 + csz32.toNat ≤ h.arena_len.toNat := by
                have h1 := cb_u32_add2_u32_toNat cr csz32 ▸ hcbnd_bv
                have h2 : cr.toNat + 2 + csz32.toNat + 1 ≤ h.arena_len.toNat := Nat.succ_le_of_lt h1
                rwa [Nat.add_right_comm (cr.toNat + 2) csz32.toNat 1,
                  Nat.add_assoc cr.toNat 2 1] at h2
              exact wp_join_state (ts := [i32, i32, i32, .bool, .bool, i32])
                (α := BitVec 32 × BitVec 32 × BitVec 32 × Bool × Bool × BitVec 32)
                (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2, ()))
                (fun st m2 => m2 = m1 ∧
                  (st.2.2.2.2.1 = true → CbLitsInv h vs cr lit st.1 st.2.1 st.2.2.1
                    st.2.2.2.1 csz32.toNat))
                (fun _ ⟨a, b, k, found, ok, _⟩ m2 ⟨hm_eq, hok⟩ => by
                  subst hm_eq; rw [Blocks.get_here]; dsimp only
                  exact condbin_emit_wp har hvs hcr_mem hng hcsz_eq
                    (har_len.symm ▸ Nat.le_trans hcbnd hal) hout1 hok hQ hJcr2)
                fun Jl hJl => condbin_lits_wp hal hcv har_len hval_len har hvs hcr_mem hng
                  hcsz_eq hcbnd hout1.2.2.2 fun a b k found ok i hinv =>
                    hJl (a, b, k, found, ok, i) m1 ⟨rfl, hinv⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
