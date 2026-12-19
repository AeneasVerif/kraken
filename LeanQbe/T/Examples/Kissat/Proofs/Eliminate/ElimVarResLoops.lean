/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarResC0Sat
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Src.Eliminate
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Nested Resolution Loop WP Proof for `kissat_eliminate_variable`
(`Proofs.Eliminate.ElimVarResLoops`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Src.Eliminate LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Gates LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Common LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Public Sub-Block Expression (`@[expose] public def`) -/

c0_subexpr! evResLoopsSub from kissat_eliminate_variable_body at
  [to_jnz, jnzF, to_group, body 0, body 0, body 0, body 0, body 0, body 0, body 0,
   to_group, entry, body 0, body 0, to_jnz 2, jnzF, body 0, to_group, body 0, body 0,
   entry, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT, to_group, body 0,
   to_jnz 2, jnzF, to_group]

@[expose] public noncomputable def evResLoopsExpr (hp scap scr vals tmp ar res_sz0 r_off cv2
    lim_cls : BitVec 64) (pl nl np nn neg_off pos_mask neg_mask : BitVec 32)
    (swap0 gf rg : Bool) (Jtail : Cont [i64, i64, i64, .bool]) : Expr Val Cont [i64] :=
  evResLoopsSub hp scap neg_off pos_mask neg_mask r_off scr vals tmp cv2 pl nl np nn
    lim_cls (Jtail, ()) swap0 gf rg res_sz0 ar

/-! ## 2. Pure `Nat`/`BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem ev_take1_eq {α : Type} {xs : List α} (h : 0 < xs.length) :
    xs.take 1 = [xs[0]] := by
  cases xs with
  | nil => exact absurd h (Nat.lt_irrefl 0)
  | cons _ _ => rfl
private theorem ev_zext64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem ev_trunc32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
private theorem ev_add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem ev_add1_32 {x : BitVec 32} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 :=
  ev_add32 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) hn)
private theorem ev_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem ev_shl1_64 {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem ev_shr5_32 (x : BitVec 32) : (x >>> (5 : Nat)).toNat = x.toNat / 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
private theorem ev_div32_lt {j n : Nat} (h : j < n) : j / 32 < (n + 31) / 32 := by
  have h2 := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right (Nat.succ_le_of_lt h) 31)
  rwa [Nat.add_div_right j (by decide : 0 < 32)] at h2
private theorem ev_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem ev_mul4_eq (idx : BitVec 64) :
    idx * 4#64 = BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), show i32.bytes = 4 from rfl, Nat.mul_comm])
private theorem ev_zext_mul4 (idx : BitVec 32) :
    idx.setWidth 64 * 4#64 = BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  rw [ev_mul4_eq, ev_zext64]
private theorem ev_zext_i8 (idx : BitVec 32) :
    idx.setWidth 64 = BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [ev_zext64, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))])
private theorem ev_rp1k_mul4 (rp : BitVec 64) (k : BitVec 32) :
    (rp + 1#64 + k.setWidth 64) * 4#64 = BitVec.ofNat 64 (i32.bytes * (rp.toNat + 1 + k.toNat)) :=
  BitVec.eq_of_toNat_eq (by
    rw [ev_mul4_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show i32.bytes = 4 from rfl,
      BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, ev_zext64,
      Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
      Nat.mul_mod, Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod])
private theorem ev_rp1rl_toNat {rp rlen sc : BitVec 64}
    (hfit : rp.toNat + 1 + rlen.toNat ≤ sc.toNat) (hsc : sc.toNat < dimacsBound) :
    (rp + 1#64 + rlen).toNat = rp.toNat + 1 + rlen.toNat := by
  have hlt : rp.toNat + 1 + rlen.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hfit (Nat.lt_trans hsc (by decide))
  have h1 : (rp + 1#64).toNat = rp.toNat + 1 :=
    ev_add64 (Nat.lt_of_le_of_lt (Nat.le_add_right _ rlen.toNat) hlt)
  rw [ev_add64 (by rw [h1]; exact hlt), h1]
private theorem ev_dimacs_lt_u32 {n : Nat} (h : n < dimacsBound) : n < 2 ^ 32 :=
  Nat.lt_trans h (by decide)
private theorem ev_cv_pos_of_lt {k cv : Nat} (h : k < 2 * cv) : 0 < cv := by
  cases cv with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ _ => exact Nat.zero_lt_succ _
private theorem ev_rp_fit_of_not_ugt {rp rl sc : BitVec 64}
    (h1 : rp.toNat ≤ sc.toNat) (h2 : rl.toNat ≤ 100) (hsc : sc.toNat < dimacsBound)
    (hnot : ¬ sc.toNat < (rp + 1#64 + rl).toNat) : rp.toNat + 1 + rl.toNat ≤ sc.toNat := by
  have hlt : rp.toNat + 1 + rl.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_right h1 1) h2)
      (Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add_right hsc 1) 100) (by decide))
  have h1' : (rp + 1#64).toNat = rp.toNat + 1 :=
    ev_add64 (Nat.lt_of_le_of_lt (Nat.le_add_right _ rl.toNat) hlt)
  have hsum : (rp + 1#64 + rl).toNat = rp.toNat + 1 + rl.toNat := by
    rw [ev_add64 (by rw [h1']; exact hlt), h1']
  rw [hsum] at hnot; exact Nat.le_of_not_lt hnot
private theorem ev_bveHeapIdx_eq {h1 h2 : FullHdr} (h : h1.scratch_cap = h2.scratch_cap) :
    bveHeapIdx h1 = bveHeapIdx h2 := by unfold bveHeapIdx; rw [h]
private theorem vals_set_pair_ne_one {vals : List (BitVec 8)} {ul l : Nat}
    (hne : l ≠ ul) (h0 : vals[l]?.getD 0#8 ≠ 1#8) :
    ((vals.set ul 1#8).set (ul ^^^ 1) 0xFF#8)[l]?.getD 0#8 ≠ 1#8 := by
  by_cases h1 : l = ul ^^^ 1
  · subst h1
    by_cases hlt : (ul ^^^ 1) < (vals.set ul 1#8).length
    · rw [List.getElem?_set_self hlt, Option.getD_some]; decide
    · rw [List.getElem?_eq_none (by rw [List.length_set]; exact Nat.le_of_not_lt hlt),
        Option.getD_none]; decide
  · rw [List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm hne)]; exact h0
private theorem ev_set_res_sz_oom {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64} (hm' : (Eq (((h.set_res_sz v).set_oom 1#64).At hp) ⋆
      (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R ((h.set_res_sz v).set_oom 1#64) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl rfl hm'
private theorem ev_sr {A B C : Mem 64 → Prop} {m : Mem 64} (h : ((A ⋆ B) ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := by rw [← sep_assoc]; exact h
private theorem ev_rot2 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (B ⋆ (A ⋆ C)) m := by rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem ev_rot3 {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ D))) m) :
    (C ⋆ (A ⋆ (B ⋆ D))) m := ev_rot2 (sep_mono_r (fun _ => ev_rot2) h)
private theorem ev_focus1 {F : ElimExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp base : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (a : ArrayFieldTag) (ha : a ∈ elimVarArrs) (hp_eq : ArrayFieldTag.ptr h a = base)
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m) :
    (array (t := a.elemTy) base (vs a) ⋆
      (Eq (h.At hp) ⋆ (ArrSet h (elimVarArrs.filter (· ≠ a)) vs ⋆ (F hp h ⋆ R)))) m := by
  have h1 := ev_sep_lr4.mpr hs.mem
  rw [ArrSet.extract_filter ha elimVarArrs_nodup, arrAtom_eq_array, hp_eq] at h1
  exact ev_rot2 (sep_mono_r (fun _ => ev_sr) h1)

private def EvQPost (F : ElimExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
    CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
    TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
    ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    (2048 ≤ h'.scratch_cap.toNat →
      (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
    (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
      cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
    (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
    vs'.glue_used[23]? = vs0.glue_used[23]? →
    (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

private def E64 := Expr Val Cont [i64]
private def eZext (x : BitVec 32) (k : BitVec 64 → E64) : E64 :=
  .let_ (Op.mk (.zext 32 64) (.var x, ())) fun z => k z.fst
private def eAdd64 (a b : Arg Val i64) (k : BitVec 64 → E64) : E64 :=
  .let_ (Op.mk (.add i64) (a, b, ())) fun r => k r.fst
private def eAdd32 (a b : Arg Val i32) (k : BitVec 32 → E64) : E64 :=
  .let_ (Op.mk (.add i32) (a, b, ())) fun r => k r.fst
private def eLdHdr (hp : BitVec 64) (off : Nat) (k : Val i64 → E64) : E64 :=
  eAdd64 (.var hp) (.imm (BitVec.ofNat 64 off)) fun p => .load i64 (.var p) k
private def eStHdr (hp : BitVec 64) (off : Nat) (v : Arg Val i64) (k : E64) : E64 :=
  eAdd64 (.var hp) (.imm (BitVec.ofNat 64 off)) fun p => .store (t := i64) v (.var p) k
private def eLd32 (base : BitVec 64) (idx : BitVec 32) (k : BitVec 32 → E64) : E64 :=
  eZext idx fun z => .let_ (Op.mk (.mul i64) (.var z, .imm 4#64, ())) fun o =>
    eAdd64 (.var base) (.var o.fst) fun p => .load i32 (.var p) k
private def eLdVal8 (base : BitVec 64) (idx : BitVec 32) (k : BitVec 8 → E64) : E64 :=
  eZext idx fun z => eAdd64 (.var base) (.var z) fun p => .load i8 (.var p) k
private def eJnzCmp (op : CmpOp) {n : Nat} (a b : Arg Val (.bits n))
    (e₁ e₂ : E64) : E64 :=
  .let_ (Op.mk (.cmp op (.bits n) .bool rfl) (a, b, ())) fun c => .jnz (.var c.fst) e₁ e₂
private def eJnzI8Cmp0 (op : CmpOp) (v : BitVec 8) (e₁ e₂ : E64) : E64 :=
  .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z8 =>
  .let_ (Op.mk (.sext 8 32) (.var v, ())) fun v32 =>
  .let_ (Op.mk (.sext 8 32) (.var z8.fst, ())) fun z32 =>
  eJnzCmp op (.var v32.fst) (.var z32.fst) e₁ e₂
private def eMaskBit (scr : BitVec 64) (mask idx : BitVec 32)
    (k : Bool → E64) : E64 :=
  .let_ (Op.mk (.lshr i32) (.var idx, .imm 5#32, ())) fun sh =>
  eAdd32 (.var mask) (.var sh.fst) fun mi => eLd32 scr mi fun w =>
  .let_ (Op.mk (.and i32) (.var idx, .imm 31#32, ())) fun bi =>
  .let_ (Op.mk (.lshr i32) (.var w, .var bi.fst, ())) fun sr =>
  .let_ (Op.mk (.and i32) (.var sr.fst, .imm 1#32, ())) fun bt =>
  .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var bt.fst, .imm 0#32, ())) fun nz => k nz.fst
private def eTern (b : Bool) (t f : Arg Val i32) (k : BitVec 32 → E64) : E64 :=
  .group (sig := [[i32]]) (fun _ => Blocks.cons (fun p => k p.fst) Blocks.nil) fun J =>
    .jnz (.var b) (.jump J.fst (t, ())) (.jump J.fst (f, ()))

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem ev_ld_hdr {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → E64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) : wp Γ Q X (eLdHdr hp off k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)
private theorem ev_st_hdr {hp : BitVec 64} {h h' : FullHdr} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : E64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (eStHdr hp off v k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'
private theorem ev_ld_ar32 {R : Mem 64 → Prop} {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 32)} {k : BitVec 32 → E64} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (eLd32 base idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide)
      (show base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) by
        rw [ev_zext_mul4]) hlt hm hk
private theorem ev_ld_val8 {R : Mem 64 → Prop} {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 8)} {k : BitVec 8 → E64} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i8) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (eLdVal8 base idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide)
      (show base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) by
        rw [ev_zext_i8]) hlt hm hk
private theorem ev_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : E64}
    (h1 : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (h2 : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (eJnzCmp .ult a b e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => h1 (of_decide_eq_true ht)) (fun hf => h2 (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ev_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : E64}
    (h1 : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (h2 : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (eJnzCmp .ugt a b e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => h1 (of_decide_eq_true ht)) (fun hf => h2 (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ev_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : E64}
    (h1 : a.val = b.val → wp Γ Q X e₁ m) (h2 : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (eJnzCmp .eq a b e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun ht => h1 (beq_iff_eq.mp ht))
    (fun hf => h2 (fun he => by rw [he, beq_self_eq_true] at hf; exact Bool.noConfusion hf))
private theorem ev_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : E64}
    (h1 : a.val ≠ b.val → wp Γ Q X e₁ m) (h2 : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (eJnzCmp .ne a b e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => h1 (bne_iff_ne.mp ht)) (fun hf => h2 (bne_eq_false_iff_eq.mp hf))
private theorem ev_jnz_i8_slt0 {v : BitVec 8} {e₁ e₂ : E64}
    (h1 : (v.signExtend 32).slt 0#32 = true → wp Γ Q X e₁ m)
    (h2 : (v.signExtend 32).slt 0#32 = false → wp Γ Q X e₂ m) :
    wp Γ Q X (eJnzI8Cmp0 .slt v e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_slt rfl rfl <| head_wp_jnz rfl h1 h2
private theorem ev_jnz_i8_eq0 {v : BitVec 8} {e₁ e₂ : E64}
    (h1 : v.signExtend 32 = 0#32 → wp Γ Q X e₁ m)
    (h2 : v.signExtend 32 ≠ 0#32 → wp Γ Q X e₂ m) : wp Γ Q X (eJnzI8Cmp0 .eq v e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => h1 (beq_iff_eq.mp ht)) (fun hf => h2 (fun he => by
      change (v.signExtend 32 == 0#32) = false at hf
      rw [he, beq_self_eq_true] at hf; exact Bool.noConfusion hf))
private theorem ev_mask_bit {R : Mem 64 → Prop} {scr : BitVec 64} {xs : List (BitVec 32)}
    {mask idx : BitVec 32} {k : Bool → E64}
    (hlt : (mask + (idx >>> (5 : Nat))).toNat < xs.length)
    (hm : (array (t := i32) scr xs ⋆ R) m) (hk : ∀ b : Bool, wp Γ Q X (k b) m) :
    wp Γ Q X (eMaskBit scr mask idx k) m :=
  head_wp_lshr_imm (c := 5) rfl (by decide) <| head_wp_add rfl rfl <|
    ev_ld_ar32 hlt hm <| head_wp_and rfl rfl <| head_wp_lshr rfl rfl <|
      head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl (hk _)
private theorem ev_st_res_inc_ret {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp rs1 : BitVec 64} {h0 hP : FullHdr} {vs0 vsP : ArrVals}
    {R : Mem 64 → Prop} (hsP : ElimVarInv F F0 F_cur hp h0 vs0 R hP vsP m)
    (hhi : (vsP.scratch_buf[bveHeapIdx hP]?.getD 0#32).toNat ≤ hP.cur_vars.toNat)
    (hu : (cnfOfClauses F_cur).Unsat) (hf0 : F0.Unsat)
    (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q) :
    wp Γ Q X (eStHdr hp 1144 (.var rs1) (eStHdr hp 1024 (.imm 1#64) (.ret (.imm 20#64, ())))) m :=
  ev_st_hdr (by decide) (FullHdr.slice_res_sz hP) (FullHdr.set_res_sz_toBytes hP rs1)
    (ev_sep_lr4.mpr hsP.mem) fun _ hm1 =>
  ev_st_hdr (by decide) (FullHdr.slice_inconsistent _) (FullHdr.set_inconsistent_toBytes _ 1#64)
    hm1 fun _ hm2 =>
  head_wp_ret rfl (by
    have hsU := ev_set_res_sz_inc hF hsP hu hm2
    exact hQ 20#64 _ _ _ hsU.frame hsU.bounds hsU.lens hsU.wit hsU.lm hsU.tmk hsU.nodup
      (fun _ => hhi) hsU.refs_mono (Or.inr (Or.inr rfl)) (fun _ => hf0) hsU.gu23 hsU.mem)
private theorem ev_st_res_oom_ret {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp rs1 : BitVec 64} {h0 hP : FullHdr} {vs0 vsP : ArrVals}
    {R : Mem 64 → Prop} (hsP : ElimVarInv F F0 F_cur hp h0 vs0 R hP vsP m)
    (hhi : (vsP.scratch_buf[bveHeapIdx hP]?.getD 0#32).toNat ≤ hP.cur_vars.toNat)
    (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q) :
    wp Γ Q X (eStHdr hp 1144 (.var rs1) (eStHdr hp 760 (.imm 1#64) (.ret (.imm 2#64, ())))) m :=
  ev_st_hdr (by decide) (FullHdr.slice_res_sz hP) (FullHdr.set_res_sz_toBytes hP rs1)
    (ev_sep_lr4.mpr hsP.mem) fun _ hm1 =>
  ev_st_hdr (by decide) (FullHdr.slice_oom _) (FullHdr.set_oom_toBytes _ 1#64)
    hm1 fun _ hm2 =>
  head_wp_ret rfl (by
    have hsO := ev_set_res_sz_oom hF hsP hm2
    exact hQ 2#64 _ _ _ hsO.frame hsO.bounds hsO.lens hsO.wit hsO.lm hsO.tmk hsO.nodup
      (fun _ => hhi) hsO.refs_mono (Or.inr (Or.inl rfl)) (fun h => by cases h) hsO.gu23 hsO.mem)
end HeadKit

/-! ## 3. Compact Sub-Block AST Builders (`private noncomputable def`) -/

private noncomputable def evUnitExpr (hp vals cv2 rs1 : BitVec 64) (ul : BitVec 32)
    (J466 : Cont []) : E64 :=
  eZext ul fun z => eJnzCmp .ult (.var z) (.var cv2)
    (eLdVal8 vals ul fun uv => eJnzI8Cmp0 .slt uv
       (eStHdr hp 1144 (.var rs1) (eStHdr hp 1024 (.imm 1#64) (.ret (.imm 20#64, ()))))
       (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump J466 ()) Blocks.nil) fun Js =>
        eJnzI8Cmp0 .eq uv
          (.call (as := [i64, i32, i32, i32]) (bs := []) "kissat_assign_at_level"
            (.var hp, .var ul, .imm 0xFFFFFFFF#32, .imm 0#32, ()) fun _ => .jump Js.fst ())
          (.jump Js.fst ())))
    (.jump J466 ())

private noncomputable def evCopyExpr (scr tmp rlen p_sz : BitVec 64) (sz32 : BitVec 32)
    (fitO c0sat : Bool) (rpI weI rc1 cls1 : BitVec 64) (j : BitVec 32)
    (J451 : Cont [i64, i64, i64, .bool, i64, .bool, i32]) : E64 :=
  .store (t := i32) (.var sz32) (.var p_sz)
    (.group (sig := [[i64, i32]]) (fun Js => Blocks.cons (fun p =>
      eZext p.snd.fst fun zk => eJnzCmp .ult (.var zk) (.var rlen)
        (eLd32 tmp p.snd.fst fun lk => eAdd64 (.var rpI) (.imm 1#64) fun r1 =>
         eZext p.snd.fst fun zk2 => eAdd64 (.var r1) (.var zk2) fun idx =>
         .let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun off =>
         eAdd64 (.var scr) (.var off.fst) fun ptr => .store (t := i32) (.var lk) (.var ptr)
           (eAdd64 (.var p.fst) (.imm 4#64) fun we1 => eAdd32 (.var p.snd.fst) (.imm 1#32) fun k1 =>
            .jump Js.fst (.var we1, .var k1, ())))
        (eAdd64 (.var rpI) (.imm 1#64) fun r1 => eAdd64 (.var r1) (.var rlen) fun rp2 =>
         .jump J451 (.var rp2, .var rc1, .var p.fst, .var fitO, .var cls1, .var c0sat,
           .var j, ()))) Blocks.nil)
    fun Js => .jump Js.fst (.var weI, .imm 0#32, ()))

private noncomputable def evPairExpr (hp scap scr vals tmp cv2 lim_cls : BitVec 64)
    (a_lit c0 c1 : BitVec 32) (fitO c0sat : Bool) (rpI rcI weI rsI clsI : BitVec 64)
    (j : BitVec 32) (J430 : Cont [i64, i64, i64, .bool, i64, i64, .bool, i32])
    (J432 : Cont [i64, i64, i64, i64, i64, i32])
    (J447 : Cont [i64, i64, i64, .bool, i64, i64, .bool, i32]) : E64 :=
  eAdd64 (.var rsI) (.imm 1#64) fun rs1 =>
  .call (as := [i64, i32, i32, i32]) (bs := [i32]) "kissat_generate_resolvent_pair_lit"
    (.var hp, .var a_lit, .var c0, .var c1, ()) fun gr =>
  .group (sig := [[i64, i64, i64, .bool, i64, .bool, i32]]) (fun _ => Blocks.cons (fun p =>
    .jump J447 (.var p.fst, .var p.snd.fst, .var p.snd.snd.fst, .var p.snd.snd.snd.fst,
      .var rs1, .var p.snd.snd.snd.snd.fst, .var p.snd.snd.snd.snd.snd.fst,
      .var p.snd.snd.snd.snd.snd.snd.fst, ())) Blocks.nil) fun J451 =>
  eJnzCmp .ne (.var gr.fst) (.imm 0#32)
    (eAdd64 (.var clsI) (.imm 1#64) fun cls1 => eJnzCmp .ugt (.var cls1) (.var lim_cls)
       (.jump J430 (.var rpI, .var rcI, .var weI, .imm false, .var rs1, .var cls1,
         .var c0sat, .var j, ()))
       (eLdHdr hp 192 fun rlen => eJnzCmp .eq (.var rlen) (.imm 0#64)
          (eStHdr hp 1144 (.var rs1) (eStHdr hp 1024 (.imm 1#64) (.ret (.imm 20#64, ()))))
          (eJnzCmp .eq (.var rlen) (.imm 1#64)
            (.let_ (Op.mk (.sext 32 64) (.imm 0#32, ())) fun z0 =>
             .let_ (Op.mk (.mul i64) (.var z0.fst, .imm 4#64, ())) fun o0 =>
             eAdd64 (.var tmp) (.var o0.fst) fun p0 => .load i32 (.var p0) fun ul =>
             .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
               eJnzCmp .eq (.var gr.fst) (.imm 2#32)
                 (.jump J430 (.var rpI, .var rcI, .var weI, .var fitO, .var rs1,
                   .var cls1, .imm true, .var j, ()))
                 (eAdd32 (.var j) (.imm 1#32) fun j1 =>
                  .jump J432 (.var rpI, .var rcI, .var weI, .var rs1, .var cls1, .var j1, ())))
               Blocks.nil) fun J466 => evUnitExpr hp vals cv2 rs1 ul J466.fst)
            (eAdd64 (.var rcI) (.imm 1#64) fun rc1 => eJnzCmp .ugt (.var rlen) (.imm 100#64)
               (.jump J430 (.var rpI, .var rc1, .var weI, .imm false, .var rs1, .var cls1,
                 .var c0sat, .var j, ()))
               (eAdd64 (.var rpI) (.imm 1#64) fun r1 => eAdd64 (.var r1) (.var rlen) fun r2 =>
                eJnzCmp .ugt (.var r2) (.var scap)
                  (eStHdr hp 1144 (.var rs1) (eStHdr hp 760 (.imm 1#64) (.ret (.imm 2#64, ()))))
                  (.let_ (Op.mk (.mul i64) (.var rpI, .imm 4#64, ())) fun off =>
                   eAdd64 (.var scr) (.var off.fst) fun p_sz =>
                   .let_ (Op.mk (.trunc 64 32) (.var rlen, ())) fun sz32 =>
                   evCopyExpr scr tmp rlen p_sz sz32.fst fitO c0sat rpI weI rc1 cls1
                     j J451.fst))))))
    (.jump J451.fst (.var rpI, .var rcI, .var weI, .var fitO, .var clsI, .var c0sat, .var j, ()))

private noncomputable def evInnerExpr (hp scap scr vals tmp ar cv2 lim_cls : BitVec 64)
    (a_lit b_off b_n b_mask gr c0 : BitVec 32) (gf fitO c0sat : Bool)
    (rpO rcO weO rsO clsO : BitVec 64) (J420 : Cont [i64, i64, i64, .bool, i64, i64]) : E64 :=
  .group (sig := [[i64, i64, i64, .bool, i64, i64, .bool, i32]]) (fun _ => Blocks.cons (fun p =>
    .jump J420 (.var p.fst, .var p.snd.fst, .var p.snd.snd.fst, .var p.snd.snd.snd.fst,
      .var p.snd.snd.snd.snd.fst, .var p.snd.snd.snd.snd.snd.fst, ())) Blocks.nil) fun J430 =>
  .group (sig := [[i64, i64, i64, i64, i64, i32]]) (fun J432 => Blocks.cons (fun p =>
    let jExit : E64 := .jump J430.fst (.var p.fst, .var p.snd.fst, .var p.snd.snd.fst, .var fitO,
      .var p.snd.snd.snd.fst, .var p.snd.snd.snd.snd.fst, .var c0sat,
      .var p.snd.snd.snd.snd.snd.fst, ())
    eJnzCmp .ult (.var p.snd.snd.snd.snd.snd.fst) (.var b_n)
      (.jnz (.var fitO)
        (.jnz (.var c0sat) jExit
          (.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun p_u =>
            .group (sig := [[i64, i64, i64, .bool, i64, i64, .bool, i32]]) (fun _ =>
              Blocks.cons (fun q =>
                eAdd32 (.var q.snd.snd.snd.snd.snd.snd.snd.fst) (.imm 1#32) fun j1 =>
                .jump J432.fst (.var q.fst, .var q.snd.fst, .var q.snd.snd.fst,
                  .var q.snd.snd.snd.snd.fst, .var q.snd.snd.snd.snd.snd.fst, .var j1, ()))
              Blocks.nil) fun J437 =>
            .jnz (.var p_u.fst)
              (eAdd32 (.var b_off) (.var p.snd.snd.snd.snd.snd.fst) fun bi =>
               eLd32 scr bi fun c1 =>
               .group (sig := [[.bool]]) (fun _ => Blocks.cons (fun p_s =>
                 .group (sig := [[i64, i64, i64, .bool, i64, i64, .bool, i32]]) (fun _ =>
                   Blocks.cons (fun q =>
                     .jump J437.fst (.var q.fst, .var q.snd.fst, .var q.snd.snd.fst,
                       .var q.snd.snd.snd.fst, .var q.snd.snd.snd.snd.fst,
                       .var q.snd.snd.snd.snd.snd.fst, .var q.snd.snd.snd.snd.snd.snd.fst,
                       .var q.snd.snd.snd.snd.snd.snd.snd.fst, ())) Blocks.nil) fun J447 =>
                 .jnz (.var p_s.fst)
                   (.jump J447.fst (.var p.fst, .var p.snd.fst, .var p.snd.snd.fst, .var fitO,
                     .var p.snd.snd.snd.fst, .var p.snd.snd.snd.snd.fst, .var c0sat,
                     .var p.snd.snd.snd.snd.snd.fst, ()))
                   (evPairExpr hp scap scr vals tmp cv2 lim_cls a_lit c0 c1 fitO c0sat p.fst
                     p.snd.fst p.snd.snd.fst p.snd.snd.snd.fst p.snd.snd.snd.snd.fst
                     p.snd.snd.snd.snd.snd.fst J430.fst J432.fst J447.fst)) Blocks.nil) fun J445 =>
               .let_ (Op.mk (.and i32) (.var c1, .imm 0x80000000#32, ())) fun mb =>
               eJnzCmp .eq (.var mb.fst) (.imm 0#32)
                 (eLd32 ar c1 fun hdr =>
                  .let_ (Op.mk (.and i32) (.var hdr, .imm 0x00080000#32, ())) fun mg =>
                  eJnzCmp .ne (.var mg.fst) (.imm 0#32)
                    (.jump J445.fst (.imm true, ())) (.jump J445.fst (.imm false, ())))
                 (.jump J445.fst (.imm false, ())))
              (.jump J437.fst (.var p.fst, .var p.snd.fst, .var p.snd.snd.fst, .var fitO,
                .var p.snd.snd.snd.fst, .var p.snd.snd.snd.snd.fst, .var c0sat,
                .var p.snd.snd.snd.snd.snd.fst, ()))) Blocks.nil) fun J435 =>
           .jnz (.var gf)
             (eMaskBit scr b_mask p.snd.snd.snd.snd.snd.fst fun mg =>
              .group (sig := [[i32]]) (fun _ => Blocks.cons (fun x =>
                .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var x.fst, .imm 0#32, ())) fun b =>
                .jump J435.fst (.var b.fst, ())) Blocks.nil) fun J547 =>
              eJnzCmp .eq (.var gr) (.imm 2#32)
                (.let_ (Op.mk (.ofBool 32) (.var mg, ())) fun v => .jump J547.fst (.var v.fst, ()))
                (.let_ (Op.mk (.not .bool) (.var mg, ())) fun nm =>
                 .let_ (Op.mk (.ofBool 32) (.var nm.fst, ())) fun v =>
                 .jump J547.fst (.var v.fst, ())))
             (.jump J435.fst (.imm true, ())))) jExit) jExit) Blocks.nil)
  fun J432 => .jump J432.fst (.var rpO, .var rcO, .var weO, .var rsO, .var clsO, .imm 0#32, ())

private noncomputable def evMidExpr (hp scap scr vals tmp ar cv2 lim_cls : BitVec 64)
    (a_off a_n a_mask a_lit b_off b_n b_mask gr : BitVec 32) (gf : Bool)
    (rp0 rc0 we0 : BitVec 64) (fit0 : Bool) (rs0 cls0 : BitVec 64)
    (J390 : Cont [i64, i64, i64, .bool, i64, i64, i32]) : E64 :=
  .group (sig := [[i64, i64, i64, .bool, i64, i64, i32]]) (fun J391 => Blocks.cons (fun p =>
    .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      eAdd32 (.var gr) (.imm 1#32) fun g1 =>
      .jump J390 (.var p.fst, .var p.snd.fst, .var p.snd.snd.fst, .var p.snd.snd.snd.fst,
        .var p.snd.snd.snd.snd.fst, .var p.snd.snd.snd.snd.snd.fst, .var g1, ())) Blocks.nil)
    fun J414 =>
    eJnzCmp .ult (.var p.snd.snd.snd.snd.snd.snd.fst) (.var a_n)
      (.jnz (.var p.snd.snd.snd.fst)
        (.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun p_u =>
          .group (sig := [[i64, i64, i64, .bool, i64, i64]]) (fun _ => Blocks.cons (fun q =>
            eAdd32 (.var p.snd.snd.snd.snd.snd.snd.fst) (.imm 1#32) fun i1 =>
            .jump J391.fst (.var q.fst, .var q.snd.fst, .var q.snd.snd.fst, .var q.snd.snd.snd.fst,
              .var q.snd.snd.snd.snd.fst, .var q.snd.snd.snd.snd.snd.fst, .var i1, ()))
            Blocks.nil) fun J420 =>
          .jnz (.var p_u.fst)
            (eAdd32 (.var a_off) (.var p.snd.snd.snd.snd.snd.snd.fst) fun ai =>
             eLd32 scr ai fun c0 =>
             .group (sig := [[.bool]]) (fun _ => Blocks.cons (fun p_sat =>
               evInnerExpr hp scap scr vals tmp ar cv2 lim_cls a_lit b_off b_n b_mask gr c0 gf
                 p.snd.snd.snd.fst p_sat.fst p.fst p.snd.fst p.snd.snd.fst p.snd.snd.snd.snd.fst
                 p.snd.snd.snd.snd.snd.fst J420.fst) Blocks.nil) fun J428 =>
             evResC0SatExpr hp ar vals scr a_lit c0 J428.fst)
            (.jump J420.fst (.var p.fst, .var p.snd.fst, .var p.snd.snd.fst,
              .var p.snd.snd.snd.fst, .var p.snd.snd.snd.snd.fst,
              .var p.snd.snd.snd.snd.snd.fst, ()))) Blocks.nil) fun J418 =>
         .jnz (.var gf)
           (eMaskBit scr a_mask p.snd.snd.snd.snd.snd.snd.fst fun nz =>
            .jnz (.var nz) (.jump J418.fst (.imm true, ())) (.jump J418.fst (.imm false, ())))
           (.jump J418.fst (.imm true, ())))
        (.jump J414.fst ()))
      (.jump J414.fst ())) Blocks.nil)
  fun J391 => .jump J391.fst (.var rp0, .var rc0, .var we0, .var fit0, .var rs0, .var cls0,
    .imm 0#32, ())

private noncomputable def evGroupsExpr (hp scap scr vals tmp ar res_sz0 r_off cv2
    lim_cls : BitVec 64)
    (a0_off a0_n a0_mask a0_lit b0_off b0_n b0_mask b0_lit ngroups : BitVec 32)
    (gf : Bool) (Jtail : Cont [i64, i64, i64, .bool]) : E64 :=
  .group (sig := [[i64, i64, i64, .bool, i64, i64, i32]]) (fun J390 => Blocks.cons (fun p =>
    .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      eStHdr hp 1144 (.var p.snd.snd.snd.snd.fst)
        (.jump Jtail (.var p.fst, .var p.snd.fst, .var p.snd.snd.fst,
          .var p.snd.snd.snd.fst, ()))) Blocks.nil) fun J392 =>
    eJnzCmp .ult (.var p.snd.snd.snd.snd.snd.snd.fst) (.var ngroups)
      (.jnz (.var p.snd.snd.snd.fst)
        (.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun p_sw =>
          eTern p_sw.fst (.var b0_off) (.var a0_off) fun a_off =>
          eTern p_sw.fst (.var b0_n) (.var a0_n) fun a_n =>
          eTern p_sw.fst (.var b0_mask) (.var a0_mask) fun a_mask =>
          eTern p_sw.fst (.var b0_lit) (.var a0_lit) fun a_lit =>
          eTern p_sw.fst (.var a0_off) (.var b0_off) fun b_off =>
          eTern p_sw.fst (.var a0_n) (.var b0_n) fun b_n =>
          eTern p_sw.fst (.var a0_mask) (.var b0_mask) fun b_mask =>
          evMidExpr hp scap scr vals tmp ar cv2 lim_cls a_off a_n a_mask a_lit b_off b_n b_mask
            p.snd.snd.snd.snd.snd.snd.fst gf p.fst p.snd.fst p.snd.snd.fst p.snd.snd.snd.fst
            p.snd.snd.snd.snd.fst p.snd.snd.snd.snd.snd.fst J390.fst) Blocks.nil) fun J396 =>
         .jnz (.var gf)
           (eJnzCmp .eq (.var p.snd.snd.snd.snd.snd.snd.fst) (.imm 1#32)
             (.jump J396.fst (.imm true, ())) (.jump J396.fst (.imm false, ())))
           (.jump J396.fst (.imm false, ())))
        (.jump J392.fst ()))
      (.jump J392.fst ())) Blocks.nil)
  fun J390 => .jump J390.fst (.var r_off, .imm 0#64, .imm 0#64, .imm true, .var res_sz0,
    .imm 0#64, .imm 0#32, ())

/-! ## 4. Unit-Resolvent, Copy, Pair, Inner, Mid, & Group-Loop WP Proofs -/

section ResLoops
variable {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
  {hp r_off : BitVec 64} {h0 : FullHdr} {vs0 vs2 vsG : ArrVals}
  {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}

private theorem ev_res_unit_wp (hF : ElimFrameOk F) {rpI rs1 : BitVec 64} {hP : FullHdr}
    {vsP : ArrVals} {mP : Mem 64} {J466 : Cont []}
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hstP : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hP vsP mP)
    (hcv_pos : 0 < h0.cur_vars.toNat)
    (htmp_lt : ∀ k < (1#64 : BitVec 64).toNat,
      (vsP.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vsP.tmp_lits.take (1#64 : BitVec 64).toNat).map BitVec.toNat)))
    (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q)
    (hJ466 : ∀ hU vsU mU, EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hU vsU mU →
      vsU.arena = vsP.arena →
      (vsU.values = vsP.values ∨
        vsU.values = (vsP.values.set (vsP.tmp_lits[0]?.getD 0#32).toNat 1#8).set
          ((vsP.tmp_lits[0]?.getD 0#32).toNat ^^^ 1) 0xFF#8) → J466 () mU) :
    wp Γ Q X (evUnitExpr hp h0.values (h0.cur_vars <<< (1 : Nat)) rs1
      (vsP.tmp_lits[0]?.getD 0#32) J466) mP := by
  have hsP := hstP.inv
  have htmplP : vsP.tmp_lits.length = hP.max_vars.toNat := hsP.lens .tmp_lits (by decide)
  have hvallP : vsP.values.length = 2 * hP.max_vars.toNat := hsP.lens .values (by decide)
  have hcvP_le := hsP.bounds.cur_vars_le; have hcvP_eq := hstP.cv
  have hval_pP : hP.values = h0.values := congrArg FullHdrCfg.values hsP.frame.cfg
  have hcv2_eq : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
    hcvP_eq ▸ ev_shl1_64 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcvP_le)
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hsP.bounds.max_vars_lt (by decide : 0 < 2))
        (by decide)))
  have hul_lt0 : (vsP.tmp_lits[0]?.getD 0#32).toNat < 2 * hP.cur_vars.toNat :=
    hcvP_eq.symm ▸ htmp_lt 0 (by decide)
  have h0_lt_tmp : 0 < vsP.tmp_lits.length :=
    htmplP.symm ▸ Nat.lt_of_lt_of_le (hcvP_eq.symm ▸ hcv_pos) hcvP_le
  have hul_lt_v : (vsP.tmp_lits[0]?.getD 0#32).toNat < vsP.values.length :=
    hvallP.symm ▸ Nat.lt_of_lt_of_le hul_lt0 (Nat.mul_le_mul_left 2 hcvP_le)
  have hu_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vsP.tmp_lits[0]?.getD 0#32).toNat]) := by
    rw [show (1#64 : BitVec 64).toNat = 1 from rfl, ev_take1_eq h0_lt_tmp] at htmp_ent
    rw [List.getElem?_eq_getElem h0_lt_tmp, Option.getD_some]
    simpa only [List.map_cons, List.map_nil] using htmp_ent
  have hdom := (hsP.wit.toLevel0 hsP.frame.cur_level_zero).vals_domain _ hul_lt0
  rw [List.getElem?_eq_getElem hul_lt_v, Option.getD_some] at hdom
  refine head_wp_zext rfl (by decide) <| ev_jnz_ult (fun _ => ?_) (fun hge =>
    absurd (show ((vsP.tmp_lits[0]?.getD 0#32).setWidth 64).toNat <
      (h0.cur_vars <<< (1 : Nat)).toNat by rw [ev_zext64, hcv2_eq, ← hcvP_eq]; exact hul_lt0)
      (Nat.not_lt.mpr hge))
  refine ev_ld_val8 hul_lt_v (ev_focus1 .values (by decide) hval_pP hsP) <| ev_jnz_i8_slt0
    (fun hslt => ?_) (fun _ => ?_)
  · have hneg_u : vsP.values[(vsP.tmp_lits[0]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 := by
      rw [List.getElem?_eq_getElem hul_lt_v, Option.getD_some]
      exact (bv8_sext32_slt0_iff hdom).mp hslt
    obtain ⟨hu, hf0⟩ :=
      elimVar_unsat_of_false_unit hsP.wit hsP.frame.cur_level_zero hul_lt0 hneg_u hu_ent
    exact ev_st_res_inc_ret hF hsP hstP.hhi hu hf0 hQ
  · refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
      (fun (hU, vsU) mU => EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hU vsU mU ∧
        vsU.arena = vsP.arena ∧ (vsU.values = vsP.values ∨
          vsU.values = (vsP.values.set (vsP.tmp_lits[0]?.getD 0#32).toNat 1#8).set
            ((vsP.tmp_lits[0]?.getD 0#32).toNat ^^^ 1) 0xFF#8))
      (fun _ ⟨hU, vsU⟩ mU ⟨hstU, harU, hvalU⟩ =>
        head_wp_jump rfl rfl (hJ466 hU vsU mU hstU harU hvalU))
      fun _ hJa => ev_jnz_i8_eq0 (fun heq => ?_) (fun _ =>
        head_wp_jump rfl rfl (hJa (hP, vsP) mP ⟨hstP, rfl, Or.inl rfl⟩))
    have hun : vsP.values[(vsP.tmp_lits[0]?.getD 0#32).toNat]?.getD 0#8 = 0#8 := by
      rw [List.getElem?_eq_getElem hul_lt_v, Option.getD_some]
      exact (bv8_sext32_eq0_iff hdom).mp heq
    refine elimVar_call_assign_l0 hAsn hsP hul_lt0 hun hu_ent ?_
    intro hA vsA mA hsA harA hscrA hvalA halA hcvA hscA
    have hbhiA := ev_bveHeapIdx_eq hscA
    exact head_wp_jump rfl rfl <| hJa (hA, vsA) mA
      ⟨⟨hsA, by rw [harA, halA]; exact hstP.refs, halA.trans hstP.alen, hcvA.trans hstP.cv,
        hscA.trans hstP.scap, fun idx hi => (congrArg (·[idx]?) hscrA).trans (hstP.pre idx hi),
        by rw [hbhiA, hcvA, hscrA]; exact hstP.hhi, hstP.r_lo, hstP.r_hi, hscrA ▸ hstP.res⟩,
        harA, Or.inr hvalA⟩

private theorem ev_res_copy_wp {rlen rpI weI rc1 cls1 : BitVec 64} {fitO c0sat : Bool}
    {j : BitVec 32} {hP : FullHdr} {vsP : ArrVals} {mP : Mem 64}
    {J451 : Cont [i64, i64, i64, .bool, i64, .bool, i32]}
    (hstP : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hP vsP mP)
    (hrl_le : rlen.toNat ≤ h0.cur_vars.toNat) (hrl_le100 : rlen.toNat ≤ 100)
    (hrp_fit : rpI.toNat + 1 + rlen.toNat ≤ h0.scratch_cap.toNat)
    (hbhi_lt_r : bveHeapIdx h0 < r_off.toNat)
    (htmp_lt : ∀ k < rlen.toNat, (vsP.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (htmp_nd : ((vsP.tmp_lits.take rlen.toNat).map fun x => x.toNat / 2).Nodup)
    (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vsP.tmp_lits.take rlen.toNat).map BitVec.toNat)))
    (hJ451 : ∀ rp' we' vs' m', EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' hP vs' m' →
      vs'.arena = vsP.arena → vs'.values = vsP.values →
      J451 (rp', rc1, we', fitO, cls1, c0sat, j, ()) m') :
    wp Γ Q X (evCopyExpr h0.scratch_buf h0.tmp_lits rlen (h0.scratch_buf + rpI * 4#64)
      (rlen.setWidth 32) fitO c0sat rpI weI rc1 cls1 j J451) mP := by
  have hsP := hstP.inv
  have hsc0_lt : h0.scratch_cap.toNat < dimacsBound := hstP.scap ▸ hsP.cap.scratch_cap_lt
  have hscrlP : vsP.scratch_buf.length = h0.scratch_cap.toNat :=
    hstP.scap ▸ hsP.lens .scratch_buf (by decide)
  have htmplP : vsP.tmp_lits.length = hP.max_vars.toNat := hsP.lens .tmp_lits (by decide)
  have hcvP_le := hsP.bounds.cur_vars_le
  have hscr_pP : hP.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hsP.frame.cfg
  have htmp_pP : hP.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hsP.frame.cfg
  have hwv_pP : hP.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hsP.frame.cfg
  have hmP_res := elimVar_carve_res_wr hsP; rw [hscr_pP, htmp_pP, hwv_pP] at hmP_res
  have hrp_lt_sc : rpI.toNat < vsP.scratch_buf.length :=
    hscrlP.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_add_right _ _)) hrp_fit
  refine wp_store_array (t := i32) (by decide)
    (show h0.scratch_buf + rpI * 4#64 = h0.scratch_buf + BitVec.ofNat 64 (i32.bytes * rpI.toNat) by
      rw [ev_mul4_eq]) hrp_lt_sc (ev_rot2 hmP_res) fun mS0 hmS0' => ?_
  have hmS0 := ev_rot2 hmS0'
  refine wp_while_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × List (BitVec 32))
    (fun s => (s.1, s.2.1, ())) (fun s => rlen.toNat - s.2.1.toNat)
    (fun (_, k, scrK) mK =>
      k.toNat ≤ rlen.toNat ∧ scrK.length = h0.scratch_cap.toNat ∧
      (∀ idx < rpI.toNat, scrK[idx]? = vsP.scratch_buf[idx]?) ∧
      (scrK[rpI.toNat]?.getD 0#32).toNat = rlen.toNat ∧
      (∀ t < k.toNat, scrK[rpI.toNat + 1 + t]? = vsP.tmp_lits[t]?) ∧
      (Eq (hP.At hp) ⋆ (array (t := i32) h0.scratch_buf scrK ⋆
        (array (t := i32) h0.tmp_lits vsP.tmp_lits ⋆ (array (t := i32) h0.watch_vec vsP.watch_vec ⋆
          (ArrSet hP (elimVarArrs.filter (· ∉ evResWrArrs)) vsP ⋆ (F hp hP ⋆ R)))))) mK) ?_ ?_
  · intro _ hInit
    refine head_wp_jump rfl rfl <|
      hInit (weI, 0#32, vsP.scratch_buf.set rpI.toNat (rlen.setWidth 32)) mS0
        ⟨Nat.zero_le _, List.length_set.trans hscrlP,
        fun idx hi => List.getElem?_set_ne (Nat.ne_of_gt hi), ?_,
        fun _ ht => absurd ht (Nat.not_lt_zero _), hmS0⟩
    rw [List.getElem?_set_self hrp_lt_sc, Option.getD_some,
      ev_trunc32 (Nat.lt_of_le_of_lt hrl_le100 (by decide))]
  · rintro _ ⟨weK, k, scrK⟩ mK ⟨hk_le, hsk_len, hsk_pre, hsk_sz, hsk_cp, hmK⟩ hCopy
    refine head_wp_zext rfl (by decide) <| ev_jnz_ult (fun hk_lt0 => ?_) (fun hk_ge0 => ?_)
    · have hk_lt : k.toNat < rlen.toNat := ev_zext64 k ▸ hk_lt0
      have hk_tmp : k.toNat < vsP.tmp_lits.length :=
        htmplP.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk_lt (hstP.cv ▸ hrl_le)) hcvP_le
      have hk_scr : rpI.toNat + 1 + k.toNat < scrK.length :=
        hsk_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hrp_fit
      have hk1_nat : (k + 1#32).toNat = k.toNat + 1 :=
        ev_add1_32 hk_lt (Nat.lt_of_le_of_lt hrl_le100 (by decide))
      refine ev_ld_ar32 hk_tmp (ev_rot3 hmK) <| head_wp_add rfl rfl <|
        head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
        head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide)
          (show h0.scratch_buf + (rpI + 1#64 + k.setWidth 64) * 4#64 =
              h0.scratch_buf + BitVec.ofNat 64 (i32.bytes * (rpI.toNat + 1 + k.toNat)) by
            rw [ev_rp1k_mul4]) hk_scr (ev_rot2 hmK) fun mK1 hmK1' =>
        head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hCopy (weK + 4#64, k + 1#32, scrK.set (rpI.toNat + 1 + k.toNat)
            (vsP.tmp_lits[k.toNat]'hk_tmp)) mK1 (hk1_nat.symm ▸ ev_sub_succ hk_lt)
            ⟨hk1_nat.symm ▸ Nat.succ_le_of_lt hk_lt, List.length_set.trans hsk_len,
             fun idx hi => (List.getElem?_set_ne (Nat.ne_of_gt
               (Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))))).trans
               (hsk_pre idx hi),
             by rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
               (Nat.le_add_right _ _)))]; exact hsk_sz,
             fun t ht => ?_, ev_rot2 hmK1'⟩
      have ht' : t < k.toNat + 1 := hk1_nat ▸ ht
      by_cases htk : t = k.toNat
      · subst htk; rw [List.getElem?_set_self hk_scr, List.getElem?_eq_getElem hk_tmp]
      · rw [List.getElem?_set_ne (fun he => htk (Nat.add_left_cancel he).symm)]
        exact hsk_cp t (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ht') htk)
    · have hk_eq : k.toNat = rlen.toNat := Nat.le_antisymm hk_le (ev_zext64 k ▸ hk_ge0)
      rw [← hscr_pP, ← htmp_pP, ← hwv_pP] at hmK
      have hsS := elimVar_update_scr_res hsP (hstP.scap.symm ▸ hsk_len) hmK
      have hcp_all : ∀ t < rlen.toNat, scrK[rpI.toNat + 1 + t]? = vsP.tmp_lits[t]? :=
        fun t ht => hsk_cp t (hk_eq.symm ▸ ht)
      have hrl_tmp : rlen.toNat ≤ vsP.tmp_lits.length :=
        htmplP.symm ▸ Nat.le_trans (hstP.cv ▸ hrl_le) hcvP_le
      have hmap_nat : ((List.range rlen.toNat).map fun t =>
          (scrK[rpI.toNat + 1 + t]?.getD 0#32).toNat) =
          (vsP.tmp_lits.take rlen.toNat).map BitVec.toNat := by
        apply List.ext_getElem
        · rw [List.length_map, List.length_range, List.length_map, List.length_take_of_le hrl_tmp]
        · intro t ht1 _
          have ht : t < rlen.toNat := by rwa [List.length_map, List.length_range] at ht1
          simp only [List.getElem_map, List.getElem_range, List.getElem_take]
          rw [hcp_all t ht, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le ht hrl_tmp),
            Option.getD_some]
      have hmap_div : ((List.range rlen.toNat).map fun t =>
          (scrK[rpI.toNat + 1 + t]?.getD 0#32).toNat / 2) =
          (vsP.tmp_lits.take rlen.toNat).map fun x => x.toNat / 2 := by
        simpa only [List.map_map, Function.comp_def] using congrArg (List.map (· / 2)) hmap_nat
      have hres_new := resBufOk_snoc hstP.res hsk_pre hsk_sz
        (fun t ht => by rw [hcp_all t ht]; exact htmp_lt t ht)
        (hmap_div ▸ htmp_nd) (hmap_nat ▸ htmp_ent)
      have hrp_next := ev_rp1rl_toNat hrp_fit hsc0_lt
      have hhiS : (scrK[bveHeapIdx hP]?.getD 0#32).toNat ≤ hP.cur_vars.toNat := by
        rw [hsk_pre (bveHeapIdx hP)
          ((ev_bveHeapIdx_eq hstP.scap).symm ▸ Nat.lt_of_lt_of_le hbhi_lt_r hstP.r_lo)]
        exact hstP.hhi
      exact head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hJ451 (rpI + 1#64 + rlen) weK { vsP with scratch_buf := scrK } mK
          ⟨hsS, hstP.refs, hstP.alen, hstP.cv, hstP.scap,
           fun idx hi => (hsk_pre idx (Nat.lt_of_lt_of_le (Nat.lt_trans hi hbhi_lt_r)
             hstP.r_lo)).trans (hstP.pre idx hi),
           hhiS, hrp_next.symm ▸ Nat.le_trans hstP.r_lo
             (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)),
           hrp_next.symm ▸ hrp_fit, hrp_next.symm ▸ hres_new⟩ rfl rfl

private theorem ev_res_pair_wp (hF : ElimFrameOk F) {lim_cls rpI rcI weI rsI clsI : BitVec 64}
    {a_lit c0 c1 j : BitVec 32} {fitO : Bool} {hI : FullHdr} {vsI : ArrVals} {mI : Mem 64}
    {J430 : Cont [i64, i64, i64, .bool, i64, i64, .bool, i32]}
    {J432 : Cont [i64, i64, i64, i64, i64, i32]}
    {J447 : Cont [i64, i64, i64, .bool, i64, i64, .bool, i32]}
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hstI : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hI vsI mI)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat) (hbhi_lt_r : bveHeapIdx h0 < r_off.toNat)
    (hal_lt : a_lit.toNat < 2 * h0.cur_vars.toNat)
    (hc0_ok : EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vsI.arena vsI.values a_lit c0)
    (hc1_ok : BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vsI.arena
      (a_lit.toNat ^^^ 1) c1)
    (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q)
    (hJ430 : ∀ rp' rc' we' fit' rs' cls' sat' h' vs' m',
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m' →
      J430 (rp', rc', we', fit', rs', cls', sat', j, ()) m')
    (hJ432 : ∀ rs' cls' h' vs' m', EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI h' vs' m' →
      EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vs'.arena vs'.values a_lit c0 →
      J432 (rpI, rcI, weI, rs', cls', j + 1#32, ()) m')
    (hJ447 : ∀ rp' rc' we' fit' rs' cls' h' vs' m',
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m' →
      EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vs'.arena vs'.values a_lit c0 →
      J447 (rp', rc', we', fit', rs', cls', false, j, ()) m') :
    wp Γ Q X (evPairExpr hp h0.scratch_cap h0.scratch_buf h0.values h0.tmp_lits
      (h0.cur_vars <<< (1 : Nat)) lim_cls a_lit c0 c1 fitO false rpI rcI weI rsI clsI j
      J430 J432 J447) mI := by
  have hsI := hstI.inv
  have hsc0_lt : h0.scratch_cap.toNat < dimacsBound := hstI.scap ▸ hsI.cap.scratch_cap_lt
  have hpc_pre : if (c0 &&& 0x80000000#32) ≠ 0#32 then
      let ot := (c0 &&& 0x7FFFFFFF#32).toNat
      ot < 2 * hI.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [a_lit.toNat, ot])
    else
      c0.toNat ∈ arenaClauseRefs vsI.arena hI.arena_len.toNat ∧
      (∀ l ∈ arenaClauseLits vsI.arena c0.toNat, l < 2 * hI.cur_vars.toNat) ∧
      ((arenaClauseLits vsI.arena c0.toNat).map (· / 2)).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits vsI.arena c0.toNat)) := by
    unfold EvC0Ok at hc0_ok; rw [hstI.cv, hstI.alen]
    by_cases hc : (c0 &&& 0x80000000#32) ≠ 0#32
    · simp only [eq_true hc, ↓reduceIte] at hc0_ok ⊢; exact ⟨hc0_ok.1, hc0_ok.2.1⟩
    · simp only [eq_false hc, ↓reduceIte] at hc0_ok ⊢
      exact ⟨hc0_ok.1, hc0_ok.2.1, hc0_ok.2.2.1, hc0_ok.2.2.2.1⟩
  have hpc_nsat : if (c0 &&& 0x80000000#32) ≠ 0#32 then
      vsI.values[(c0 &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 ≠ 1#8
    else ∀ l ∈ arenaClauseLits vsI.arena c0.toNat, l ≠ a_lit.toNat →
      vsI.values[l]?.getD 0#8 ≠ 1#8 := by
    unfold EvC0Ok at hc0_ok
    by_cases hc : (c0 &&& 0x80000000#32) ≠ 0#32
    · simp only [eq_true hc, ↓reduceIte] at hc0_ok ⊢; exact hc0_ok.2.2
    · simp only [eq_false hc, ↓reduceIte] at hc0_ok ⊢; exact hc0_ok.2.2.2.2
  refine head_wp_add rfl rfl <| elimVar_call_gen_pair_lit hF hGP hsI
    (Nat.le_trans (by decide : 1060 ≤ 2048) (hstI.scap.symm ▸ hscap_ge)) hstI.hhi
    (hstI.cv.symm ▸ hal_lt) hpc_pre (hstI.cv.symm ▸ hstI.alen.symm ▸ hc1_ok) hpc_nsat ?_
  intro gr rlen hP vsP mP hrl_le hsP halP hcvP hscP htlP _hcfgP hvalP hrefsP hlitsP hscrfP
    hhiP hgr_rng hgr_notpc hgr_post
  have hbhiI := ev_bveHeapIdx_eq hstI.scap
  have hscrlI : vsI.scratch_buf.length = h0.scratch_cap.toNat :=
    hstI.scap ▸ hsI.lens .scratch_buf (by decide)
  have hpreP : ∀ idx < bveHeapIdx h0, vsP.scratch_buf[idx]? = vsG.scratch_buf[idx]? :=
    fun idx hi => (hscrfP.2 idx (hscrlI.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_trans hi hbhi_lt_r)
      (Nat.le_trans hstI.r_lo hstI.r_hi)) (Or.inl (hbhiI.symm ▸ hi))).trans (hstI.pre idx hi)
  have hresP : ResBufOk F_cur h0.cur_vars.toNat vsP.scratch_buf rpI.toNat r_off.toNat :=
    resBufOk_congr_range hstI.res fun idx hi1 hi2 =>
      hscrfP.2 idx (hscrlI.symm ▸ Nat.lt_of_lt_of_le hi2 hstI.r_hi)
        (Or.inr (hbhiI.symm ▸ Nat.lt_of_lt_of_le hbhi_lt_r hi1))
  have hstP : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hP vsP mP :=
    ⟨hsP, hrefsP.trans hstI.refs, halP.trans hstI.alen, hcvP.trans hstI.cv, hscP.trans hstI.scap,
     hpreP, hhiP, hstI.r_lo, hstI.r_hi, hresP⟩
  have hc0_P : EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vsP.arena vsP.values a_lit c0 := by
    unfold EvC0Ok at hc0_ok ⊢
    by_cases hbin : (c0 &&& 0x80000000#32) ≠ 0#32
    · rw [ite_eq_left (fun h => absurd h hbin)] at hc0_ok ⊢; rw [hvalP]; exact hc0_ok
    · have hnb : (c0 &&& 0x80000000#32) = 0#32 := Classical.not_not.mp hbin
      rw [ite_eq_right (fun h => h hnb)] at hc0_ok ⊢; rw [hlitsP hnb, hvalP]
      exact ⟨by rw [← hstP.alen, hrefsP, hstI.alen]; exact hc0_ok.1,
        hc0_ok.2.1, hc0_ok.2.2.1, hc0_ok.2.2.2.1, hc0_ok.2.2.2.2⟩
  refine wp_join_state (ts := [i64, i64, i64, .bool, i64, .bool, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × FullHdr × ArrVals)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, false, j, ()))
    (fun (rp', _, _, _, _, h', vs') m' =>
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m' ∧
      EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vs'.arena vs'.values a_lit c0)
    (fun _ ⟨rp', rc', we', fit', cls', h', vs'⟩ m' ⟨hst', hc0'⟩ =>
      head_wp_jump rfl rfl (hJ447 rp' rc' we' fit' (rsI + 1#64) cls' h' vs' m' hst' hc0'))
    fun _ hJ451 => ev_jnz_ne (fun hgr_ne0 => ?_) (fun _ =>
      head_wp_jump rfl rfl (hJ451 (rpI, rcI, weI, fitO, clsI, hP, vsP) mP ⟨hstP, hc0_P⟩))
  obtain ⟨htmp_lt, htmp_nd, htmp_ent⟩ := hgr_post hgr_ne0
  refine head_wp_add rfl rfl <| ev_jnz_ugt
    (fun _ => head_wp_jump rfl rfl
      (hJ430 rpI rcI weI false (rsI + 1#64) (clsI + 1#64) false hP vsP mP hstP))
    fun _ => ev_ld_hdr (by decide) (FullHdr.slice_tmp_len hP) (ev_sep_lr4.mpr hsP.mem) <|
      ev_jnz_eq (fun htl0 => ?_) fun _ => ev_jnz_eq (fun htl1 => ?_) fun _ => ?_
  · have hrl0 : rlen = 0#64 := htlP ▸ htl0
    rw [hrl0] at htmp_ent
    obtain ⟨hu, hf0⟩ := elimVar_unsat_of_empty_clause hsP.wit htmp_ent
    exact ev_st_res_inc_ret hF hsP hstP.hhi hu hf0 hQ
  · have hrl1 : rlen = 1#64 := htlP ▸ htl1
    have htmplP : vsP.tmp_lits.length = hP.max_vars.toNat := hsP.lens .tmp_lits (by decide)
    have hcv_pos : 0 < h0.cur_vars.toNat := ev_cv_pos_of_lt hal_lt
    have h0_lt_tmp : 0 < vsP.tmp_lits.length :=
      htmplP.symm ▸ Nat.lt_of_lt_of_le (hstP.cv.symm ▸ hcv_pos) hsP.bounds.cur_vars_le
    have htmp_pP : hP.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hsP.frame.cfg
    refine head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wp_load_array (t := i32) (by decide) rfl h0_lt_tmp
        (ev_focus1 .tmp_lits (by decide) htmp_pP hsP) ?_
    refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
      (fun (hU, vsU) mU => EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hU vsU mU ∧
        vsU.arena = vsP.arena ∧ (vsU.values = vsP.values ∨
          vsU.values = (vsP.values.set (vsP.tmp_lits[0]?.getD 0#32).toNat 1#8).set
            ((vsP.tmp_lits[0]?.getD 0#32).toNat ^^^ 1) 0xFF#8)) ?_ ?_
    · rintro _ ⟨hU, vsU⟩ mU ⟨hstU, harU, hvalU⟩
      refine ev_jnz_eq (fun _ => head_wp_jump rfl rfl
        (hJ430 rpI rcI weI fitO (rsI + 1#64) (clsI + 1#64) true hU vsU mU hstU)) fun hgr_ne2 => ?_
      have hgr1 : gr = 1#32 := by
        rcases hgr_rng with rfl | rfl | rfl
        · exact absurd rfl hgr_ne0
        · rfl
        · exact absurd rfl hgr_ne2
      have hnotpc := hgr_notpc hgr1 hrl1
      refine head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hJ432 (rsI + 1#64) (clsI + 1#64) hU vsU mU hstU ?_
      rcases hvalU with hveq | hvset
      · unfold EvC0Ok at hc0_P ⊢; rw [harU, hveq]; exact hc0_P
      · unfold EvC0Ok at hc0_P ⊢
        by_cases hbin : (c0 &&& 0x80000000#32) ≠ 0#32
        · rw [ite_eq_left (fun h => absurd h hbin)] at hc0_P hnotpc ⊢; rw [hvset]
          exact ⟨hc0_P.1, hc0_P.2.1, vals_set_pair_ne_one (Ne.symm hnotpc) hc0_P.2.2⟩
        · have hnb : (c0 &&& 0x80000000#32) = 0#32 := Classical.not_not.mp hbin
          rw [ite_eq_right (fun h => h hnb)] at hc0_P hnotpc ⊢; rw [harU, hvset]
          exact ⟨hc0_P.1, hc0_P.2.1, hc0_P.2.2.1, hc0_P.2.2.2.1, fun l hl hne =>
            vals_set_pair_ne_one (hnotpc l (hlitsP hnb ▸ hl) hne) (hc0_P.2.2.2.2 l hl hne)⟩
    · intro _ hJ466
      rw [show vsP.tmp_lits[0]'h0_lt_tmp = vsP.tmp_lits[0]?.getD 0#32 by
        rw [List.getElem?_eq_getElem h0_lt_tmp, Option.getD_some]]
      exact ev_res_unit_wp hF hAsn hstP hcv_pos (hrl1 ▸ hstI.cv ▸ htmp_lt) (hrl1 ▸ htmp_ent) hQ
        fun hU vsU mU hstU harU hvalU => hJ466 (hU, vsU) mU ⟨hstU, harU, hvalU⟩
  · refine head_wp_add rfl rfl <| ev_jnz_ugt
      (fun _ => head_wp_jump rfl rfl
        (hJ430 rpI (rcI + 1#64) weI false (rsI + 1#64) (clsI + 1#64) false hP vsP mP hstP))
      fun hle100 => head_wp_add rfl rfl <| head_wp_add rfl rfl <| ev_jnz_ugt
        (fun _ => ev_st_res_oom_ret hF hsP hstP.hhi hQ) fun hrp_not_gt => ?_
    have hrl_le100 : rlen.toNat ≤ 100 := htlP ▸ hle100
    have hrp_fit := ev_rp_fit_of_not_ugt hstI.r_hi hrl_le100 hsc0_lt
      (htlP ▸ Nat.not_lt.mpr hrp_not_gt)
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) ?_
    rw [htlP]
    exact ev_res_copy_wp hstP (hstI.cv ▸ hrl_le) hrl_le100 hrp_fit hbhi_lt_r
      (hstI.cv ▸ htmp_lt) htmp_nd htmp_ent fun rp' we' vs' m' hst' har' hval' =>
      hJ451 (rp', rcI + 1#64, we', fitO, clsI + 1#64, hP, vs') m'
        ⟨hst', by unfold EvC0Ok at hc0_P ⊢; rw [har', hval']; exact hc0_P⟩

private theorem ev_res_inner_loop_wp (hF : ElimFrameOk F) {lim_cls rpO rcO weO rsO clsO : BitVec 64}
    {a_off a_n a_mask a_lit b_off b_n b_mask gr c0 : BitVec 32} {gf fitO c0sat : Bool}
    {hS : FullHdr} {vsS : ArrVals} {mS : Mem 64} {J420 : Cont [i64, i64, i64, .bool, i64, i64]}
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hsb : EvSideBounds F_cur r_off h0 vs2 vsG a_off a_n a_mask a_lit b_off b_n b_mask)
    (hstS : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpO hS vsS mS)
    (hc0_ok : c0sat = false →
      EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vsS.arena vsS.values a_lit c0)
    (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q)
    (hJ420 : ∀ rp' rc' we' fit' rs' cls' h' vs' m',
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m' →
      J420 (rp', rc', we', fit', rs', cls', ()) m') :
    wp Γ Q X (evInnerExpr hp h0.scratch_cap h0.scratch_buf h0.values h0.tmp_lits
      h0.arena (h0.cur_vars <<< (1 : Nat)) lim_cls a_lit b_off b_n b_mask gr c0 gf fitO c0sat
      rpO rcO weO rsO clsO J420) mS := by
  have hsc0_lt : h0.scratch_cap.toNat < dimacsBound := hstS.scap ▸ hstS.inv.cap.scratch_cap_lt
  have hbhi_lt_sc := Nat.lt_of_lt_of_le hsb.bhi_lt_r hsb.r_off_le
  refine wp_join_state (ts := [i64, i64, i64, .bool, i64, i64, .bool, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 64 × Bool × BitVec 32 ×
      FullHdr × ArrVals)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
      s.2.2.2.2.2.2.2.1, ()))
    (fun (rp', _, _, _, _, _, _, _, h', vs') m' =>
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m')
    (fun _ ⟨rp', rc', we', fit', rs', cls', _, _, h', vs'⟩ m' hst' =>
      head_wp_jump rfl rfl (hJ420 rp' rc' we' fit' rs' cls' h' vs' m' hst')) fun _ hJ430 => ?_
  refine wp_while_state (ts := [i64, i64, i64, i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
      FullHdr × ArrVals)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, ()))
    (fun s => b_n.toNat - s.2.2.2.2.2.1.toNat)
    (fun (rpI, _, _, _, _, j, hI, vsI) mI =>
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hI vsI mI ∧
      (c0sat = false →
        EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vsI.arena vsI.values a_lit c0) ∧
      j.toNat ≤ b_n.toNat)
    (fun _ hInit => head_wp_jump rfl rfl
      (hInit (rpO, rcO, weO, rsO, clsO, 0#32, hS, vsS) mS ⟨hstS, hc0_ok, Nat.zero_le _⟩))
    fun _ ⟨rpI, rcI, weI, rsI, clsI, j, hI, vsI⟩ mI ⟨hstI, hc0I, _⟩ hInner => ?_
  have hsI := hstI.inv
  have hj := hJ430 (rpI, rcI, weI, fitO, rsI, clsI, c0sat, j, hI, vsI) mI hstI
  refine ev_jnz_ult (fun hj_lt => head_wp_jnz rfl (fun hfit_t => head_wp_jnz rfl
    (fun _ => head_wp_jump rfl rfl hj) fun hc0s_f => ?_)
    (fun _ => head_wp_jump rfl rfl hj)) (fun _ => head_wp_jump rfl rfl hj)
  subst hfit_t hc0s_f
  have hbn_lt : b_n.toNat < 2 ^ 32 := ev_dimacs_lt_u32
    (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hsb.b_off_hi) hbhi_lt_sc)
      hsc0_lt)
  have hj1_nat : (j + 1#32).toNat = j.toNat + 1 := ev_add1_32 hj_lt hbn_lt
  have hc0I' := hc0I rfl
  have hscr_pI : hI.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hsI.frame.cfg
  have har_pI : hI.arena = h0.arena := congrArg FullHdrCfg.arena hsI.frame.cfg
  have hscrlI : vsI.scratch_buf.length = h0.scratch_cap.toNat :=
    hstI.scap ▸ hsI.lens .scratch_buf (by decide)
  have harlI : vsI.arena.length = hI.arena_cap.toNat := hsI.lens .arena (by decide)
  refine wp_join_state (ts := [.bool]) (α := Bool) (fun x => (x, ())) (fun _ m' => m' = mI) ?_ ?_
  · rintro _ use_pair m' hm'; subst m'
    refine wp_join_state (ts := [i64, i64, i64, .bool, i64, i64, .bool, i32])
      (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, false, j, ()))
      (fun (rp', _, _, _, _, _, h', vs') m' =>
        EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m' ∧
        EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vs'.arena vs'.values a_lit c0)
      (fun _ ⟨rp', rc', we', _, rs', cls', h', vs'⟩ m' ⟨hst', hc0'⟩ =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hInner (rp', rc', we', rs', cls', j + 1#32, h', vs') m'
            (hj1_nat.symm ▸ ev_sub_succ hj_lt)
            ⟨hst', fun _ => hc0', hj1_nat.symm ▸ Nat.succ_le_of_lt hj_lt⟩)
      fun _ hJ437 => head_wp_jnz rfl (fun _ => ?_) (fun _ =>
        head_wp_jump rfl rfl (hJ437 (rpI, rcI, weI, true, rsI, clsI, hI, vsI) mI ⟨hstI, hc0I'⟩))
    have hboj_lt_bhi : b_off.toNat + j.toNat < bveHeapIdx h0 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) hsb.b_off_hi
    have hboj_eq : (b_off + j).toNat = b_off.toNat + j.toNat :=
      ev_add32 (ev_dimacs_lt_u32 (Nat.lt_trans (Nat.lt_trans hboj_lt_bhi hbhi_lt_sc) hsc0_lt))
    have hboj_lt : (b_off + j).toNat < vsI.scratch_buf.length :=
      hboj_eq.symm ▸ hscrlI.symm ▸ Nat.lt_trans hboj_lt_bhi hbhi_lt_sc
    refine head_wp_add rfl rfl <|
      ev_ld_ar32 hboj_lt (ev_focus1 .scratch_buf (by decide) hscr_pI hsI) ?_
    let c1 := vsI.scratch_buf[(b_off + j).toNat]'hboj_lt
    have hc1_slot : BveSlotOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vsI.arena
        (a_lit.toNat ^^^ 1) c1 := by
      have h1 := hsb.b_ok j.toNat hj_lt
      rw [← hstI.pre (b_off.toNat + j.toNat) hboj_lt_bhi, ← hboj_eq,
        List.getElem?_eq_getElem hboj_lt, Option.getD_some] at h1
      exact bveSlotOk_congr_refs h1 (hstI.alen ▸ hstI.refs)
    refine wp_join_state (ts := [.bool]) (α := Bool) (fun x => (x, ()))
      (fun skip m' => m' = mI ∧ (skip = false →
        BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vsI.arena (a_lit.toNat ^^^ 1) c1))
      ?_ ?_
    · rintro _ skip m' ⟨hm', hc1_ent⟩; subst m'
      refine wp_join_state (ts := [i64, i64, i64, .bool, i64, i64, .bool, i32])
        (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals)
        (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, false, j, ()))
        (fun (rp', _, _, _, _, _, h', vs') m' =>
          EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m' ∧
          EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vs'.arena vs'.values a_lit c0)
        (fun _ s m' hinv => head_wp_jump rfl rfl (hJ437 s m' hinv))
        fun _ hJ447 => head_wp_jnz rfl
          (fun _ => head_wp_jump rfl rfl
            (hJ447 (rpI, rcI, weI, true, rsI, clsI, hI, vsI) mI ⟨hstI, hc0I'⟩))
          fun hsf => ev_res_pair_wp hF hGP hAsn hstI hsb.scap_ge hsb.bhi_lt_r hsb.al_lt hc0I'
            (hc1_ent hsf) hQ
            (fun rp' rc' we' fit' rs' cls' sat' h' vs' m' hst' =>
              hJ430 (rp', rc', we', fit', rs', cls', sat', j, h', vs') m' hst')
            (fun rs' cls' h' vs' m' hst' hc0' =>
              hInner (rpI, rcI, weI, rs', cls', j + 1#32, h', vs') m'
                (hj1_nat.symm ▸ ev_sub_succ hj_lt)
                ⟨hst', fun _ => hc0', hj1_nat.symm ▸ Nat.succ_le_of_lt hj_lt⟩)
            (fun rp' rc' we' fit' rs' cls' h' vs' m' hst' hc0' =>
              hJ447 (rp', rc', we', fit', rs', cls', h', vs') m' ⟨hst', hc0'⟩)
    · intro _ hJ445
      refine head_wp_and rfl rfl <| ev_jnz_eq (fun hnb => ?_) fun hbin =>
        head_wp_jump rfl rfl (hJ445 false mI ⟨rfl, fun _ => by
          have hbin' : (c1 &&& 0x80000000#32) ≠ 0#32 := hbin
          unfold BveSlotOk at hc1_slot; unfold BveEntryOk
          rw [ite_eq_left (fun h => absurd h hbin')] at hc1_slot ⊢; exact hc1_slot⟩)
      have hnb' : (c1 &&& 0x80000000#32) = 0#32 := hnb
      have hcr1 : c1.toNat ∈ arenaClauseRefs vsI.arena hI.arena_len.toNat := by
        unfold BveSlotOk at hc1_slot
        rw [ite_eq_right (fun h => h hnb')] at hc1_slot; rw [hstI.alen]; exact hc1_slot
      have hc1_lt : c1.toNat < vsI.arena.length :=
        harlI.symm ▸ Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
            (hsI.wit.arena.refs_wf c1.toNat hcr1).1)
          hsI.bounds.arena_len_le
      refine ev_ld_ar32 hc1_lt (ev_focus1 .arena (by decide) har_pI hsI) <|
        head_wp_and rfl rfl <| ev_jnz_ne
          (fun _ => head_wp_jump rfl rfl (hJ445 true mI ⟨rfl, fun h => Bool.noConfusion h⟩))
          fun hng => head_wp_jump rfl rfl (hJ445 false mI ⟨rfl, fun _ => by
            unfold BveEntryOk; rw [ite_eq_right (fun h => h hnb')]
            refine ⟨hstI.alen.symm ▸ hcr1, ?_⟩
            unfold arenaClauseGarb arenaHdr
            rw [List.getElem?_eq_getElem hc1_lt, Option.getD_some, bne_eq_false_iff_eq]; exact hng⟩)
  · intro _ hJ435
    refine head_wp_jnz rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJ435 true mI rfl))
    have hbm_lt_bhi : b_mask.toNat + (j >>> (5 : Nat)).toNat < bveHeapIdx h0 := by
      rw [ev_shr5_32]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (ev_div32_lt hj_lt) _) hsb.b_mask_hi
    have hbm_lt : (b_mask + (j >>> (5 : Nat))).toNat < vsI.scratch_buf.length := by
      rw [ev_add32 (ev_dimacs_lt_u32 (Nat.lt_trans (Nat.lt_trans hbm_lt_bhi hbhi_lt_sc) hsc0_lt)),
        hscrlI]; exact Nat.lt_trans hbm_lt_bhi hbhi_lt_sc
    refine ev_mask_bit hbm_lt (ev_focus1 .scratch_buf (by decide) hscr_pI hsI) fun _ =>
      wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ())) (fun _ m' => m' = mI)
        (fun _ _ _ hm' => hm' ▸ head_wp_cmp_ne rfl rfl (head_wp_jump rfl rfl (hJ435 _ mI rfl)))
        fun _ hJ547 => ev_jnz_eq
          (fun _ => head_wp_ofBool rfl <| head_wp_jump rfl rfl (hJ547 _ mI rfl))
          (fun _ => head_wp_not_bool rfl <| head_wp_ofBool rfl <|
            head_wp_jump rfl rfl (hJ547 _ mI rfl))

private theorem ev_res_mid_loop_wp (hF : ElimFrameOk F) {lim_cls rp0 rc0 we0 rs0 cls0 : BitVec 64}
    {a_off a_n a_mask a_lit b_off b_n b_mask gr : BitVec 32} {fit0 gf : Bool}
    {hM : FullHdr} {vsM : ArrVals} {mM : Mem 64}
    {J390 : Cont [i64, i64, i64, .bool, i64, i64, i32]}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hsb : EvSideBounds F_cur r_off h0 vs2 vsG a_off a_n a_mask a_lit b_off b_n b_mask)
    (hstM : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp0 hM vsM mM)
    (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q)
    (hJ390 : ∀ rp' rc' we' fit' rs' cls' h' vs' m',
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m' →
      J390 (rp', rc', we', fit', rs', cls', gr + 1#32, ()) m') :
    wp Γ Q X (evMidExpr hp h0.scratch_cap h0.scratch_buf h0.values h0.tmp_lits
      h0.arena (h0.cur_vars <<< (1 : Nat)) lim_cls a_off a_n a_mask a_lit b_off b_n b_mask gr gf
      rp0 rc0 we0 fit0 rs0 cls0 J390) mM := by
  have hsc0_lt : h0.scratch_cap.toNat < dimacsBound := hstM.scap ▸ hstM.inv.cap.scratch_cap_lt
  have hbhi_lt_sc := Nat.lt_of_lt_of_le hsb.bhi_lt_r hsb.r_off_le
  refine wp_while_state (ts := [i64, i64, i64, .bool, i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 64 × BitVec 32 ×
      FullHdr × ArrVals)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, ()))
    (fun s => a_n.toNat - s.2.2.2.2.2.2.1.toNat)
    (fun (rpO, _, _, _, _, _, i, hO, vsO) mO =>
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpO hO vsO mO ∧ i.toNat ≤ a_n.toNat)
    (fun _ hInit => head_wp_jump rfl rfl
      (hInit (rp0, rc0, we0, fit0, rs0, cls0, 0#32, hM, vsM) mM ⟨hstM, Nat.zero_le _⟩))
    fun _ ⟨rpO, rcO, weO, fitO, rsO, clsO, i, hO, vsO⟩ mO ⟨hstO, _⟩ hMid => ?_
  have hsO := hstO.inv
  refine wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ m' => m' = mO)
    (fun _ ⟨⟩ _ hm' => hm' ▸ (head_wp_add rfl rfl <| head_wp_jump rfl rfl
      (hJ390 rpO rcO weO fitO rsO clsO hO vsO mO hstO))) fun _ hJ414 => ?_
  refine ev_jnz_ult (fun hi_lt => head_wp_jnz rfl (fun hfit_t => ?_)
    (fun _ => head_wp_jump rfl rfl (hJ414 () mO rfl)))
    (fun _ => head_wp_jump rfl rfl (hJ414 () mO rfl))
  subst hfit_t
  have han_lt : a_n.toNat < 2 ^ 32 := ev_dimacs_lt_u32
    (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hsb.a_off_hi) hbhi_lt_sc)
      hsc0_lt)
  have hi1_nat : (i + 1#32).toNat = i.toNat + 1 := ev_add1_32 hi_lt han_lt
  have hscr_pO : hO.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hsO.frame.cfg
  have hscrlO : vsO.scratch_buf.length = h0.scratch_cap.toNat :=
    hstO.scap ▸ hsO.lens .scratch_buf (by decide)
  refine wp_join_state (ts := [.bool]) (α := Bool) (fun x => (x, ())) (fun _ m' => m' = mO) ?_ ?_
  · rintro _ use_i m' hm'; subst m'
    refine wp_join_state (ts := [i64, i64, i64, .bool, i64, i64])
      (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, ()))
      (fun (rp', _, _, _, _, _, h', vs') m' =>
        EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m')
      (fun _ ⟨rp', rc', we', fit', rs', cls', h', vs'⟩ m' hst' =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hMid (rp', rc', we', fit', rs', cls', i + 1#32, h', vs') m'
            (hi1_nat.symm ▸ ev_sub_succ hi_lt) ⟨hst', hi1_nat.symm ▸ Nat.succ_le_of_lt hi_lt⟩)
      fun _ hJ420 => head_wp_jnz rfl (fun _ => ?_) (fun _ =>
        head_wp_jump rfl rfl (hJ420 (rpO, rcO, weO, true, rsO, clsO, hO, vsO) mO hstO))
    have haoi_lt_bhi : a_off.toNat + i.toNat < bveHeapIdx h0 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hsb.a_off_hi
    have haoi_eq : (a_off + i).toNat = a_off.toNat + i.toNat :=
      ev_add32 (ev_dimacs_lt_u32 (Nat.lt_trans (Nat.lt_trans haoi_lt_bhi hbhi_lt_sc) hsc0_lt))
    have haoi_lt : (a_off + i).toNat < vsO.scratch_buf.length :=
      haoi_eq.symm ▸ hscrlO.symm ▸ Nat.lt_trans haoi_lt_bhi hbhi_lt_sc
    refine head_wp_add rfl rfl <|
      ev_ld_ar32 haoi_lt (ev_focus1 .scratch_buf (by decide) hscr_pO hsO) ?_
    let c0 := vsO.scratch_buf[(a_off + i).toNat]'haoi_lt
    have hc0_slot : BveSlotOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena a_lit.toNat c0 :=
      by
      have h1 := hsb.a_ok i.toNat hi_lt
      rw [← hstO.pre (a_off.toNat + i.toNat) haoi_lt_bhi, ← haoi_eq,
        List.getElem?_eq_getElem haoi_lt, Option.getD_some] at h1; exact h1
    exact wp_join_state (ts := [.bool]) (α := Bool × FullHdr × ArrVals) (fun s => (s.1, ()))
      (fun (sat, hS, vsS) mS => EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpO hS vsS mS ∧
        (sat = false →
          EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vsS.arena vsS.values a_lit c0))
      (fun _ ⟨_, hS, vsS⟩ mS ⟨hstS, hc0S⟩ => ev_res_inner_loop_wp hF hGP hAsn hsb hstS hc0S hQ
        fun rp' rc' we' fit' rs' cls' h' vs' m' hst' =>
          hJ420 (rp', rc', we', fit', rs', cls', h', vs') m' hst')
      fun _ hJ428 => ev_res_c0_sat_wp hF hDec hPush hstO hsb.scap_ge hsb.bhi_lt_r hc0_slot
        fun sat hS vsS mS hstS hc0S => hJ428 (sat, hS, vsS) mS ⟨hstS, hc0S⟩
  · intro _ hJ418
    refine head_wp_jnz rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJ418 true mO rfl))
    have ham_lt_bhi : a_mask.toNat + (i >>> (5 : Nat)).toNat < bveHeapIdx h0 := by
      rw [ev_shr5_32]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (ev_div32_lt hi_lt) _) hsb.a_mask_hi
    have ham_lt : (a_mask + (i >>> (5 : Nat))).toNat < vsO.scratch_buf.length := by
      rw [ev_add32 (ev_dimacs_lt_u32 (Nat.lt_trans (Nat.lt_trans ham_lt_bhi hbhi_lt_sc) hsc0_lt)),
        hscrlO]; exact Nat.lt_trans ham_lt_bhi hbhi_lt_sc
    exact ev_mask_bit ham_lt (ev_focus1 .scratch_buf (by decide) hscr_pO hsO) fun _ =>
      head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ418 true mO rfl))
        (fun _ => head_wp_jump rfl rfl (hJ418 false mO rfl))

private theorem ev_res_groups_wp (hF : ElimFrameOk F) {res_sz0 lim_cls : BitVec 64}
    {a0_off a0_n a0_mask a0_lit b0_off b0_n b0_mask b0_lit ngroups : BitVec 32} {gf : Bool}
    {hG : FullHdr} {mG : Mem 64} {Jtail : Cont [i64, i64, i64, .bool]}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hsb : EvSideBounds F_cur r_off h0 vs2 vsG a0_off a0_n a0_mask a0_lit b0_off b0_n b0_mask)
    (hb0_lit : b0_lit.toNat = a0_lit.toNat ^^^ 1) (hng_le : ngroups.toNat ≤ 3)
    (hstG : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R r_off hG vsG mG)
    (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q)
    (hJtail : ∀ rp r_cnt w_est fit hT vsT mT,
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp hT vsT mT →
      Jtail (rp, r_cnt, w_est, fit, ()) mT) :
    wp Γ Q X (evGroupsExpr hp h0.scratch_cap h0.scratch_buf h0.values h0.tmp_lits
      h0.arena res_sz0 r_off (h0.cur_vars <<< (1 : Nat)) lim_cls a0_off a0_n a0_mask a0_lit
      b0_off b0_n b0_mask b0_lit ngroups gf Jtail) mG := by
  refine wp_while_state (ts := [i64, i64, i64, .bool, i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 64 × BitVec 32 ×
      FullHdr × ArrVals)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, ()))
    (fun s => ngroups.toNat - s.2.2.2.2.2.2.1.toNat)
    (fun (rp, _, _, _, _, _, gr, hM, vsM) mM =>
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp hM vsM mM ∧ gr.toNat ≤ ngroups.toNat)
    (fun _ hInit => head_wp_jump rfl rfl
      (hInit (r_off, 0#64, 0#64, true, res_sz0, 0#64, 0#32, hG, vsG) mG ⟨hstG, Nat.zero_le _⟩))
    fun _ ⟨rp, rc, we, fit, rs, cls, gr, hM, vsM⟩ mM ⟨hstM, _⟩ hGrp => ?_
  have hsM := hstM.inv
  refine wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ m' => m' = mM)
    (fun _ ⟨⟩ _ hm' => hm' ▸ ev_st_hdr (by decide) (FullHdr.slice_res_sz hM)
      (FullHdr.set_res_sz_toBytes hM rs) (ev_sep_lr4.mpr hsM.mem) fun mR hmR =>
      head_wp_jump rfl rfl <| hJtail rp rc we fit (hM.set_res_sz rs) vsM mR
        ⟨ev_set_res_sz hF hsM hmR, hstM.refs, hstM.alen, hstM.cv, hstM.scap, hstM.pre,
         hstM.hhi, hstM.r_lo, hstM.r_hi, hstM.res⟩) fun _ hJ392 => ?_
  refine ev_jnz_ult (fun hgr_lt => head_wp_jnz rfl (fun hfit_t => ?_)
    (fun _ => head_wp_jump rfl rfl (hJ392 () mM rfl)))
    (fun _ => head_wp_jump rfl rfl (hJ392 () mM rfl))
  subst hfit_t
  have hgr1_nat : (gr + 1#32).toNat = gr.toNat + 1 :=
    ev_add1_32 hgr_lt (Nat.lt_of_le_of_lt hng_le (by decide))
  refine wp_join_state (ts := [.bool]) (α := Bool) (fun x => (x, ())) (fun _ m' => m' = mM)
    ?_ fun _ hJ396 => head_wp_jnz rfl
      (fun _ => ev_jnz_eq (fun _ => head_wp_jump rfl rfl (hJ396 true mM rfl))
        (fun _ => head_wp_jump rfl rfl (hJ396 false mM rfl)))
      (fun _ => head_wp_jump rfl rfl (hJ396 false mM rfl))
  rintro _ sw1 m' hm'; subst m'
  refine wp_ternary_u32_any sw1 _ _ _ <| wp_ternary_u32_any sw1 _ _ _ <|
    wp_ternary_u32_any sw1 _ _ _ <| wp_ternary_u32_any sw1 _ _ _ <|
    wp_ternary_u32_any sw1 _ _ _ <| wp_ternary_u32_any sw1 _ _ _ <|
    wp_ternary_u32_any sw1 _ _ _ ?_
  have hcont := fun rp' rc' we' fit' rs' cls' h' vs' m' hst' =>
    hGrp (rp', rc', we', fit', rs', cls', gr + 1#32, h', vs') m'
      (hgr1_nat.symm ▸ ev_sub_succ hgr_lt) ⟨hst', hgr1_nat.symm ▸ Nat.succ_le_of_lt hgr_lt⟩
  cases sw1 with
  | true => exact ev_res_mid_loop_wp hF hDec hPush hGP hAsn (hsb.swap hb0_lit) hstM hQ hcont
  | false => exact ev_res_mid_loop_wp hF hDec hPush hGP hAsn hsb hstM hQ hcont

end ResLoops

/-! ## 5. Public Entry-Point Theorem -/

public theorem elimVar_res_loops_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp res_sz0 r_off lim_cls : BitVec 64}
    {v pl nl np nn neg_off pos_mask neg_mask : BitVec 32} {swap0 gf rg : Bool}
    {h0 hG : FullHdr} {vs0 vs2 vsG : ArrVals} {R : Mem 64 → Prop} {mG : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jtail : Cont [i64, i64, i64, .bool]}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hsG : ElimVarInv F F0 F_cur hp h0 vs0 R hG vsG mG)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (hpl_eq : pl.toNat = 2 * v.toNat) (hnl_eq : nl.toNat = 2 * v.toNat + 1)
    (hrefsG : arenaClauseRefs vsG.arena hG.arena_len.toNat =
      arenaClauseRefs vs2.arena h0.arena_len.toNat)
    (halG : hG.arena_len = h0.arena_len) (hcvG : hG.cur_vars = h0.cur_vars)
    (hscG : hG.scratch_cap = h0.scratch_cap)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat)
    (hhiG : (vsG.scratch_buf[bveHeapIdx hG]?.getD 0#32).toNat ≤ hG.cur_vars.toNat)
    (hnp_hi : np.toNat ≤ bveHeapIdx h0)
    (hno_hi : neg_off.toNat + nn.toNat ≤ bveHeapIdx h0)
    (hpm_hi : pos_mask.toNat + (np.toNat + 31) / 32 ≤ bveHeapIdx h0)
    (hnm_hi : neg_mask.toNat + (nn.toNat + 31) / 32 ≤ bveHeapIdx h0)
    (hbhi_lt_r : bveHeapIdx h0 < r_off.toNat)
    (hr_off_le : r_off.toNat ≤ h0.scratch_cap.toNat)
    (hpos2 : ∀ i < np.toNat,
      BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena (2 * v.toNat)
        (vs2.scratch_buf[i]?.getD 0#32))
    (hneg2 : ∀ j < nn.toNat,
      BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena (2 * v.toNat + 1)
        (vs2.scratch_buf[neg_off.toNat + j]?.getD 0#32))
    (hpsG : ∀ i < np.toNat, vsG.scratch_buf[i]? = vs2.scratch_buf[i]?)
    (hnsG : ∀ j < nn.toNat,
      vsG.scratch_buf[neg_off.toNat + j]? = vs2.scratch_buf[neg_off.toNat + j]?)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hJtail : ∀ (rp r_cnt w_est : BitVec 64) (fit : Bool) (hT : FullHdr) (vsT : ArrVals)
      (mT : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R hT vsT mT →
      arenaClauseRefs vsT.arena hT.arena_len.toNat =
        arenaClauseRefs vs2.arena h0.arena_len.toNat →
      hT.arena_len = h0.arena_len → hT.cur_vars = h0.cur_vars →
      hT.scratch_cap = h0.scratch_cap →
      (∀ i < np.toNat, vsT.scratch_buf[i]? = vs2.scratch_buf[i]?) →
      (∀ j < nn.toNat,
        vsT.scratch_buf[neg_off.toNat + j]? = vs2.scratch_buf[neg_off.toNat + j]?) →
      (vsT.scratch_buf[bveHeapIdx hT]?.getD 0#32).toNat ≤ hT.cur_vars.toNat →
      r_off.toNat ≤ rp.toNat → rp.toNat ≤ h0.scratch_cap.toNat →
      ResBufOk F_cur h0.cur_vars.toNat vsT.scratch_buf rp.toNat r_off.toNat →
      Jtail (rp, r_cnt, w_est, fit, ()) mT) :
    wp Γ Q X (evResLoopsExpr hp h0.scratch_cap h0.scratch_buf h0.values h0.tmp_lits
      h0.arena res_sz0 r_off (h0.cur_vars <<< (1 : Nat)) lim_cls pl nl np nn neg_off pos_mask
      neg_mask swap0 gf rg Jtail) mG := by
  dsimp only [evResLoopsExpr]
  have hstG : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R r_off hG vsG mG :=
    ⟨hsG, hrefsG, halG, hcvG, hscG, fun _ _ => rfl, hhiG, Nat.le_refl _, hr_off_le, .nil⟩
  have hnl_xor : nl.toNat = pl.toNat ^^^ 1 := by rw [hnl_eq, hpl_eq, nat_two_mul_xor1]
  have hpl_xor : pl.toNat = nl.toNat ^^^ 1 := by rw [hnl_xor, nat_xor1_xor1]
  have hsb_pn : EvSideBounds F_cur r_off h0 vs2 vsG 0#32 np pos_mask pl neg_off nn neg_mask := by
    refine ⟨hpl_eq.symm ▸ Nat.mul_lt_mul_of_pos_left hv0 (by decide : 0 < 2),
      by change 0 + np.toNat ≤ bveHeapIdx h0; rwa [Nat.zero_add], hno_hi, hpm_hi, hnm_hi,
      hbhi_lt_r, hr_off_le, hscap_ge, ?_, ?_⟩
    · intro i hi
      change BveSlotOk _ _ _ _ pl.toNat (vsG.scratch_buf[0 + i]?.getD 0#32)
      rw [Nat.zero_add, hpsG i hi, hpl_eq]; exact bveSlotOk_of_entry (hpos2 i hi)
    · intro j hj
      rw [hnsG j hj, ← hnl_xor, hnl_eq]; exact bveSlotOk_of_entry (hneg2 j hj)
  have htail' : ∀ rp r_cnt w_est fit hT vsT mT,
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp hT vsT mT →
      Jtail (rp, r_cnt, w_est, fit, ()) mT := fun rp rc we fit hT vsT mT hstT =>
    hJtail rp rc we fit hT vsT mT hstT.inv hstT.refs hstT.alen hstT.cv hstT.scap
      (fun i hi => (hstT.pre i (Nat.lt_of_lt_of_le hi hnp_hi)).trans (hpsG i hi))
      (fun j hj => (hstT.pre (neg_off.toNat + j)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hno_hi)).trans (hnsG j hj))
      hstT.hhi hstT.r_lo hstT.r_hi hstT.res
  refine wp_ternary_u32_any swap0 _ _ _ <| wp_ternary_u32_any swap0 _ _ _ <|
    wp_ternary_u32_any swap0 _ _ _ <| wp_ternary_u32_any swap0 _ _ _ <|
    wp_ternary_u32_any swap0 _ _ _ <| wp_ternary_u32_any swap0 _ _ _ <|
    wp_ternary_u32_any swap0 _ _ _ <| wp_ternary_u32_any swap0 _ _ _ ?_
  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
    (fun ng m' => m' = mG ∧ ng.toNat ≤ 3) ?_ fun _ hJ388 =>
    head_wp_jnz rfl (fun _ => wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
      (fun ng m' => m' = mG ∧ ng.toNat ≤ 3)
      (fun _ ng _ ⟨hm', hng_le⟩ => hm' ▸ head_wp_jump rfl rfl (hJ388 ng mG ⟨rfl, hng_le⟩))
      fun _ hJ699 => head_wp_jnz rfl
        (fun _ => head_wp_jump rfl rfl (hJ699 3#32 mG ⟨rfl, by decide⟩))
        (fun _ => head_wp_jump rfl rfl (hJ699 2#32 mG ⟨rfl, by decide⟩)))
      (fun _ => head_wp_jump rfl rfl (hJ388 1#32 mG ⟨rfl, by decide⟩))
  rintro _ ng m' ⟨hm', hng_le⟩; subst m'
  cases swap0 with
  | true =>
    exact ev_res_groups_wp hF hDec hPush hGP hAsn (hsb_pn.swap hnl_xor) hpl_xor hng_le hstG
      hQ htail'
  | false =>
    exact ev_res_groups_wp hF hDec hPush hGP hAsn hsb_pn hnl_xor hng_le hstG hQ htail'

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
