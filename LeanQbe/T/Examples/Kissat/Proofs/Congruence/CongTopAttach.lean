/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CongTopHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Congruence Top-Level Attach & Flush/Defrag Proofs (`Proofs.Congruence.CongTopAttach`)

`FC.Head` + `BytesLemmas` + `MemLemmas` WP proofs for:
1. `cg_attach_loop_{expr,wp}`: non-satisfied large clause occurrence attachment.
2. `cg_flush_defrag_{expr,wp}`: non-binary watch flushing and conditional `defrag_vectors`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 0. Pure `Nat`/`BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem cg_zext64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem cg_trunc32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
private theorem cg_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem cg_add1_64 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 :=
  cg_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) hn)
private theorem cg_add2_64 {x : BitVec 64} {n : Nat} (h : x.toNat + 2 ≤ n) (hn : n < 2 ^ 64) :
    (x + 2#64).toNat = x.toNat + 2 := cg_add64 (Nat.lt_of_le_of_lt h hn)
private theorem cg_add1_32 {x : BitVec 32} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) hn)]
private theorem cg_add3_zext {p : BitVec 64} {k : BitVec 32} (h : p.toNat + 3 + k.toNat < 2 ^ 64) :
    (p + 3#64 + k.setWidth 64).toNat = p.toNat + 3 + k.toNat := by
  have h3 : (p + 3#64).toNat = p.toNat + 3 :=
    cg_add64 (Nat.lt_of_le_of_lt (Nat.le_add_right _ k.toNat) h)
  rw [cg_add64 (by rw [h3, cg_zext64]; exact h), h3, cg_zext64]
private theorem cg_shl1_64 {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem cg_mul4_eq (idx : BitVec 64) :
    idx * 4#64 = BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), show i32.bytes = 4 from rfl, Nat.mul_comm])
private theorem cg_zext_i8 (idx : BitVec 32) :
    idx.setWidth 64 = BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [cg_zext64, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))])
private theorem cg_2l1_lt {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 : 2 * (l + 1) ≤ 2 * (2 * mv) :=
    Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.succ_le_of_lt hl) (Nat.mul_le_mul_left 2 hcv))
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * l + 1)) h1
private theorem cg_denseWatches_of_mode {F_cur : List (List Nat)} {cv al wl : Nat} {dm : BitVec 64}
    {ar wv ws : List (BitVec 32)} (hdm : dm ≠ 0#64)
    (h : ModeWatchesInv F_cur cv al wl dm ar wv ws) : DenseWatchesInv F_cur cv al wl ar wv ws := by
  unfold ModeWatchesInv at h; rwa [ite_eq_right (fun he => absurd he hdm)] at h
private theorem cg_sr {A B C : Mem 64 → Prop} {m : Mem 64} (h : ((A ⋆ B) ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := by rw [← sep_assoc]; exact h
private theorem cg_sl {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    ((A ⋆ B) ⋆ C) m := by rw [sep_assoc]; exact h
private theorem cg_rot2 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (B ⋆ (A ⋆ C)) m := by rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem cg_rot3 {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ D))) m) :
    (C ⋆ (A ⋆ (B ⋆ D))) m := cg_rot2 (sep_mono_r (fun _ => cg_rot2) h)
private theorem cg_carve_ar_mp {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      (ArrSet h (congAllArrs.filter (· ∉ [.arena])) vs ⋆ R)) m :=
  cg_sl (sep_mono_r (fun _ => cg_sr) (cg_sr (cg_carve_arena h vs ▸ hm)))
private theorem cg_carve_ar_mpr {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      (ArrSet h (congAllArrs.filter (· ∉ [.arena])) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m :=
  cg_carve_arena h vs ▸ cg_sl (sep_mono_r (fun _ => cg_sl) (cg_sr hm))
private theorem cg_focus_ar {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m) :
    (array (t := i32) h.arena vs.arena ⋆
      (Eq (h.At hp) ⋆ (ArrSet h (congAllArrs.filter (· ∉ [.arena])) vs ⋆ R))) m :=
  cg_rot2 (cg_sr (cg_carve_ar_mp hm))
private theorem cg_unfocus_ar {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.arena ar' ⋆
      (Eq (h.At hp) ⋆ (ArrSet h (congAllArrs.filter (· ∉ [.arena])) vs ⋆ R))) m) :
    (Eq (h.At hp) ⋆ ArrSet h congAllArrs (vs.set .arena ar') ⋆ R) m := by
  have hres : ArrSet h (congAllArrs.filter (· ∉ [.arena])) (vs.set .arena ar') =
      ArrSet h (congAllArrs.filter (· ∉ [.arena])) vs :=
    ArrSet.congr_vals fun b hb =>
      ArrVals.get_set_ne vs (fun he => (of_decide_eq_true (List.mem_filter.mp hb).2)
        (by subst he; decide)) _
  exact cg_carve_ar_mpr (by rw [hres]; exact cg_sl (cg_rot2 hm))
private theorem cg_focus_val {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m) :
    (array (t := i8) h.values vs.values ⋆ (Eq (h.At hp) ⋆ (array (t := i32) h.arena vs.arena ⋆
      (ArrSet h (congAllArrs.filter (· ∉ [.arena, .values])) vs ⋆ R)))) m := by
  rw [cg_carve_attach, sep_assoc, sep_assoc, sep_assoc] at hm
  exact cg_rot3 hm
private theorem cg_carve_wp_mp {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆
      (ArrSet h (congAllArrs.filter (· ∉ watchPushArrs)) vs ⋆ R)) m :=
  cg_sl (sep_mono_r (fun _ => cg_sr) (cg_sr (cg_carve_watchPush h vs ▸ hm)))
private theorem cg_repack_wp {hp : BitVec 64} {h h' : FullHdr} {vs vs_wp : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h'.CfgEq h)
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs vs_wp ⋆
      (ArrSet h (congAllArrs.filter (· ∉ watchPushArrs)) vs ⋆ R)) m) :
    (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs (cgOverlay watchPushArrs vs_wp vs) ⋆ R) m := by
  rw [cgOverlay_arrSet watchPushArrs_sub_all congAllArrs_nodup (by decide),
    ArrSet.congr_hdr (as := congAllArrs.filter (· ∉ watchPushArrs)) hcfg]
  exact cg_sl (sep_mono_r (fun _ => cg_sl) (cg_sr hm))

private def E64 := Expr Val Cont [i64]
private def cgLd32 (b idx : BitVec 64) (k : BitVec 32 → E64) : E64 :=
  .let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun a =>
  .let_ (Op.mk (.add i64) (.var b, .var a.1, ())) fun p => .load i32 (.var p.1) k
private def cgSt32 (b idx : BitVec 64) (v : Arg Val i32) (k : E64) : E64 :=
  .let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun a =>
  .let_ (Op.mk (.add i64) (.var b, .var a.1, ())) fun p => .store (t := i32) v (.var p.1) k
private def cgLdHdr (hp : BitVec 64) (off : Nat) (k : BitVec 64 → E64) : E64 :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p => .load i64 (.var p.1) k
private def cgStHdr (hp : BitVec 64) (off : Nat) (v : Arg Val i64) (k : E64) : E64 :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
    .store (t := i64) v (.var p.1) k
private def cgJnzCmp (op : CmpOp) {n : Nat} (a b : Arg Val (.bits n))
    (e₁ e₂ : E64) : E64 :=
  .let_ (Op.mk (.cmp op (.bits n) .bool rfl) (a, b, ())) fun c => .jnz (.var c.1) e₁ e₂

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem cg_ld_hdr {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : BitVec 64 → E64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) : wp Γ Q X (cgLdHdr hp off k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)
private theorem cg_st_hdr {hp : BitVec 64} {h h' : FullHdr} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : E64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (cgStHdr hp off v k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'
private theorem cg_st_hdr_all {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {off : Nat} {v0 : BitVec 64} {v : Arg Val i64} {k : E64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hcfg : h.CfgEq h') (hm : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (cgStHdr hp off v k) m :=
  cg_st_hdr hoff hslice hupd (cg_sr hm) fun m' hm' =>
    hk m' (cg_sl (by rw [← ArrSet.congr_hdr hcfg]; exact hm'))
private theorem cg_ld_ar64 {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {k : BitVec 32 → E64} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (cgLd32 base idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide)
    (show base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) by rw [cg_mul4_eq, hn])
    hlt hm hk
private theorem cg_st_ar64 {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {v : Arg Val i32} {k : E64} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (cgSt32 base idx v k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide)
    (show base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) by rw [cg_mul4_eq, hn])
    hlt hm hk
private theorem cg_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : E64}
    (h1 : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (h2 : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (cgJnzCmp .ult a b e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => h1 (of_decide_eq_true ht)) (fun hf => h2 (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem cg_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : E64}
    (h1 : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (h2 : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (cgJnzCmp .ugt a b e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => h1 (of_decide_eq_true ht)) (fun hf => h2 (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem cg_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : E64}
    (h1 : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₁ m)
    (h2 : a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (cgJnzCmp .uge a b e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun ht => h1 (of_decide_eq_true ht)) (fun hf => h2 (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem cg_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : E64}
    (h1 : a.val = b.val → wp Γ Q X e₁ m) (h2 : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (cgJnzCmp .eq a b e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun ht => h1 (beq_iff_eq.mp ht))
    (fun hf => h2 (fun he => by rw [he, beq_self_eq_true] at hf; exact Bool.noConfusion hf))
private theorem cg_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : E64}
    (h1 : a.val ≠ b.val → wp Γ Q X e₁ m) (h2 : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (cgJnzCmp .ne a b e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => h1 (bne_iff_ne.mp ht)) (fun hf => h2 (bne_eq_false_iff_eq.mp hf))
end HeadKit

/-! ## 1. `cg_attach_loop_expr` and `cg_attach_loop_wp` -/

@[expose] public noncomputable def cg_attach_loop_expr {V : Ty → Type} {L : List Ty → Type}
    (h pArena pVals nlits : V i64) (init_att_ok : V .bool)
    (k_after : Expr V L [i64]) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  let dec_cnt (off : BitVec 64) (k : Expr V L [i64]) : Expr V L [i64] :=
    .group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Jc =>
    .let_ ⟨.add i64, (.var h, (.imm off, ()))⟩ fun a1 =>
    .load i64 (.var a1.1) fun ld =>
    .let_ ⟨.cmp .ugt i64 .bool rfl, (.var ld, (.imm 0, ()))⟩ fun c =>
    .jnz (.var c.1)
      (.let_ ⟨.add i64, (.var h, (.imm off, ()))⟩ fun a2 =>
       .load i64 (.var a2.1) fun ld2 =>
       .let_ ⟨.sub i64, (.var ld2, (.imm 1, ()))⟩ fun s =>
       .let_ ⟨.add i64, (.var h, (.imm off, ()))⟩ fun a3 =>
       .store (t := i64) (.var s.1) (.var a3.1) (.jump Jc.1 ()))
      (.jump Jc.1 ())
  .group (sig := [[i64, .bool]]) (fun Js => .cons (fun p =>
    .group (sig := [[]]) (fun _ => .cons (fun _ => k_after) .nil) fun Js_1 =>
    .let_ ⟨.add i64, (.var h, (.imm 48, ()))⟩ fun p_1 =>
    .load i64 (.var p_1.1) fun ld =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var p.1, (.var ld, ()))⟩ fun p_2 =>
    .jnz (.var p_2.1)
      (.jnz (.var p.2.1)
        (ld32 pArena p.1 fun ld_hdr =>
         .let_ ⟨.add i64, (.var p.1, (.imm 2, ()))⟩ fun p_5 =>
         ld32 pArena p_5.1 fun ld_sz =>
         .let_ ⟨.trunc 64 32, (.var p.1, ())⟩ fun p_8 =>
         .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
           (.var h, (.var p_8.1, ())) fun p_9 =>
         .let_ ⟨.zext 32 64, (.var p_9.1, ())⟩ fun p_10 =>
         .group (sig := [[.bool]]) (fun _ => .cons (fun q =>
            .jump Js.1 (.var p_10.1, (.var q.1, ()))) .nil) fun Jatt2 =>
         .let_ ⟨.or i32, (.imm 524288, (.imm 4194304, ()))⟩ fun p_11m =>
         .let_ ⟨.and i32, (.var ld_hdr, (.var p_11m.1, ()))⟩ fun p_11 =>
         .let_ ⟨.cmp .eq i32 .bool rfl, (.var p_11.1, (.imm 0, ()))⟩ fun p_12 =>
         .jnz (.var p_12.1)
           (.let_ ⟨.cmp .uge i32 .bool rfl, (.var ld_sz, (.imm 3, ()))⟩ fun p_13 =>
            .jnz (.var p_13.1)
              (.group (sig := [[.bool, i32]]) (fun _ => .cons (fun q =>
                 .group (sig := [[.bool, i32]]) (fun _ => .cons (fun r =>
                    .jump Jatt2.1 (.var r.1, ())) .nil) fun Jatt3 =>
                 .jnz (.var q.1)
                   (.let_ ⟨.mul i64, (.var p.1, (.imm 4, ()))⟩ fun a1 =>
                    .let_ ⟨.add i64, (.var pArena, (.var a1.1, ()))⟩ fun a2 =>
                    .let_ ⟨.or i32, (.var ld_hdr, (.imm 524288, ()))⟩ fun a3 =>
                    .store (t := i32) (.var a3.1) (.var a2.1)
                      (.let_ ⟨.add i64, (.var h, (.imm 472, ()))⟩ fun g1 =>
                       .load i64 (.var g1.1) fun ld_g =>
                       .let_ ⟨.add i64, (.var ld_g, (.imm 3, ()))⟩ fun g2 =>
                       .let_ ⟨.zext 32 64, (.var ld_sz, ())⟩ fun g3 =>
                       .let_ ⟨.add i64, (.var g2.1, (.var g3.1, ()))⟩ fun g4 =>
                       .let_ ⟨.add i64, (.var h, (.imm 472, ()))⟩ fun g5 =>
                       .store (t := i64) (.var g4.1) (.var g5.1)
                         (dec_cnt 488 (.jump Jatt3.1 (.var p.2.1, (.var q.2.1, ()))))))
                   (.let_ ⟨.and i32, (.var ld_sz, (.imm 2147483647, ()))⟩ fun w0p =>
                    .group (sig := [[.bool, i32]]) (fun _ => .cons (fun r =>
                       .jump Jatt3.1 (.var r.1, (.var r.2.1, ()))) .nil) fun Jps =>
                    .group (sig := [[i32]]) (fun Jk => .cons (fun pk =>
                       .let_ ⟨.cmp .ult i32 .bool rfl, (.var pk.1, (.var ld_sz, ()))⟩ fun c1 =>
                       .jnz (.var c1.1)
                         (.let_ ⟨.add i64, (.var p.1, (.imm 3, ()))⟩ fun l1 =>
                          .let_ ⟨.zext 32 64, (.var pk.1, ())⟩ fun l2 =>
                          .let_ ⟨.add i64, (.var l1.1, (.var l2.1, ()))⟩ fun l3 =>
                          ld32 pArena l3.1 fun cl =>
                          .let_ ⟨.trunc 64 32, (.var p.1, ())⟩ fun cr32 =>
                          .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
                            "kissat_push_watch"
                            (.var h, (.var cl, (.var w0p.1, (.var cr32.1, (.imm 2, ())))))
                            fun ok =>
                          .jnz (.var ok.1)
                            (.let_ ⟨.add i32, (.var pk.1, (.imm 1, ()))⟩ fun pk1 =>
                             .jump Jk.1 (.var pk1.1, ()))
                            (.let_ ⟨.add i64, (.var h, (.imm 760, ()))⟩ fun o1 =>
                             .store (t := i64) (.imm 1) (.var o1.1)
                               (.jump Jps.1 (.imm false, (.var pk.1, ())))))
                         (.jump Jps.1 (.var p.2.1, (.var pk.1, ())))) .nil)
                      fun Jk => .jump Jk.1 (.imm 0, ()))) .nil)
               fun Jsat =>
               .group (sig := [[i32]]) (fun Jk => .cons (fun pk =>
                  .let_ ⟨.cmp .ult i32 .bool rfl, (.var pk.1, (.var ld_sz, ()))⟩ fun c1 =>
                  .jnz (.var c1.1)
                    (.let_ ⟨.add i64, (.var p.1, (.imm 3, ()))⟩ fun l1 =>
                     .let_ ⟨.zext 32 64, (.var pk.1, ())⟩ fun l2 =>
                     .let_ ⟨.add i64, (.var l1.1, (.var l2.1, ()))⟩ fun l3 =>
                     ld32 pArena l3.1 fun cl =>
                     .group (sig := [[]]) (fun _ => .cons (fun _ =>
                        .let_ ⟨.add i32, (.var pk.1, (.imm 1, ()))⟩ fun pk1 =>
                        .jump Jk.1 (.var pk1.1, ())) .nil) fun Jks =>
                     .let_ ⟨.zext 32 64, (.var cl, ())⟩ fun cl64 =>
                     .let_ ⟨.cmp .ult i64 .bool rfl, (.var cl64.1, (.var nlits, ()))⟩ fun cn =>
                     .jnz (.var cn.1)
                       (.let_ ⟨.zext 32 64, (.var cl, ())⟩ fun vc1 =>
                        .let_ ⟨.add i64, (.var pVals, (.var vc1.1, ()))⟩ fun vc2 =>
                        .load i8 (.var vc2.1) fun vld =>
                        .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z0 =>
                        .let_ ⟨.sext 8 32, (.var vld, ())⟩ fun sv1 =>
                        .let_ ⟨.sext 8 32, (.var z0.1, ())⟩ fun sv2 =>
                        .let_ ⟨.cmp .sgt i32 .bool rfl, (.var sv1.1, (.var sv2.1, ()))⟩ fun cs =>
                        .jnz (.var cs.1) (.jump Jsat.1 (.imm true, (.var pk.1, ())))
                          (.jump Jks.1 ()))
                       (.jump Jks.1 ()))
                    (.jump Jsat.1 (.imm false, (.var pk.1, ())))) .nil)
                 fun Jk => .jump Jk.1 (.imm 0, ()))
              (.jump Jatt2.1 (.var p.2.1, ())))
           (.jump Jatt2.1 (.var p.2.1, ())))
        (.jump Js_1.1 ()))
      (.jump Js_1.1 ()))
    .nil) fun Js => .jump Js.1 (.imm 0, (.var init_att_ok, ()))

private theorem cg_att_w0p_props {sz : BitVec 32} (h3 : 3 ≤ sz.toNat) (hlt : sz.toNat < 2 ^ 31) :
    let w0p := sz &&& 0x7FFFFFFF#32
    (w0p &&& 0x80000000#32) = 0#32 ∧ w0p ≠ 0xFFFFFFFF#32 ∧ 3 ≤ w0p.toNat := by
  intro w0p
  have hw_eq : w0p = sz := by
    apply BitVec.eq_of_toNat_eq; dsimp only [w0p]; rw [BitVec.toNat_and]
    rw [show (2147483647#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  rw [hw_eq]
  have hm : (sz &&& 0x80000000#32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
    simp only [BitVec.toNat_and, Nat.testBit_and,
      show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl,
      Nat.testBit_two_pow, BitVec.toNat_zero, Nat.zero_testBit]
    by_cases h31 : i = 31
    · subst h31; simp only [Nat.testBit_lt_two_pow hlt, Bool.false_and]
    · simp only [decide_eq_false (Ne.symm h31), Bool.and_false]
  exact ⟨hm, fun h => by rw [h] at hm; exact absurd hm (by decide), h3⟩

private def CgAttPres (vsa vsb : ArrVals) : Prop :=
  vsb.lit_mark = vsa.lit_mark ∧ vsb.scratch_buf = vsa.scratch_buf

private theorem cg_attPres_pushWatch {vsb : ArrVals} {wvec' wstk' wsort' : List (BitVec 32)} :
    CgAttPres vsb
      (cgOverlay watchPushArrs (((vsb.set .watch_vec wvec').set .watch_stk wstk').set .wsort
        wsort') vsb) :=
  ⟨cgOverlay_not_mem (sub := watchPushArrs) (a := .lit_mark) (by decide),
   cgOverlay_not_mem (sub := watchPushArrs) (a := .scratch_buf) (by decide)⟩

private theorem cg_attach_sat_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {R : Mem 64 → Prop}
    {hp ap nlits : BitVec 64} {sz : BitVec 32} {ha : FullHdr} {vsa : ArrVals} {ma : Mem 64}
    {Jsat : Cont [.bool, i32]}
    (hbd_sz : ap.toNat + 3 + sz.toNat ≤ vsa.arena.length)
    (har_lt : vsa.arena.length < 2 * dimacsBound) (hsz_lt31 : sz.toNat < 2 ^ 31)
    (hnl_le : nlits.toNat ≤ vsa.values.length)
    (hma : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma)
    (hJsat : ∀ (sat : Bool) (k : BitVec 32) (m : Mem 64),
      (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) m → Jsat (sat, (k, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun Jk => .cons (fun pk =>
      cgJnzCmp .ult (.var pk.1) (.var sz)
        (.let_ (Op.mk (.add i64) (.var ap, .imm 3#64, ())) fun l1 =>
         .let_ (Op.mk (.zext 32 64) (.var pk.1, ())) fun l2 =>
         .let_ (Op.mk (.add i64) (.var l1.1, .var l2.1, ())) fun l3 =>
         cgLd32 ha.arena l3.1 fun cl =>
         .group (sig := [[]]) (fun _ => .cons (fun _ =>
            .let_ (Op.mk (.add i32) (.var pk.1, .imm 1#32, ())) fun pk1 =>
            .jump Jk.1 (.var pk1.1, ())) .nil) fun Jks =>
         .let_ (Op.mk (.zext 32 64) (.var cl, ())) fun cl64 =>
         cgJnzCmp .ult (.var cl64.1) (.var nlits)
           (.let_ (Op.mk (.zext 32 64) (.var cl, ())) fun vc1 =>
            .let_ (Op.mk (.add i64) (.var ha.values, .var vc1.1, ())) fun vc2 =>
            .load i8 (.var vc2.1) fun vld =>
            .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z0 =>
            .let_ (Op.mk (.sext 8 32) (.var vld, ())) fun sv1 =>
            .let_ (Op.mk (.sext 8 32) (.var z0.1, ())) fun sv2 =>
            .let_ (Op.mk (.cmp .sgt i32 .bool rfl) (.var sv1.1, .var sv2.1, ())) fun cs =>
            .jnz (.var cs.1) (.jump Jsat (.imm true, (.var pk.1, ()))) (.jump Jks.1 ()))
           (.jump Jks.1 ()))
        (.jump Jsat (.imm false, (.var pk.1, ())))) .nil)
      fun Jk => .jump Jk.1 (.imm 0#32, ())) ma := by
  refine wp_loop_inv (ts := [i32])
    (fun (pk, ()) mk => (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) mk ∧ pk.toNat ≤ sz.toNat)
    (fun (pk, ()) _ => sz.toNat - pk.toNat)
    (fun _ hJk => head_wp_jump rfl rfl (hJk (0#32, ()) ma ⟨hma, Nat.zero_le _⟩))
    fun _ ⟨pk, ()⟩ mk ⟨hmk, _⟩ ihk => ?_
  refine cg_jnz_ult (fun hpk_lt0 => ?_) (fun _ => head_wp_jump rfl rfl (hJsat false pk mk hmk))
  have hpk_lt : pk.toNat < sz.toNat := hpk_lt0
  have hpk_ar : ap.toNat + 3 + pk.toNat < vsa.arena.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpk_lt _) hbd_sz
  have hpk_n := cg_add3_zext (p := ap) (k := pk)
    (Nat.lt_trans (Nat.lt_trans hpk_ar har_lt) (by decide))
  have hpk1 := cg_add1_32 hpk_lt (Nat.lt_trans hsz_lt31 (by decide))
  refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    cg_ld_ar64 hpk_n hpk_ar (cg_focus_ar hmk) ?_
  refine wp_join_group (ts := []) (fun () m => (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) m)
    (fun _ () mk' hmk' => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ihk (pk + 1#32, ()) mk'
        (by dsimp only; rw [hpk1]; exact Nat.sub_lt_sub_left hpk_lt (Nat.lt_succ_self _))
        ⟨hmk', hpk1.symm ▸ Nat.succ_le_of_lt hpk_lt⟩)
    fun _ hJks => head_wp_zext rfl (by decide) <| cg_jnz_ult (fun hcl_lt => ?_)
      (fun _ => head_wp_jump rfl rfl (hJks () mk hmk))
  have hcl_v : (vsa.arena[ap.toNat + 3 + pk.toNat]'hpk_ar).toNat < vsa.values.length :=
    Nat.lt_of_lt_of_le (cg_zext64 _ ▸ hcl_lt) hnl_le
  exact head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide)
      (show ha.values + (vsa.arena[ap.toNat + 3 + pk.toNat]'hpk_ar).setWidth 64 =
          ha.values + BitVec.ofNat 64 (i8.bytes * (vsa.arena[ap.toNat + 3 + pk.toNat]'hpk_ar).toNat)
        by rw [cg_zext_i8]) hcl_v (cg_focus_val hmk) <|
    head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_sgt rfl rfl <| head_wp_jnz rfl
      (fun _ => head_wp_jump rfl rfl (hJsat true pk mk hmk))
      (fun _ => head_wp_jump rfl rfl (hJks () mk hmk))

private theorem cg_attach_mark_garb_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {R : Mem 64 → Prop} {hp ap : BitVec 64} {sz k2 : BitVec 32} {att_ok : Bool} {ms : Mem 64}
    {Jatt3 : Cont [.bool, i32]}
    (hcfg : ha.CfgEq h0) (hal : ha.arena_len = h0.arena_len)
    (hsta : CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa)
    (hap_mem : ap.toNat ∈ arenaClauseRefs vsa.arena ha.arena_len.toNat)
    (hap0 : ap.toNat < vsa.arena.length)
    (hms : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ms)
    (hJatt3 : ∀ hb vsb mj, hb.CfgEq h0 → hb.arena_len = h0.arena_len → CgAttPres vsa vsb →
      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb →
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mj → Jatt3 (att_ok, (k2, ())) mj) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var ap, .imm 4#64, ())) fun a1 =>
      .let_ (Op.mk (.add i64) (.var ha.arena, .var a1.1, ())) fun a2 =>
      .let_ (Op.mk (.or i32) (.var (vsa.arena[ap.toNat]'hap0), .imm 524288#32, ())) fun a3 =>
      .store (t := i32) (.var a3.1) (.var a2.1)
        (cgLdHdr hp 472 fun ld_g =>
         .let_ (Op.mk (.add i64) (.var ld_g, .imm 3#64, ())) fun g2 =>
         .let_ (Op.mk (.zext 32 64) (.var sz, ())) fun g3 =>
         .let_ (Op.mk (.add i64) (.var g2.1, .var g3.1, ())) fun g4 =>
         cgStHdr hp 472 (.var g4.1)
           (.group (sig := [[]]) (fun _ => .cons (fun _ =>
              .jump Jatt3 (.var att_ok, (.var k2, ()))) .nil) fun Jc =>
            cgLdHdr hp 488 fun ld =>
            cgJnzCmp .ugt (.var ld) (.imm 0#64)
              (cgLdHdr hp 488 fun ld2 =>
               .let_ (Op.mk (.sub i64) (.var ld2, .imm 1#64, ())) fun s =>
               cgStHdr hp 488 (.var s.1) (.jump Jc.1 ()))
              (.jump Jc.1 ())))) ms := by
  let h_mg := ha.set_arena_garbage (ha.arena_garbage + 3#64 + sz.setWidth 64)
  let vs_mg := vsa.set .arena (vsa.arena.set ap.toNat ((vsa.arena[ap.toNat]'hap0) ||| 524288#32))
  have hst_mg := cg_coreState_markGarb hsta hap_mem hap0 (ha.arena_garbage + 3#64 + sz.setWidth 64)
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_or rfl rfl <|
    wp_store_array (t := i32) (by decide)
      (show ha.arena + ap * 4#64 = ha.arena + BitVec.ofNat 64 (i32.bytes * ap.toNat) by
        rw [cg_mul4_eq]) hap0 (cg_focus_ar hms) fun m1 hm1 => ?_
  have hm1_all : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vs_mg ⋆ R) m1 := cg_unfocus_ar hm1
  refine cg_ld_hdr (by decide) (FullHdr.slice_arena_garbage ha) (cg_sr hm1_all) <|
    head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    cg_st_hdr_all (by decide) (FullHdr.slice_arena_garbage ha)
      (FullHdr.set_arena_garbage_toBytes ha _) (rfl : ha.CfgEq h_mg) hm1_all fun m_mg hm_mg => ?_
  refine wp_join_group (ts := [])
    (fun () mj => ∃ hb, hb.CfgEq h0 ∧ hb.arena_len = h0.arena_len ∧
      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vs_mg ∧
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vs_mg ⋆ R) mj)
    (fun _ () mj ⟨hb, hcb, halb, hstb, hmj⟩ =>
      head_wp_jump rfl rfl (hJatt3 hb vs_mg mj hcb halb ⟨rfl, rfl⟩ hstb hmj))
    fun _ hJc => cg_ld_hdr (by decide) (FullHdr.slice_num_irred h_mg) (cg_sr hm_mg) <|
      cg_jnz_ugt (fun _ => cg_ld_hdr (by decide) (FullHdr.slice_num_irred h_mg) (cg_sr hm_mg) <|
        head_wp_sub rfl rfl <| cg_st_hdr_all (by decide) (FullHdr.slice_num_irred h_mg)
          (FullHdr.set_num_irred_toBytes h_mg _) (rfl : h_mg.CfgEq _) hm_mg fun m2 hm2 =>
          head_wp_jump rfl rfl (hJc () m2 ⟨h_mg.set_num_irred (h_mg.num_irred - 1#64), hcfg, hal,
            cg_coreState_with_num_irred hst_mg (h_mg.num_irred - 1#64), hm2⟩))
      (fun _ => head_wp_jump rfl rfl (hJc () m_mg ⟨h_mg, hcfg, hal, hst_mg, hm_mg⟩))

private theorem cg_attach_push_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {R : Mem 64 → Prop} {hp ap : BitVec 64} {sz : BitVec 32} {att_ok : Bool} {ms : Mem 64}
    {Jatt3 : Cont [.bool, i32]}
    (hcfg : ha.CfgEq h0) (hal : ha.arena_len = h0.arena_len)
    (hsta : CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa)
    (hap_mem : ap.toNat ∈ arenaClauseRefs vsa.arena ha.arena_len.toNat)
    (hap_w32 : (ap.setWidth 32).toNat = ap.toNat)
    (hap32_lt : (ap.setWidth 32).toNat < 0x80000000)
    (hbd_sz : ap.toNat + 3 + sz.toNat ≤ vsa.arena.length)
    (har_lt : vsa.arena.length < 2 * dimacsBound) (hsz_ge3 : 3 ≤ sz.toNat)
    (hsz_lt31 : sz.toNat < 2 ^ 31)
    (hms : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ms)
    (hJatt3 : ∀ att' k2 hb vsb mj, hb.CfgEq h0 → hb.arena_len = h0.arena_len → CgAttPres vsa vsb →
      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb →
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mj → Jatt3 (att', (k2, ())) mj) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (.var sz, .imm 2147483647#32, ())) fun w0p =>
      .group (sig := [[.bool, i32]]) (fun _ => .cons (fun r =>
        .jump Jatt3 (.var r.1, (.var r.2.1, ()))) .nil) fun Jps =>
      .group (sig := [[i32]]) (fun Jk => .cons (fun pk =>
        cgJnzCmp .ult (.var pk.1) (.var sz)
          (.let_ (Op.mk (.add i64) (.var ap, .imm 3#64, ())) fun l1 =>
           .let_ (Op.mk (.zext 32 64) (.var pk.1, ())) fun l2 =>
           .let_ (Op.mk (.add i64) (.var l1.1, .var l2.1, ())) fun l3 =>
           cgLd32 ha.arena l3.1 fun cl =>
           .let_ (Op.mk (.trunc 64 32) (.var ap, ())) fun cr32 =>
           .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
             (.var hp, (.var cl, (.var w0p.1, (.var cr32.1, (.imm 2#32, ()))))) fun ok =>
           .jnz (.var ok.1)
             (.let_ (Op.mk (.add i32) (.var pk.1, .imm 1#32, ())) fun pk1 =>
              .jump Jk.1 (.var pk1.1, ()))
             (cgStHdr hp 760 (.imm 1#64) (.jump Jps.1 (.imm false, (.var pk.1, ())))))
          (.jump Jps.1 (.var att_ok, (.var pk.1, ())))) .nil)
        fun Jk => .jump Jk.1 (.imm 0#32, ())) ms := by
  let w0p := sz &&& 2147483647#32
  have hw0p := cg_att_w0p_props hsz_ge3 hsz_lt31
  refine head_wp_and rfl rfl <| wp_join_group (ts := [.bool, i32])
    (fun (att', _k2, ()) mp => ∃ hb vsb, hb.CfgEq h0 ∧ hb.arena_len = h0.arena_len ∧
      CgAttPres vsa vsb ∧ CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb ∧
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mp)
    (fun _ ⟨att', k2, ()⟩ mp ⟨hb, vsb, hcb, halb, hpb, hstb, hmp⟩ =>
      head_wp_jump rfl rfl (hJatt3 att' k2 hb vsb mp hcb halb hpb hstb hmp))
    fun _ hJps => ?_
  refine wp_loop_inv (ts := [i32])
    (fun (pk, ()) mp => ∃ hb vsb, hb.CfgEq ha ∧ hb.arena_len = ha.arena_len ∧
      vsb.arena = vsa.arena ∧ CgAttPres vsa vsb ∧ pk.toNat ≤ sz.toNat ∧
      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb ∧
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mp)
    (fun (pk, ()) _ => sz.toNat - pk.toNat)
    (fun _ hJk => head_wp_jump rfl rfl
      (hJk (0#32, ()) ms ⟨ha, vsa, rfl, rfl, rfl, ⟨rfl, rfl⟩, Nat.zero_le _, hsta, hms⟩))
    fun _ ⟨pk, ()⟩ mp ⟨hb, vsb, hcb, halb, harb, hpb, _, hstb, hmp⟩ ihk => ?_
  refine cg_jnz_ult (fun hpk_lt0 => ?_) (fun _ =>
    head_wp_jump rfl rfl (hJps (att_ok, (pk, ())) mp
      ⟨hb, vsb, hcb.trans hcfg, halb.trans hal, hpb, hstb, hmp⟩))
  have hpk_lt : pk.toNat < sz.toNat := hpk_lt0
  have hpk_ar : ap.toNat + 3 + pk.toNat < vsb.arena.length :=
    harb.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpk_lt _) hbd_sz
  have hpk_n := cg_add3_zext (p := ap) (k := pk)
    (Nat.lt_trans (Nat.lt_trans (harb ▸ hpk_ar) har_lt) (by decide))
  have hpk1 := cg_add1_32 hpk_lt (Nat.lt_trans hsz_lt31 (by decide))
  have har_ptr : hb.arena = ha.arena := congrArg FullHdrCfg.arena hcb.symm
  refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    cg_ld_ar64 hpk_n hpk_ar (har_ptr ▸ cg_focus_ar hmp) <|
    head_wp_trunc rfl (by decide) <|
    head_wp_call (vs := (hp, vsb.arena[ap.toNat + 3 + pk.toNat]'hpk_ar, w0p, ap.setWidth 32,
      2#32, ())) rfl <| hWatchPush _ _ _ _ ?_
  have hap_ref_b : (ap.setWidth 32).toNat ∈ arenaClauseRefs vsb.arena hb.arena_len.toNat := by
    rw [hap_w32, halb, harb]; exact hap_mem
  refine ⟨hb, vsb, ArrSet hb (congAllArrs.filter (· ∉ watchPushArrs)) vsb ⋆ R,
    cg_watchHdrBounds_of_denseHdr hstb.core.bounds,
    (fun _ h_a => hstb.arr_lens _ (watchPushArrs_sub_all h_a)),
    (cg_denseWatches_of_mode hstb.core.dense_nonzero hstb.core.witness.watches).layout,
    fun h => absurd h (by decide),
    fun _ => ⟨hw0p.2.1, fun h => absurd (h ▸ hap32_lt) (by decide)⟩, cg_carve_wp_mp hmp,
    fun ok wvec' wstk' wsort' wlen' wu' mp' hwb' hlen_wp hlay' hoth hok_t hok_f hmp' => ?_⟩
  let h' := pushWatchHdr hb wlen' wu'
  let vs_wp := ((vsb.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  let vs' := cgOverlay watchPushArrs vs_wp vsb
  have hst' := cg_coreState_of_pushWatch hstb hwb' hlen_wp hlay' hoth
    (fun ht => let ⟨h1, _, h3, h4, h5, h6⟩ := hok_t ht; ⟨h1, h3, h4, h5, h6 rfl⟩)
    (fun hf hl => (hok_f hf).1 hl) ⟨hw0p.1, hap32_lt, hap_ref_b, hw0p.2.2⟩
  have hmp_all : (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) mp' :=
    cg_repack_wp (rfl : h'.CfgEq hb) hmp'
  have hpr : CgAttPres vsa vs' :=
    ⟨cg_attPres_pushWatch.1.trans hpb.1, cg_attPres_pushWatch.2.trans hpb.2⟩
  refine head_wp_jnz rfl (fun _ => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
    ihk (pk + 1#32, ()) mp'
      (by dsimp only; rw [hpk1]; exact Nat.sub_lt_sub_left hpk_lt (Nat.lt_succ_self _))
      ⟨h', vs', hcb, halb, (cgOverlay_not_mem (a := .arena) (by decide)).trans harb, hpr,
       hpk1.symm ▸ Nat.succ_le_of_lt hpk_lt, hst', hmp_all⟩)
    fun _ => cg_st_hdr_all (by decide) (FullHdr.slice_oom h') (FullHdr.set_oom_toBytes h' 1#64)
      (rfl : h'.CfgEq _) hmp_all fun m_oom hm_oom =>
      have hst_oom := cg_coreState_with_oom hst' 1#64
      head_wp_jump rfl rfl (hJps (false, (pk, ())) m_oom
        ⟨h'.set_oom 1#64, vs', hcb.trans hcfg, hst_oom.hdr.arena_len, hpr, hst_oom, hm_oom⟩)

public theorem cg_attach_loop_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {hp : BitVec 64} {nlits : Val i64} {init_att_ok : Bool} {k_after : Expr Val Cont [i64]}
    (hnlits : nlits.toNat = 2 * h0.cur_vars.toNat)
    (hst0 : CongCoreState F0 F_cur congAllArrs h0 h0 vs0 vs0)
    (hm0 : (Eq (h0.At hp) ⋆ ArrSet h0 congAllArrs vs0 ⋆ R) m0)
    (hk_after : ∀ h_att vs_att m_att,
      CongCoreState F0 F_cur congAllArrs h0 h_att vs0 vs_att →
      vs_att.lit_mark = vs0.lit_mark → vs_att.scratch_buf = vs0.scratch_buf →
      (Eq (h_att.At hp) ⋆ ArrSet h_att congAllArrs vs_att ⋆ R) m_att →
      wp Γ Q X k_after m_att) :
    wp Γ Q X (cg_attach_loop_expr hp h0.arena h0.values nlits init_att_ok k_after) m0 := by
  unfold cg_attach_loop_expr
  refine wp_loop_inv (ts := [i64, .bool])
    (Inv := fun (ap, _att_ok, ()) ma => ∃ ha vsa,
      ha.CfgEq h0 ∧ ha.arena_len = h0.arena_len ∧ ap.toNat ≤ h0.arena_len.toNat ∧
      (ap.toNat = h0.arena_len.toNat ∨ ap.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) ∧
      CgAttPres vs0 vsa ∧ CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa ∧
      (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma)
    (μ := fun (ap, _, ()) _ => h0.arena_len.toNat - ap.toNat) ?_ ?_
  · intro _ hJap
    refine head_wp_jump rfl rfl <| hJap (0#64, (init_att_ok, ())) m0
      ⟨h0, vs0, rfl, rfl, Nat.zero_le _, ?_, ⟨rfl, rfl⟩, hst0, hm0⟩
    by_cases hz : 0 < h0.arena_len.toNat
    · exact Or.inr (cg_arenaClauseRefs_zero_mem hst0.core.witness.arena hz)
    · exact Or.inl (Nat.eq_zero_of_not_pos hz).symm
  · rintro _ ⟨ap, att_ok, ⟨⟩⟩ ma ⟨ha, vsa, hcfg, hal, _, hap_ref, hpa, hsta, hma⟩ ihap
    refine wp_join_group (ts := [])
      (fun () m_att => ∃ hb vsb, CgAttPres vs0 vsb ∧
        CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb ∧
        (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) m_att)
      (fun _ () m_att ⟨hb, vsb, hpb, hstb, hm_att⟩ =>
        hk_after hb vsb m_att hstb hpb.1 hpb.2 hm_att) fun _ hJatt => ?_
    refine cg_ld_hdr (by decide) (FullHdr.slice_arena_len ha) (cg_sr hma) <|
      cg_jnz_ult (fun hap_lt => head_wp_jnz rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJatt () ma ⟨ha, vsa, hpa, hsta, hma⟩)))
      (fun _ => head_wp_jump rfl rfl (hJatt () ma ⟨ha, vsa, hpa, hsta, hma⟩))
    have hap_lt0 : ap.toNat < h0.arena_len.toNat := hal ▸ hap_lt
    have hap_mem0 : ap.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat :=
      hap_ref.resolve_left (Nat.ne_of_lt hap_lt0)
    have hap_mem : ap.toNat ∈ arenaClauseRefs vsa.arena ha.arena_len.toNat :=
      hsta.arena_refs.symm ▸ hap_mem0
    have hwf := hsta.core.witness.arena.refs_wf ap.toNat hap_mem
    have hac := hsta.core.bounds.arena_cap_lt
    have har_len : vsa.arena.length = ha.arena_cap.toNat := hsta.arr_lens .arena (by decide)
    have har_lt : vsa.arena.length < 2 * dimacsBound := har_len.symm ▸ hac
    have hval_len : vsa.values.length = 2 * ha.max_vars.toNat := hsta.arr_lens .values (by decide)
    have hnl_le : nlits.toNat ≤ vsa.values.length := by
      rw [hnlits, hsta.hdr.cur_vars.symm, hval_len]
      exact Nat.mul_le_mul_left 2 hsta.core.bounds.cur_vars_le
    have hap0 : ap.toNat < vsa.arena.length := har_len.symm ▸
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
        (Nat.le_trans hwf.1 hsta.core.bounds.arena_len_le)
    have hap2 : ap.toNat + 2 < vsa.arena.length := har_len.symm ▸
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) ap.toNat)
        (Nat.le_trans hwf.1 hsta.core.bounds.arena_len_le)
    have hap2_n := cg_add2_64 (Nat.le_of_lt hap2) (Nat.lt_trans har_lt (by decide))
    have hap_w32 := cg_trunc32 (Nat.lt_trans (Nat.lt_trans hap0 har_lt) (by decide))
    have hap32_lt : (ap.setWidth 32).toNat < 0x80000000 :=
      hap_w32.symm ▸ Nat.lt_trans (Nat.lt_trans hap0 har_lt) (by decide)
    have har_e : h0.arena = ha.arena := congrArg FullHdrCfg.arena hcfg
    have hval_e : h0.values = ha.values := congrArg FullHdrCfg.values hcfg
    rw [har_e, hval_e]
    let sz := vsa.arena[ap.toNat + 2]'hap2
    have hnxt_bnd := arenaNextOff_bounds (ar := vsa.arena) (alen := ha.arena_len.toNat) hwf.1
    have hncr_ref := cg_arenaClauseRefs_next_or_end hsta.core.witness.arena hap_mem
    refine cg_ld_ar64 rfl hap0 (cg_focus_ar hma) <| head_wp_add rfl rfl <|
      cg_ld_ar64 hap2_n hap2 (cg_focus_ar hma) <| head_wp_trunc rfl (by decide) <|
      head_wp_call (vs := (hp, ap.setWidth 32, ())) rfl <| hNext _ _ _ _ ⟨ha, vsa.arena,
        ArrSet ha (congAllArrs.filter (· ∉ [.arena])) vsa ⋆ R,
        cg_arenaOk_of_dense hsta.core.bounds har_len, cg_carve_ar_mp hma, ?_⟩
    let ncr := BitVec.ofNat 32 (arenaNextOff vsa.arena ha.arena_len.toNat (ap.setWidth 32).toNat)
    have hnxt_lt32 : arenaNextOff vsa.arena ha.arena_len.toNat ap.toNat < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hnxt_bnd.2 hsta.core.bounds.arena_len_le)
        (Nat.lt_trans hac (by decide))
    have hncr64_nat : (ncr.setWidth 64).toNat =
        arenaNextOff vsa.arena ha.arena_len.toNat ap.toNat := by
      dsimp only [ncr]; rw [cg_zext64, BitVec.toNat_ofNat, hap_w32, Nat.mod_eq_of_lt hnxt_lt32]
    refine head_wp_zext rfl (by decide) <| wp_join_group (ts := [.bool])
      (fun (_, ()) mj => ∃ hb vsb, hb.CfgEq h0 ∧ hb.arena_len = h0.arena_len ∧
        CgAttPres vsa vsb ∧ CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb ∧
        (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mj)
      (fun _ ⟨q, ()⟩ mj ⟨hb, vsb, hcb, halb, hpb, hstb, hmj⟩ =>
        head_wp_jump rfl rfl <| ihap (ncr.setWidth 64, (q, ())) mj
          (Nat.sub_lt_sub_left hap_lt0 (hncr64_nat.symm ▸
            Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hnxt_bnd.1))
          ⟨hb, vsb, hcb, halb, hncr64_nat.symm ▸ hal ▸ hnxt_bnd.2,
           hncr64_nat.symm ▸ hncr_ref.elim (fun he => Or.inl (he.trans (congrArg BitVec.toNat hal)))
             (fun hm => Or.inr (hsta.arena_refs ▸ hm)),
           ⟨hpb.1.trans hpa.1, hpb.2.trans hpa.2⟩, hstb, hmj⟩)
      fun _ hJatt2 => head_wp_or rfl rfl <| head_wp_and rfl rfl <| cg_jnz_eq (fun _ =>
        cg_jnz_uge (fun hsz_ge3 => ?_) (fun _ => head_wp_jump rfl rfl
          (hJatt2 (att_ok, ()) ma ⟨ha, vsa, hcfg, hal, ⟨rfl, rfl⟩, hsta, hma⟩)))
        (fun _ => head_wp_jump rfl rfl
          (hJatt2 (att_ok, ()) ma ⟨ha, vsa, hcfg, hal, ⟨rfl, rfl⟩, hsta, hma⟩))
    have hsz_eq : arenaClauseSize vsa.arena ap.toNat = sz.toNat := by
      unfold arenaClauseSize; rw [List.getElem?_eq_getElem hap2, Option.getD_some]
    have hbd_sz : ap.toNat + 3 + sz.toNat ≤ vsa.arena.length :=
      har_len.symm ▸ hsz_eq ▸
        Nat.le_trans hwf.2.2.1 (Nat.le_trans hnxt_bnd.2 hsta.core.bounds.arena_len_le)
    have hsz_lt31 : sz.toNat < 2 ^ 31 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
      (Nat.lt_of_le_of_lt hbd_sz (Nat.lt_trans har_lt (by decide)))
    refine wp_join_group (ts := [.bool, i32])
      (fun (_, _, ()) ms => (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ms)
      (fun _ ⟨sat, k2, ()⟩ ms hms => wp_join_group (ts := [.bool, i32])
        (fun (_, _, ()) mj => ∃ hb vsb, hb.CfgEq h0 ∧ hb.arena_len = h0.arena_len ∧
          CgAttPres vsa vsb ∧ CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb ∧
          (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mj)
        (fun _ ⟨att', _, ()⟩ mj ⟨hb, vsb, hcb, halb, hpb, hstb, hmj⟩ =>
          head_wp_jump rfl rfl (hJatt2 (att', ()) mj ⟨hb, vsb, hcb, halb, hpb, hstb, hmj⟩))
        fun _ hJatt3 => head_wp_jnz rfl
          (fun _ => cg_attach_mark_garb_wp hcfg hal hsta hap_mem hap0 hms
            fun hb vsb mj hcb halb hpb hstb hmj =>
              hJatt3 (att_ok, (k2, ())) mj ⟨hb, vsb, hcb, halb, hpb, hstb, hmj⟩)
          (fun _ => cg_attach_push_loop_wp hWatchPush hcfg hal hsta hap_mem hap_w32 hap32_lt
            hbd_sz har_lt hsz_ge3 hsz_lt31 hms fun att' k' hb vsb mj hcb halb hpb hstb hmj =>
              hJatt3 (att', (k', ())) mj ⟨hb, vsb, hcb, halb, hpb, hstb, hmj⟩))
      fun _ hJsat => cg_attach_sat_loop_wp hbd_sz har_lt hsz_lt31 hnl_le hma
        fun sat k m hm => hJsat (sat, (k, ())) m hm

/-! ## 2. `cg_flush_defrag_expr` and `cg_flush_defrag_wp` -/

@[expose] public noncomputable def cg_flush_defrag_expr {V : Ty → Type} {L : List Ty → Type}
    (h nlits pWvec pWstk : V i64) (k_after : Expr V L [i64]) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  .group (sig := [[i64]]) (fun Ji => .cons (fun pi =>
     .let_ ⟨.cmp .ult i64 .bool rfl, (.var pi.1, (.var nlits, ()))⟩ fun pc1 =>
     .jnz (.var pc1.1)
       (.let_ ⟨.shl i64, (.var pi.1, (.imm 1, ()))⟩ fun pw1 =>
        ld32 pWvec pw1.1 fun woff32 => .let_ ⟨.zext 32 64, (.var woff32, ())⟩ fun woff =>
        .let_ ⟨.shl i64, (.var pi.1, (.imm 1, ()))⟩ fun pw2 =>
        .let_ ⟨.add i64, (.var pw2.1, (.imm 1, ()))⟩ fun pw3 =>
        ld32 pWvec pw3.1 fun wsz32 => .let_ ⟨.zext 32 64, (.var wsz32, ())⟩ fun wsz =>
        .group (sig := [[]]) (fun _ => .cons (fun _ =>
           .let_ ⟨.add i64, (.var pi.1, (.imm 1, ()))⟩ fun pi1 => .jump Ji.1 (.var pi1.1, ()))
           .nil) fun Jocc =>
        .let_ ⟨.cmp .ugt i64 .bool rfl, (.var wsz.1, (.imm 0, ()))⟩ fun pc2 =>
        .jnz (.var pc2.1)
          (.let_ ⟨.add i64, (.var woff.1, (.var wsz.1, ()))⟩ fun wend =>
           .group (sig := [[i64, i64]]) (fun Jw => .cons (fun pw =>
             .let_ ⟨.cmp .ult i64 .bool rfl, (.var pw.1, (.var wend.1, ()))⟩ fun pwc =>
             .jnz (.var pwc.1)
               (ld32 pWstk pw.1 fun w0 =>
                .group (sig := [[i64, i64]]) (fun _ => .cons (fun pwif =>
                   .jump Jw.1 (.var pwif.1, (.var pwif.2.1, ()))) .nil) fun Jwif =>
                .let_ ⟨.and i32, (.var w0, (.imm 2147483648, ()))⟩ fun pm1 =>
                .let_ ⟨.cmp .ne i32 .bool rfl, (.var pm1.1, (.imm 0, ()))⟩ fun pm2 =>
                .jnz (.var pm2.1)
                  (.let_ ⟨.mul i64, (.var pw.2.1, (.imm 4, ()))⟩ fun pq1 =>
                   .let_ ⟨.add i64, (.var pWstk, (.var pq1.1, ()))⟩ fun pq2 =>
                   .store (t := i32) (.var w0) (.var pq2.1)
                     (.let_ ⟨.add i64, (.var pw.2.1, (.imm 1, ()))⟩ fun wq1 =>
                      .let_ ⟨.add i64, (.var pw.1, (.imm 1, ()))⟩ fun wp1 =>
                      .jump Jwif.1 (.var wp1.1, (.var wq1.1, ()))))
                  (.let_ ⟨.add i64, (.var pw.1, (.imm 2, ()))⟩ fun wp2 =>
                   .jump Jwif.1 (.var wp2.1, (.var pw.2.1, ()))))
               (.let_ ⟨.shl i64, (.var pi.1, (.imm 1, ()))⟩ fun q1 =>
                .let_ ⟨.add i64, (.var q1.1, (.imm 1, ()))⟩ fun q2 =>
                .let_ ⟨.mul i64, (.var q2.1, (.imm 4, ()))⟩ fun q3 =>
                .let_ ⟨.add i64, (.var pWvec, (.var q3.1, ()))⟩ fun q4 =>
                .let_ ⟨.sub i64, (.var pw.2.1, (.var woff.1, ()))⟩ fun q5 =>
                .let_ ⟨.trunc 64 32, (.var q5.1, ())⟩ fun q6 =>
                .store (t := i32) (.var q6.1) (.var q4.1)
                  (.group (sig := [[i64]]) (fun _ => .cons (fun _ => .jump Jocc.1 ()) .nil)
                   fun Jwu =>
                   .let_ ⟨.cmp .ult i64 .bool rfl, (.var pw.2.1, (.var wend.1, ()))⟩ fun qc =>
                   .jnz (.var qc.1)
                     (.let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun pu1 =>
                      .load i64 (.var pu1.1) fun wus =>
                      .let_ ⟨.sub i64, (.var wend.1, (.var pw.2.1, ()))⟩ fun pu2 =>
                      .let_ ⟨.add i64, (.var wus, (.var pu2.1, ()))⟩ fun pu3 =>
                      .let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun pu4 =>
                      .store (t := i64) (.var pu3.1) (.var pu4.1)
                        (.group (sig := [[i64]]) (fun Jf => .cons (fun pf =>
                           .let_ ⟨.cmp .ult i64 .bool rfl, (.var pf.1, (.var wend.1, ()))⟩
                           fun pfc => .jnz (.var pfc.1)
                             (.let_ ⟨.mul i64, (.var pf.1, (.imm 4, ()))⟩ fun pf1 =>
                              .let_ ⟨.add i64, (.var pWstk, (.var pf1.1, ()))⟩ fun pf2 =>
                              .store (t := i32) (.imm 4294967295) (.var pf2.1)
                                (.let_ ⟨.add i64, (.var pf.1, (.imm 1, ()))⟩ fun pf3 =>
                                 .jump Jf.1 (.var pf3.1, ())))
                             (.jump Jwu.1 (.var pf.1, ()))) .nil)
                         fun Jf => .jump Jf.1 (.var pw.2.1, ())))
                     (.jump Jwu.1 (.var pw.2.1, ()))))) .nil)
           fun Jw => .jump Jw.1 (.var woff.1, (.var woff.1, ())))
          (.jump Jocc.1 ()))
       (.group (sig := [[]]) (fun _ => .cons (fun _ => k_after) .nil) fun Jdf =>
        .let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun d1 =>
        .load i64 (.var d1.1) fun wu =>
        .let_ ⟨.mul i64, (.var wu, (.imm 2, ()))⟩ fun d2 =>
        .let_ ⟨.add i64, (.var h, (.imm 40, ()))⟩ fun d3 =>
        .load i64 (.var d3.1) fun wc =>
        .let_ ⟨.cmp .ugt i64 .bool rfl, (.var d2.1, (.var wc, ()))⟩ fun dc =>
        .jnz (.var dc.1)
          (.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (.var h, ())
            fun _ => .jump Jdf.1 ())
          (.jump Jdf.1 ())))
     .nil) fun Ji => .jump Ji.1 (.imm 0, ())

private def FlushMem (hp : BitVec 64) (hf : FullHdr) (wv wstk : List (BitVec 32))
    (rest : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hf.At hp) ⋆ (array (t := i32) hf.watch_vec wv ⋆ (array (t := i32) hf.watch_stk wstk ⋆ rest))

private theorem cg_fl_carve {hp : BitVec 64} {hf : FullHdr} {vsf : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (hf.At hp) ⋆ ArrSet hf congAllArrs vsf ⋆ R) m) :
    FlushMem hp hf vsf.watch_vec vsf.watch_stk
      (ArrSet hf (congAllArrs.filter (· ∉ [.watch_vec, .watch_stk])) vsf ⋆ R) m := by
  rw [cg_carve_flush, sep_assoc, sep_assoc, sep_assoc] at hm; exact hm

private theorem cg_flush_arrset_eq (hf : FullHdr) (vsf : ArrVals)
    (wus : BitVec 64) (idx : Nat) (v : BitVec 32) (wstk' : List (BitVec 32)) :
    ArrSet (hf.set_wusable wus) (congAllArrs.filter (· ∉ [.watch_vec, .watch_stk]))
      ((vsf.set .watch_vec (vsf.watch_vec.set idx v)).set .watch_stk wstk') =
    ArrSet hf (congAllArrs.filter (· ∉ [.watch_vec, .watch_stk])) vsf := by
  rw [ArrSet.congr_hdr (rfl : (hf.set_wusable wus).CfgEq hf)]
  exact ArrSet.congr_vals fun b hb => by
    have hf_b := of_decide_eq_true (List.mem_filter.mp hb).2
    exact (ArrVals.get_set_ne _ (fun e => hf_b (by subst e; decide)) _).trans
      (ArrVals.get_set_ne _ (fun e => hf_b (by subst e; decide)) _)

private theorem cg_fl_repack {hp : BitVec 64} {hf : FullHdr} {vsf : ArrVals} {R : Mem 64 → Prop}
    {wus : BitVec 64} {idx : Nat} {v : BitVec 32} {wstk' : List (BitVec 32)} {m : Mem 64}
    (hm : FlushMem hp (hf.set_wusable wus) (vsf.watch_vec.set idx v) wstk'
      (ArrSet hf (congAllArrs.filter (· ∉ [.watch_vec, .watch_stk])) vsf ⋆ R) m) :
    (Eq ((hf.set_wusable wus).At hp) ⋆ ArrSet (hf.set_wusable wus) congAllArrs
      ((vsf.set .watch_vec (vsf.watch_vec.set idx v)).set .watch_stk wstk') ⋆ R) m := by
  rw [cg_carve_flush, cg_flush_arrset_eq, sep_assoc, sep_assoc, sep_assoc]; exact hm

private theorem cg_defrag_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 hf : FullHdr} {vs0 vs5 vsf : ArrVals}
    {R : Mem 64 → Prop} {hp : BitVec 64} {mf : Mem 64} {k_after : E64}
    (hlm_f : vsf.lit_mark = vs5.lit_mark)
    (hstf : CongCoreState F0 F_cur congAllArrs h0 hf vs0 vsf)
    (hmf : (Eq (hf.At hp) ⋆ ArrSet hf congAllArrs vsf ⋆ R) mf)
    (hk_after : ∀ hd vsd md, CongCoreState F0 F_cur congAllArrs h0 hd vs0 vsd →
      vsd.lit_mark = vs5.lit_mark → (Eq (hd.At hp) ⋆ ArrSet hd congAllArrs vsd ⋆ R) md →
      wp Γ Q X k_after md) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k_after) .nil) fun Jdf =>
      cgLdHdr hp 464 fun wu => .let_ (Op.mk (.mul i64) (.var wu, .imm 2#64, ())) fun d2 =>
      cgLdHdr hp 40 fun wc => cgJnzCmp .ugt (.var d2.1) (.var wc)
        (.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (.var hp, ()) fun _ =>
          .jump Jdf.1 ()) (.jump Jdf.1 ())) mf := by
  refine wp_join_group (ts := [])
    (fun () md => ∃ hd vsd, vsd.lit_mark = vs5.lit_mark ∧
      CongCoreState F0 F_cur congAllArrs h0 hd vs0 vsd ∧
      (Eq (hd.At hp) ⋆ ArrSet hd congAllArrs vsd ⋆ R) md)
    (fun _ () md ⟨hd, vsd, hlmd, hstd, hmd⟩ => hk_after hd vsd md hstd hlmd hmd)
    fun _ hJdf => cg_ld_hdr (by decide) (FullHdr.slice_wusable hf) (cg_sr hmf) <|
      head_wp_mul rfl rfl <| cg_ld_hdr (by decide) (FullHdr.slice_wcap hf) (cg_sr hmf) <|
      cg_jnz_ugt (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJdf () mf ⟨hf, vsf, hlm_f, hstf, hmf⟩))
  refine head_wp_call rfl <| hDefrag _ _ _ _
    ⟨hf, vsf, ArrSet hf (congAllArrs.filter (· ∉ watchPushArrs)) vsf ⋆ R,
     cg_watchHdrBounds_of_denseHdr hstf.core.bounds,
     (fun _ ha => hstf.arr_lens _ (watchPushArrs_sub_all ha)),
     (cg_denseWatches_of_mode hstf.core.dense_nonzero hstf.core.witness.watches).layout,
     cg_carve_wp_mp hmf, fun wvec' wstk' wsort' wlen' md hwb' hlen_df hlay' _ hall hmd => ?_⟩
  let h' := defragHdr hf wlen'
  let vs' := cgOverlay watchPushArrs
    (((vsf.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') vsf
  exact head_wp_jump rfl rfl <| hJdf () md
    ⟨h', vs', (cgOverlay_not_mem (sub := watchPushArrs) (a := .lit_mark) (by decide)).trans hlm_f,
     cg_coreState_of_defrag hstf hwb' hlen_df hlay' hall, cg_repack_wp (rfl : h'.CfgEq hf) hmd⟩

private theorem cg_flush_compact_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h5 hf : FullHdr} {vs0 vs5 vsf : ArrVals}
    {R : Mem 64 → Prop} {hp li woff wsz : BitVec 64} {mf : Mem 64} {Jocc : Cont []}
    (hcfgf : hf.CfgEq h5) (hlm_f : vsf.lit_mark = vs5.lit_mark)
    (hstf : CongCoreState F0 F_cur congAllArrs h0 hf vs0 vsf)
    (hli_lt : li.toNat < 2 * hf.cur_vars.toNat) (hli_lt5 : li.toNat < 2 * h5.cur_vars.toNat)
    (hli1 : (li + 1#64).toNat = li.toNat + 1)
    (hli_wv1 : ((li <<< (1 : Nat)) + 1#64).toNat = 2 * li.toNat + 1)
    (hli_21 : 2 * li.toNat + 1 < vsf.watch_vec.length)
    (hws_len : vsf.watch_stk.length = hf.wcap.toNat)
    (hwoff_n : woff.toNat = watchOff vsf.watch_vec li.toNat)
    (hwsz_n : wsz.toNat = watchSize vsf.watch_vec li.toNat)
    (hdw_f : DenseWatchesInv F_cur hf.cur_vars.toNat hf.arena_len.toNat hf.wlen.toNat vsf.arena
      vsf.watch_vec vsf.watch_stk)
    (hm_fl : FlushMem hp hf vsf.watch_vec vsf.watch_stk
      (ArrSet hf (congAllArrs.filter (· ∉ [.watch_vec, .watch_stk])) vsf ⋆ R) mf)
    (hJocc : ∀ hf' vsf' mf', hf'.CfgEq h5 → (li + 1#64).toNat ≤ 2 * h5.cur_vars.toNat →
      vsf'.lit_mark = vs5.lit_mark → CongCoreState F0 F_cur congAllArrs h0 hf' vs0 vsf' →
      (Eq (hf'.At hp) ⋆ ArrSet hf' congAllArrs vsf' ⋆ R) mf' → Jocc () mf') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var woff, .var wsz, ())) fun wend =>
      .group (sig := [[i64, i64]]) (fun Jw => .cons (fun pw =>
        cgJnzCmp .ult (.var pw.1) (.var wend.1)
          (cgLd32 hf.watch_stk pw.1 fun w0 =>
           .group (sig := [[i64, i64]]) (fun _ => .cons (fun pwif =>
              .jump Jw.1 (.var pwif.1, (.var pwif.2.1, ()))) .nil) fun Jwif =>
           .let_ (Op.mk (.and i32) (.var w0, .imm 2147483648#32, ())) fun pm1 =>
           cgJnzCmp .ne (.var pm1.1) (.imm 0#32)
             (cgSt32 hf.watch_stk pw.2.1 (.var w0)
               (.let_ (Op.mk (.add i64) (.var pw.2.1, .imm 1#64, ())) fun wq1 =>
                .let_ (Op.mk (.add i64) (.var pw.1, .imm 1#64, ())) fun wp1 =>
                .jump Jwif.1 (.var wp1.1, (.var wq1.1, ()))))
             (.let_ (Op.mk (.add i64) (.var pw.1, .imm 2#64, ())) fun wp2 =>
              .jump Jwif.1 (.var wp2.1, (.var pw.2.1, ()))))
          (.let_ (Op.mk (.shl i64) (.var li, .imm 1#64, ())) fun q1 =>
           .let_ (Op.mk (.add i64) (.var q1.1, .imm 1#64, ())) fun q2 =>
           .let_ (Op.mk (.mul i64) (.var q2.1, .imm 4#64, ())) fun q3 =>
           .let_ (Op.mk (.add i64) (.var hf.watch_vec, .var q3.1, ())) fun q4 =>
           .let_ (Op.mk (.sub i64) (.var pw.2.1, .var woff, ())) fun q5 =>
           .let_ (Op.mk (.trunc 64 32) (.var q5.1, ())) fun q6 =>
           .store (t := i32) (.var q6.1) (.var q4.1)
             (.group (sig := [[i64]]) (fun _ => .cons (fun _ => .jump Jocc ()) .nil) fun Jwu =>
              cgJnzCmp .ult (.var pw.2.1) (.var wend.1)
                (cgLdHdr hp 464 fun wus =>
                 .let_ (Op.mk (.sub i64) (.var wend.1, .var pw.2.1, ())) fun pu2 =>
                 .let_ (Op.mk (.add i64) (.var wus, .var pu2.1, ())) fun pu3 =>
                 cgStHdr hp 464 (.var pu3.1)
                   (.group (sig := [[i64]]) (fun Jf => .cons (fun pf =>
                      cgJnzCmp .ult (.var pf.1) (.var wend.1)
                        (cgSt32 hf.watch_stk pf.1 (.imm 4294967295#32)
                          (.let_ (Op.mk (.add i64) (.var pf.1, .imm 1#64, ())) fun pf3 =>
                           .jump Jf.1 (.var pf3.1, ())))
                        (.jump Jwu.1 (.var pf.1, ()))) .nil)
                    fun Jf => .jump Jf.1 (.var pw.2.1, ())))
                (.jump Jwu.1 (.var pw.2.1, ()))))) .nil)
      fun Jw => .jump Jw.1 (.var woff, (.var woff, ()))) mf := by
  have hwc_lt : hf.wcap.toNat < 2 ^ 64 := Nat.lt_trans hstf.core.bounds.wcap_lt (by decide)
  have hbd_f : woff.toNat + wsz.toNat ≤ hf.wcap.toNat :=
    hwoff_n.symm ▸ hwsz_n.symm ▸ Nat.le_trans (hdw_f.layout.bounds li.toNat hli_lt)
      hstf.core.bounds.wlen_le
  let wend := woff + wsz
  have hwend_n : wend.toNat = woff.toNat + wsz.toNat :=
    cg_add64 (Nat.lt_of_le_of_lt hbd_f hwc_lt)
  have hwend_cap : wend.toNat ≤ hf.wcap.toNat := hwend_n.symm ▸ hbd_f
  let rest := ArrSet hf (congAllArrs.filter (· ∉ [.watch_vec, .watch_stk])) vsf ⋆ R
  let FlushInv (wp wq : BitVec 64) (mw : Mem 64) : Prop :=
    ∃ wstk1 : List (BitVec 32), woff.toNat ≤ wq.toNat ∧ wq.toNat ≤ wp.toNat ∧
      wp.toNat ≤ wend.toNat ∧ wstk1.length = hf.wcap.toNat ∧
      (∀ idx, idx < woff.toNat ∨ wp.toNat ≤ idx → wstk1[idx]? = vsf.watch_stk[idx]?) ∧
      DenseWatchSliceOk F_cur hf.cur_vars.toNat hf.arena_len.toNat vsf.arena vsf.watch_stk
        li.toNat wp.toNat (wend.toNat - wp.toNat) ∧
      DenseWatchSliceOk F_cur hf.cur_vars.toNat hf.arena_len.toNat vsf.arena wstk1
        li.toNat woff.toNat (wq.toNat - woff.toNat) ∧
      FlushMem hp hf vsf.watch_vec wstk1 rest mw
  refine head_wp_add rfl rfl <| wp_loop_inv (ts := [i64, i64])
    (Inv := fun (wp, wq, ()) mw => FlushInv wp wq mw)
    (μ := fun (wp, _, ()) _ => wend.toNat - wp.toNat)
    (fun _ hJw => head_wp_jump rfl rfl <| hJw (woff, (woff, ())) mf
      ⟨vsf.watch_stk, Nat.le_refl _, Nat.le_refl _, hwend_n.symm ▸ Nat.le_add_right _ _, hws_len,
       fun _ _ => rfl,
       by rw [hwend_n, Nat.add_sub_cancel_left, hwoff_n, hwsz_n]
          exact hdw_f.slices li.toNat hli_lt,
       by rw [Nat.sub_self]; exact .empty, hm_fl⟩)
    fun _ ⟨wp, wq, ()⟩ mw ⟨wstk1, hwq_lo, hwq_wp, hwp_end, hwl1, hkeep1, hsl_rem, hsl_pre, hmw⟩
      ihw => ?_
  refine cg_jnz_ult (fun hwp_lt => ?_) (fun hwp_ge => ?_)
  · have hwp_arr : wp.toNat < wstk1.length := hwl1.symm ▸ Nat.lt_of_lt_of_le hwp_lt hwend_cap
    have hwq_arr : wq.toNat < wstk1.length := hwl1.symm ▸
      Nat.lt_of_le_of_lt hwq_wp (Nat.lt_of_lt_of_le hwp_lt hwend_cap)
    have hwp1 := cg_add1_64 (Nat.lt_of_lt_of_le hwp_lt hwend_cap) hwc_lt
    refine cg_ld_ar64 rfl hwp_arr (cg_rot3 hmw) <| wp_join_group (ts := [i64, i64])
      (fun (wp', wq', ()) mw' => wp.toNat < wp'.toNat ∧ FlushInv wp' wq' mw')
      (fun _ ⟨wp', wq', ()⟩ mw' ⟨hlt_m, hfl⟩ => head_wp_jump rfl rfl <|
        ihw (wp', (wq', ())) mw' (Nat.sub_lt_sub_left hwp_lt hlt_m) hfl)
      fun _ hJwif => head_wp_and rfl rfl <| cg_jnz_ne (fun hw0_nz => ?_) (fun hw0_z => ?_)
    · have hwq1 := cg_add1_64
        (Nat.lt_of_le_of_lt hwq_wp (Nat.lt_of_lt_of_le hwp_lt hwend_cap)) hwc_lt
      have hstep := fs_flush_bin_step hwl1 (hwoff_n ▸ hwq_lo) hwq_wp hwp_lt hwend_cap
        (hwoff_n ▸ hkeep1) hsl_rem (hwoff_n ▸ hsl_pre) (List.getElem?_eq_getElem hwp_arr) hw0_nz
      refine cg_st_ar64 rfl hwq_arr (cg_rot3 hmw) fun m1 hm1 =>
        head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hJwif (wp + 1#64, (wq + 1#64, ())) m1
            ⟨hwp1.symm ▸ Nat.lt_succ_self _, _, hwq1.symm ▸ Nat.le_trans hwq_lo (Nat.le_succ _),
             hwq1.symm ▸ hwp1.symm ▸ Nat.succ_le_succ hwq_wp, hwp1.symm ▸ Nat.succ_le_of_lt hwp_lt,
             hstep.1, hwp1.symm ▸ hwoff_n ▸ hstep.2.1, hwp1.symm ▸ hstep.2.2.1,
             hwq1.symm ▸ hwoff_n ▸ hstep.2.2.2, sep_mono_r (fun _ => cg_rot2) (cg_rot2 hm1)⟩
    · have hw0_s : vsf.watch_stk[wp.toNat]? = some (wstk1[wp.toNat]'hwp_arr) := by
        rw [← List.getElem?_eq_getElem hwp_arr]
        exact (hkeep1 wp.toNat (Or.inr (Nat.le_refl _))).symm
      obtain ⟨w0', hw0', hpop_c⟩ := cg_slice_pop_step (dm := hf.dense_mode)
        (by rw [ite_eq_right (fun he => absurd he hstf.core.dense_nonzero)]; exact hsl_rem)
        (Nat.sub_pos_of_lt hwp_lt)
      rw [hw0_s] at hw0'; cases hw0'
      rcases hpop_c with ⟨hmsb, _⟩ | ⟨_, h2rem, _, _, _, hrest⟩
      · exact absurd hw0_z hmsb
      · rw [ite_eq_right (fun he => absurd he hstf.core.dense_nonzero)] at hrest
        have hwp2_le : wp.toNat + 2 ≤ wend.toNat :=
          Nat.add_comm 2 wp.toNat ▸ Nat.add_le_of_le_sub hwp_end h2rem
        have hwp2 := cg_add2_64 (Nat.le_trans hwp2_le hwend_cap) hwc_lt
        have hrest' : DenseWatchSliceOk F_cur hf.cur_vars.toNat hf.arena_len.toNat vsf.arena
            vsf.watch_stk li.toNat (wp + 2#64).toNat (wend.toNat - (wp + 2#64).toNat) := by
          rw [hwp2, ← Nat.sub_sub]; exact hrest
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJwif (wp + 2#64, (wq, ())) mw
          ⟨hwp2.symm ▸ Nat.lt_add_of_pos_right (by decide : 0 < 2), wstk1, hwq_lo,
           hwp2.symm ▸ Nat.le_trans hwq_wp (Nat.le_add_right _ 2), hwp2.symm ▸ hwp2_le, hwl1,
           fun idx hidx => hkeep1 idx (hidx.imp id fun h =>
             Nat.le_trans (Nat.le_add_right _ 2) (hwp2 ▸ h)), hrest', hsl_pre, hmw⟩
  · have hwp_eq : wp.toNat = wend.toNat := Nat.le_antisymm hwp_end hwp_ge
    let new_sz : Nat := wq.toNat - woff.toNat
    have hnsz_le : new_sz ≤ watchSize vsf.watch_vec li.toNat := by
      rw [← hwsz_n]
      exact Nat.sub_le_of_le_add
        (by rw [Nat.add_comm, ← hwend_n]; exact Nat.le_trans hwq_wp hwp_end)
    have hq5_eq : (wq - woff).setWidth 32 = BitVec.ofNat 32 new_sz := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hwq_lo),
        BitVec.toNat_ofNat])
    refine head_wp_shl_imm (c := 1) rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_sub rfl rfl <|
      head_wp_trunc rfl (by decide) <| wp_store_array (t := i32) (by decide)
        (show hf.watch_vec + ((li <<< (1 : Nat)) + 1#64) * 4#64 =
            hf.watch_vec + BitVec.ofNat 64 (i32.bytes * (2 * li.toNat + 1)) by
          rw [cg_mul4_eq, hli_wv1]) hli_21 (cg_rot2 hmw) fun m_wv hm_wv' => ?_
    have hm_wv : FlushMem hp hf (vsf.watch_vec.set (2 * li.toNat + 1) (BitVec.ofNat 32 new_sz))
        wstk1 rest m_wv := hq5_eq ▸ cg_rot2 hm_wv'
    refine wp_join_group (ts := [i64])
      (fun _ mf' => ∃ hf' vsf', hf'.CfgEq h5 ∧ (li + 1#64).toNat ≤ 2 * h5.cur_vars.toNat ∧
        CongCoreState F0 F_cur congAllArrs h0 hf' vs0 vsf' ∧ vsf'.lit_mark = vs5.lit_mark ∧
        (Eq (hf'.At hp) ⋆ ArrSet hf' congAllArrs vsf' ⋆ R) mf')
      (fun _ _ mf' ⟨hf', vsf', hcfg', hli', hst', hlm', hmf'⟩ =>
        head_wp_jump rfl rfl (hJocc hf' vsf' mf' hcfg' hli' hlm' hst' hmf'))
      fun _ hJwu => cg_jnz_ult (fun hq_lt => ?_) (fun hq_ge => ?_)
    · refine cg_ld_hdr (by decide) (FullHdr.slice_wusable hf) hm_wv <| head_wp_sub rfl rfl <|
        head_wp_add rfl rfl <| cg_st_hdr (by decide) (FullHdr.slice_wusable hf)
          (FullHdr.set_wusable_toBytes hf _) hm_wv fun m_wu hm_wu => ?_
      refine wp_loop_inv (ts := [i64])
        (fun (wq2, ()) mw2 => ∃ wstk2 : List (BitVec 32), wq.toNat ≤ wq2.toNat ∧
          wq2.toNat ≤ wend.toNat ∧ wstk2.length = hf.wcap.toNat ∧
          (∀ idx, idx < wq.toNat ∨ wend.toNat ≤ idx → wstk2[idx]? = wstk1[idx]?) ∧
          FlushMem hp (hf.set_wusable (hf.wusable + (wend - wq)))
            (vsf.watch_vec.set (2 * li.toNat + 1) (BitVec.ofNat 32 new_sz)) wstk2 rest mw2)
        (fun (wq2, ()) _ => wend.toNat - wq2.toNat)
        (fun _ hJf => head_wp_jump rfl rfl <| hJf (wq, ()) m_wu
          ⟨wstk1, Nat.le_refl _, Nat.le_of_lt hq_lt, hwl1, fun _ _ => rfl, hm_wu⟩)
        fun _ ⟨wq2, ()⟩ mw2 ⟨wstk2, hq2_lo, _, hwl2, hkeep2, hmw2⟩ ihf => ?_
      refine cg_jnz_ult (fun hq2_lt0 => ?_) (fun _ => ?_)
      · have hq2_lt : wq2.toNat < wend.toNat := hq2_lt0
        have hq2_arr : wq2.toNat < wstk2.length := hwl2.symm ▸ Nat.lt_of_lt_of_le hq2_lt hwend_cap
        have hq21 := cg_add1_64 (Nat.lt_of_lt_of_le hq2_lt hwend_cap) hwc_lt
        refine cg_st_ar64 rfl hq2_arr (cg_rot3 hmw2) fun m3 hm3 =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ihf (wq2 + 1#64, ()) m3
            (by dsimp only; rw [hq21]; exact Nat.sub_lt_sub_left hq2_lt (Nat.lt_succ_self _))
            ⟨wstk2.set wq2.toNat 4294967295#32, hq21.symm ▸ Nat.le_trans hq2_lo (Nat.le_succ _),
             hq21.symm ▸ Nat.succ_le_of_lt hq2_lt, List.length_set.trans hwl2,
             fun idx hidx => (List.getElem?_set_ne (hidx.elim
               (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h hq2_lo))
               (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le hq2_lt h)))).trans (hkeep2 idx hidx),
             sep_mono_r (fun _ => cg_rot2) (cg_rot2 hm3)⟩
      · have hsl2 := Dense.denseWatchSliceOk_relocate
          (fun idx hidx => hkeep2 (woff.toNat + idx) (Or.inl (Nat.add_lt_of_lt_sub' hidx))) hsl_pre
        have hst' := cg_coreState_shrink_slice hstf hli_lt hnsz_le hwl2
          (hf.wusable + (wend - wq))
          (fun idx hidx => by
            rw [← hwoff_n, ← hwsz_n, ← hwend_n] at hidx
            exact (hkeep2 idx (hidx.imp (fun h => Nat.lt_of_lt_of_le h hwq_lo) id)).trans
              (hkeep1 idx (hidx.imp id (fun h => hwp_eq.symm ▸ h))))
          (hwoff_n ▸ hsl2)
        exact head_wp_jump rfl rfl <| hJwu (wq2, ()) mw2
          ⟨hf.set_wusable (hf.wusable + (wend - wq)), _, hcfgf,
           hli1.symm ▸ Nat.succ_le_of_lt hli_lt5, hst', hlm_f, cg_fl_repack hmw2⟩
    · have hst' := cg_coreState_shrink_slice hstf hli_lt hnsz_le hwl1 hf.wusable
        (fun idx hidx => by
          rw [← hwoff_n, ← hwsz_n, ← hwend_n] at hidx
          exact hkeep1 idx (hidx.imp id (fun h => hwp_eq.symm ▸ h)))
        (hwoff_n ▸ hsl_pre)
      exact head_wp_jump rfl rfl <| hJwu (wq, ()) m_wv
        ⟨hf.set_wusable hf.wusable, _, hcfgf, hli1.symm ▸ Nat.succ_le_of_lt hli_lt5, hst', hlm_f,
         cg_fl_repack (wus := hf.wusable) hm_wv⟩

public theorem cg_flush_defrag_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h5 : FullHdr} {vs0 vs5 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m5 : Mem 64}
    {hp : BitVec 64} {nlits : Val i64} {k_after : Expr Val Cont [i64]}
    (hnlits : nlits.toNat = 2 * h5.cur_vars.toNat)
    (hst5 : CongCoreState F0 F_cur congAllArrs h0 h5 vs0 vs5)
    (hm5 : (Eq (h5.At hp) ⋆ ArrSet h5 congAllArrs vs5 ⋆ R) m5)
    (hk_after : ∀ hd vsd md,
      CongCoreState F0 F_cur congAllArrs h0 hd vs0 vsd → vsd.lit_mark = vs5.lit_mark →
      (Eq (hd.At hp) ⋆ ArrSet hd congAllArrs vsd ⋆ R) md →
      wp Γ Q X k_after md) :
    wp Γ Q X (cg_flush_defrag_expr hp nlits h5.watch_vec h5.watch_stk k_after) m5 := by
  unfold cg_flush_defrag_expr
  refine wp_loop_inv (ts := [i64])
    (Inv := fun (li, ()) mf => ∃ hf vsf, hf.CfgEq h5 ∧ li.toNat ≤ 2 * h5.cur_vars.toNat ∧
      vsf.lit_mark = vs5.lit_mark ∧ CongCoreState F0 F_cur congAllArrs h0 hf vs0 vsf ∧
      (Eq (hf.At hp) ⋆ ArrSet hf congAllArrs vsf ⋆ R) mf)
    (μ := fun (li, ()) _ => 2 * h5.cur_vars.toNat - li.toNat)
    (fun _ hJfl => head_wp_jump rfl rfl
      (hJfl (0#64, ()) m5 ⟨h5, vs5, rfl, Nat.zero_le _, rfl, hst5, hm5⟩))
    fun _ ⟨li, ()⟩ mf ⟨hf, vsf, hcfgf, _, hlm_f, hstf, hmf⟩ ihfl => ?_
  have hwv_e : h5.watch_vec = hf.watch_vec := congrArg FullHdrCfg.watch_vec hcfgf
  have hws_e : h5.watch_stk = hf.watch_stk := congrArg FullHdrCfg.watch_stk hcfgf
  have hcv_f : hf.cur_vars = h5.cur_vars := hstf.hdr.cur_vars.trans hst5.hdr.cur_vars.symm
  rw [hwv_e, hws_e]
  refine cg_jnz_ult (fun hli_nl => ?_)
    (fun _ => cg_defrag_tail_wp hDefrag hlm_f hstf hmf hk_after)
  have hli_lt5 : li.toNat < 2 * h5.cur_vars.toNat := hnlits ▸ hli_nl
  have hli_lt : li.toNat < 2 * hf.cur_vars.toNat := hcv_f.symm ▸ hli_lt5
  have h4mv : 4 * hf.max_vars.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hstf.core.bounds.max_vars_lt (by decide : 0 < 4))
      (by decide)
  have hwv_len : vsf.watch_vec.length = 4 * hf.max_vars.toNat :=
    hstf.arr_lens .watch_vec (by decide)
  have hws_len : vsf.watch_stk.length = hf.wcap.toNat := hstf.arr_lens .watch_stk (by decide)
  have hli_21_mv := cg_2l1_lt hli_lt hstf.core.bounds.cur_vars_le
  have hli_2_mv := Nat.lt_trans (Nat.lt_succ_self _) hli_21_mv
  have hli_2_len : 2 * li.toNat < vsf.watch_vec.length := hwv_len.symm ▸ hli_2_mv
  have hli_21_len : 2 * li.toNat + 1 < vsf.watch_vec.length := hwv_len.symm ▸ hli_21_mv
  have hli1 := cg_add1_64 (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    hli_2_mv) h4mv
  have hli_wv0 := cg_shl1_64 (Nat.lt_trans hli_2_mv h4mv)
  have hli_wv1 : ((li <<< (1 : Nat)) + 1#64).toNat = 2 * li.toNat + 1 := by
    rw [cg_add64 (by rw [hli_wv0]; exact Nat.lt_trans hli_21_mv h4mv), hli_wv0]; rfl
  have hm_fl := cg_fl_carve hmf
  refine head_wp_shl_imm (c := 1) rfl (by decide) <|
    cg_ld_ar64 hli_wv0 hli_2_len (cg_rot2 hm_fl) <| head_wp_zext rfl (by decide) <|
    head_wp_shl_imm (c := 1) rfl (by decide) <| head_wp_add rfl rfl <|
    cg_ld_ar64 hli_wv1 hli_21_len (cg_rot2 hm_fl) <| head_wp_zext rfl (by decide) ?_
  have hdw_f := cg_denseWatches_of_mode hstf.core.dense_nonzero hstf.core.witness.watches
  have hwoff_n : ((vsf.watch_vec[2 * li.toNat]'hli_2_len).setWidth 64).toNat =
      watchOff vsf.watch_vec li.toNat := by
    unfold watchOff; rw [cg_zext64, List.getElem?_eq_getElem hli_2_len, Option.getD_some]
  have hwsz_n : ((vsf.watch_vec[2 * li.toNat + 1]'hli_21_len).setWidth 64).toNat =
      watchSize vsf.watch_vec li.toNat := by
    unfold watchSize; rw [cg_zext64, List.getElem?_eq_getElem hli_21_len, Option.getD_some]
  refine wp_join_group (ts := [])
    (fun () mf' => ∃ hf' vsf', hf'.CfgEq h5 ∧ (li + 1#64).toNat ≤ 2 * h5.cur_vars.toNat ∧
      vsf'.lit_mark = vs5.lit_mark ∧ CongCoreState F0 F_cur congAllArrs h0 hf' vs0 vsf' ∧
      (Eq (hf'.At hp) ⋆ ArrSet hf' congAllArrs vsf' ⋆ R) mf')
    (fun _ () mf' ⟨hf', vsf', hcfg', hli', hlm', hst', hmf'⟩ =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ihfl (li + 1#64, ()) mf'
          (by dsimp only; rw [hli1]; exact Nat.sub_lt_sub_left hli_lt5 (Nat.lt_succ_self _))
          ⟨hf', vsf', hcfg', hli', hlm', hst', hmf'⟩)
    fun _ hJocc => cg_jnz_ugt
      (fun _ => cg_flush_compact_wp hcfgf hlm_f hstf hli_lt hli_lt5 hli1 hli_wv1 hli_21_len
        hws_len hwoff_n hwsz_n hdw_f hm_fl fun hf' vsf' mf' hcfg' hli' hlm' hst' hmf' =>
          hJocc () mf' ⟨hf', vsf', hcfg', hli', hlm', hst', hmf'⟩)
      (fun _ => head_wp_jump rfl rfl <| hJocc () mf
        ⟨hf, vsf, hcfgf, hli1.symm ▸ Nat.succ_le_of_lt hli_lt5, hlm_f, hstf, hmf⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
