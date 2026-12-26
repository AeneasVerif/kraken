/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Head-Rule WP Soundness Proof for `kissat_move_redundant_pass2`
(`Proofs.Collect.kissat_move_redundant_pass2`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open LeanQbe.T LeanQbe.T.FC FC.Head Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect LeanQbe.T.Examples.Kissat.Src.Collect

/-! ## 1. Pure Predicates & `FC.Head` Micro-Kit -/

private def P2Blk (buf ar : List (BitVec 32)) (mid rlen rpos : Nat) : Prop :=
  ∀ r, RefInChain ar mid (mid + rpos) r →
    let sz0 := (ar[r + 2]?.getD 0#32).toNat
    (ar[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧ ar[r + 1]? = some 2#32 ∧
    ∃ rp, RefInChain buf 0 rlen rp ∧ r = mid + rp ∧
      ar[r]? = some (buf[rp]?.getD 0#32 &&& ~~~0x00200000#32) ∧
      (buf[rp + 2]?.getD 0#32).toNat = sz0 ∧
      ∀ j < sz0, ar[r + 3 + j]? = buf[rp + 3 + j]?

private def P2Rsn (buf rsnsIn rsns : List (BitVec 32)) (cv mid rlen rpos : Nat) : Prop :=
  ∀ v < cv,
    ((∀ rp, rp < rpos → RefInChain buf 0 rlen rp →
        (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
        buf[rp + 1]?.getD 0#32 ≠ BitVec.ofNat 32 v) → rsns[v]? = rsnsIn[v]?) ∧
    (∀ rp, rp < rpos → RefInChain buf 0 rlen rp →
      (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
      buf[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v →
      (∀ rp2, rp2 < rpos → RefInChain buf 0 rlen rp2 →
        (buf[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
        buf[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp) →
      rsns[v]? = some (BitVec.ofNat 32 (mid + rp)))

private def P2RsnUpd (hdr : BitVec 32) (buf rsnsL rsns' : List (BitVec 32))
    (cv mid rpos : Nat) : Prop :=
  ((hdr &&& 0x00200000#32) ≠ 0#32 →
    let v := buf[rpos + 1]?.getD 0#32
    (v.toNat < cv → rsns' = rsnsL.set v.toNat (BitVec.ofNat 32 (mid + rpos))) ∧
    (¬ v.toNat < cv → rsns' = rsnsL)) ∧
  ((hdr &&& 0x00200000#32) = 0#32 → rsns' = rsnsL)

private def P2Mem (hp bufPtr : BitVec 64) (h : FullHdr)
    (ar rsns buf : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.reason rsns ⋆
    array (t := i32) bufPtr buf ⋆ R

private def Pass2Inv (h : FullHdr) (arIn buf rsnsIn : List (BitVec 32))
    (hp bufPtr : BitVec 64) (mid rlen dst : Nat) (R : Mem 64 → Prop)
    (rpos : Nat) (mL : Mem 64) : Prop :=
  ∃ arL rsnsL : List (BitVec 32),
    rpos ≤ rlen ∧ arL.length = dst ∧ rsnsL.length = rsnsIn.length ∧
    (rpos = rlen ∨ RefInChain buf 0 rlen rpos) ∧
    (∀ i < mid, arL[i]? = arIn[i]?) ∧ MoveRangeChain arL mid (mid + rpos) rpos ∧
    P2Blk buf arL mid rlen rpos ∧ P2Rsn buf rsnsIn rsnsL h.cur_vars.toNat mid rlen rpos ∧
    P2Mem hp bufPtr h arL rsnsL buf R mL

section Kit
private theorem p2_lt64 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem p2_lt32 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 32 :=
  Nat.lt_trans h (by decide)
private theorem p2_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem p2_add_c {a : BitVec 64} {c : Nat} (hc : c < 2 ^ 64) (h : a.toNat + c < 2 ^ 64) :
    (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  have hcm : (BitVec.ofNat 64 c).toNat = c := Common.bv64_ofNat_toNat hc
  rw [p2_add_toNat (hcm.symm ▸ h), hcm]
private theorem p2_zext64 {x : BitVec 32} : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem p2_sw32 {x : BitVec 64} {n : Nat} (hn : x.toNat = n) (h : n < 2 ^ 32) :
    x.setWidth 32 = BitVec.ofNat 32 n := by
  subst hn
  exact BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Common.bv32_ofNat_toNat h])
private theorem p2_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) := by
  subst hn; congr 1
  exact BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])
private theorem p2_getD {xs : List (BitVec 32)} {i : Nat} (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD 0#32 := by rw [List.getElem?_eq_getElem hi, Option.getD_some]

variable {A A' B B' C R : Mem 64 → Prop} {m : Mem 64} {G : Prop} {P : Mem 64 → Prop}
private theorem sep_ar (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [← sep_assoc]; exact h
private theorem sep_al (h : (A ⋆ (B ⋆ C)) m) : ((A ⋆ B) ⋆ C) m := by rw [sep_assoc]; exact h
private theorem ex_l (h : ∃ R, ((A ⋆ B) ⋆ R) m) : ∃ R, (A ⋆ R) m :=
  let ⟨R, h⟩ := h; ⟨B ⋆ R, sep_ar h⟩
private theorem ex_r (h : ∃ R, ((A ⋆ B) ⋆ R) m) : ∃ R, (B ⋆ R) m :=
  let ⟨R, h⟩ := h; ⟨A ⋆ R, sep_ar (sep_comm A B ▸ h)⟩
private theorem sep_l_u (f : ∀ {R}, (A ⋆ R) m → (∀ m', (A' ⋆ R) m' → P m') → G)
    (h : ((A ⋆ B) ⋆ R) m) (hk : ∀ m', ((A' ⋆ B) ⋆ R) m' → P m') : G :=
  f (sep_ar h) fun m' hm' => hk m' (sep_al hm')
private theorem sep_r_u (f : ∀ {R}, (B ⋆ R) m → (∀ m', (B' ⋆ R) m' → P m') → G)
    (h : ((A ⋆ B) ⋆ R) m) (hk : ∀ m', ((A ⋆ B') ⋆ R) m' → P m') : G :=
  f (sep_ar (sep_comm A B ▸ h)) fun m' hm' => hk m' (sep_comm B' A ▸ sep_al hm')

variable {Γ : Env} {Q : Post []} {X : XPost} {hp bufPtr : BitVec 64} {h h' : FullHdr}
  {ar rsns buf : List (BitVec 32)}
private theorem p2_jnz_ult {x y : BitVec 64} {e₁ e₂ : Expr Val Cont []}
    (ht : x.toNat < y.toNat → wp Γ Q X e₁ m) (hf : y.toNat ≤ x.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var x, .var y, ())) fun b =>
      .jnz (.var b.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => ht (by unfold BitVec.ult at h; exact of_decide_eq_true h))
    (fun h => hf (by unfold BitVec.ult at h; exact Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem p2_jnz_ne {x c : BitVec 32} {e₁ e₂ : Expr Val Cont []}
    (ht : x ≠ c → wp Γ Q X e₁ m) (hf : x = c → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var x, .imm c, ())) fun b =>
      .jnz (.var b.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun h => ht (bne_iff_ne.mp h)) (fun h => hf (bne_eq_false_iff_eq.mp h))

private theorem p2_ld_h {off : Nat} {val : BitVec 64} {k : BitVec 64 → Expr Val Cont []}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : P2Mem hp bufPtr h ar rsns buf R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := by
  rcases ex_l (ex_l (ex_l ⟨R, hm⟩)) with ⟨R', hm'⟩
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R') m := hm'
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem p2_ld_h3 {o0 o1 o2 : Nat} {v0 v1 v2 : BitVec 64}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont []}
    (ho0 : o0 + 8 ≤ 1152) (hs0 : (h.toBytes.drop o0).take 8 = Int.toBytes 8 v0.toInt)
    (ho1 : o1 + 8 ≤ 1152) (hs1 : (h.toBytes.drop o1).take 8 = Int.toBytes 8 v1.toInt)
    (ho2 : o2 + 8 ≤ 1152) (hs2 : (h.toBytes.drop o2).take 8 = Int.toBytes 8 v2.toInt)
    (hm : P2Mem hp bufPtr h ar rsns buf R m) (hk : wp Γ Q X (k v0 v1 v2) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 o0), ())) fun p0 =>
      .load i64 (.var p0.1) fun x0 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 o1), ())) fun p1 =>
      .load i64 (.var p1.1) fun x1 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 o2), ())) fun p2 =>
      .load i64 (.var p2.1) fun x2 => k x0 x1 x2) m :=
  p2_ld_h ho0 hs0 hm <| p2_ld_h ho1 hs1 hm <| p2_ld_h ho2 hs2 hm hk

private theorem p2_st_h {off : Nat} {v0 val : BitVec 64} {k : Expr Val Cont []}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 val.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : P2Mem hp bufPtr h ar rsns buf R m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) bufPtr buf ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) (.var val) (.var p.1) k) m := by
  refine sep_l_u (sep_l_u (sep_l_u (fun hm' hk' => ?_))) hm hk
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ _) m := hm'; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm'' => hk' m' ?_
  show (bytes hp h'.toBytes ⋆ _) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm''

private theorem p2_ld_buf {idx : BitVec 64} {n : Nat} {k : BitVec 32 → Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < buf.length) (hm : P2Mem hp bufPtr h ar rsns buf R m)
    (hk : wp Γ Q X (k (buf[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var bufPtr, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  Exists.elim (ex_r ⟨R, hm⟩) fun _ h1 => head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (p2_addr4 hn) hlt h1 hk

private theorem p2_st_ar {idx : BitVec 64} {v : Arg Val i32} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont []} (hv : v.val = val) (hn : idx.toNat = n) (hlt : n < ar.length)
    (hm : P2Mem hp bufPtr h ar rsns buf R m)
    (hk : ∀ m', P2Mem hp bufPtr h (ar.set n val) rsns buf R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.arena, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m := by
  subst hv
  exact sep_l_u (sep_l_u (sep_r_u (fun h1 k1 =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wp_store_array (t := i32) (by decide) (p2_addr4 hn) hlt h1 k1))) hm hk

private theorem p2_st_rsn {idx v64 : BitVec 64} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont []} (hv : v64.setWidth 32 = val) (hn : idx.toNat = n)
    (hlt : n < rsns.length) (hm : P2Mem hp bufPtr h ar rsns buf R m)
    (hk : ∀ m', P2Mem hp bufPtr h ar (rsns.set n val) buf R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.reason, .var o.1, ())) fun p =>
      .let_ (Op.mk (.trunc 64 32) (.var v64, ())) fun v =>
      .store (t := i32) (.var v.1) (.var p.1) k) m := by
  subst hv
  exact sep_l_u (sep_r_u (fun h1 k1 =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
      wp_store_array (t := i32) (by decide) (p2_addr4 hn) hlt h1 k1)) hm hk

private theorem p2_copy_word {od rpos k : BitVec 64} {n_od n_rp : Nat} {kc : Expr Val Cont []}
    (hod : (od + k).toNat = n_od) (hrp : (rpos + k).toNat = n_rp)
    (h1 : n_od < ar.length) (h2 : n_rp < buf.length) (hm : P2Mem hp bufPtr h ar rsns buf R m)
    (hk : ∀ m', P2Mem hp bufPtr h (ar.set n_od (buf[n_rp]'h2)) rsns buf R m' → wp Γ Q X kc m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var od, .var k, ())) fun ok =>
      .let_ (Op.mk (.mul i64) (.var ok.1, .imm 4#64, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (.var h.arena, .var o1.1, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var rpos, .var k, ())) fun rk =>
      .let_ (Op.mk (.mul i64) (.var rk.1, .imm 4#64, ())) fun o2 =>
      .let_ (Op.mk (.add i64) (.var bufPtr, .var o2.1, ())) fun p2 =>
      .load i32 (.var p2.1) fun v => .store (t := i32) (.var v) (.var p1.1) kc) m :=
  head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
    Exists.elim (ex_r ⟨R, hm⟩) fun _ hb => head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wp_load_array (t := i32) (by decide) (p2_addr4 hrp) h2 hb <|
      sep_l_u (sep_l_u (sep_r_u (fun ha ka =>
        wp_store_array (t := i32) (by decide) (p2_addr4 hod) h1 ha ka))) hm hk

private theorem p2_st_ar_clr {idx : BitVec 64} {hdr mask : BitVec 32} {n : Nat}
    {k : Expr Val Cont []} (hn : idx.toNat = n) (hlt : n < ar.length)
    (hm : P2Mem hp bufPtr h ar rsns buf R m)
    (hk : ∀ m', P2Mem hp bufPtr h (ar.set n (hdr &&& ~~~mask)) rsns buf R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.arena, .var o.1, ())) fun p =>
      .let_ (Op.mk (.not i32) (.imm mask, ())) fun nm =>
      .let_ (Op.mk (.and i32) (.var hdr, .var nm.1, ())) fun v =>
      .store (t := i32) (.var v.1) (.var p.1) k) m :=
  sep_l_u (sep_l_u (sep_r_u (fun h1 k1 =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_not_bits rfl <| head_wp_and rfl rfl <|
      wp_store_array (t := i32) (by decide) (p2_addr4 hn) hlt h1 k1))) hm hk
end Kit

/-! ## 2. Pure Step & Exit Lemmas -/

private theorem pass2_step_lemma {h : FullHdr} {arIn buf rsnsIn arL rsnsL rsns' arC :
    List (BitVec 32)} {mid rlen dst rpos : Nat} {hdr sz : BitVec 32}
    (hmv_buf : MoveRangeChain buf 0 rlen rlen) (hrc : RefInChain buf 0 rlen rpos)
    (hhdr : buf[rpos]? = some hdr) (hsz : buf[rpos + 2]? = some sz)
    (hrpos_clen : rpos + (3 + sz.toNat) ≤ rlen) (hmid_rlen : mid + rlen = dst)
    (hpre : ∀ i < mid, arL[i]? = arIn[i]?) (hmv : MoveRangeChain arL mid (mid + rpos) rpos)
    (hblk : P2Blk buf arL mid rlen rpos)
    (hrsn : P2Rsn buf rsnsIn rsnsL h.cur_vars.toNat mid rlen rpos)
    (harC_len : arC.length = dst) (harC_pre : ∀ i < mid + rpos, arC[i]? = arL[i]?)
    (harC_cp : ∀ j < 3 + sz.toNat, arC[mid + rpos + j]? = buf[rpos + j]?)
    (hcv_rsn : h.cur_vars.toNat ≤ rsnsIn.length) (hrsn_bd : rsnsIn.length < 2 * dimacsBound)
    (hrsnsL_len : rsnsL.length = rsnsIn.length)
    (hrsns'_ok : P2RsnUpd hdr buf rsnsL rsns' h.cur_vars.toNat mid rpos) :
    let ar' := (arC.set (mid + rpos) (hdr &&& ~~~0x00200000#32)).set (mid + rpos + 1) 2#32
    ar'.length = dst ∧ (∀ i < mid, ar'[i]? = arIn[i]?) ∧
    MoveRangeChain ar' mid (mid + (rpos + (3 + sz.toNat))) (rpos + (3 + sz.toNat)) ∧
    P2Blk buf ar' mid rlen (rpos + (3 + sz.toNat)) ∧
    P2Rsn buf rsnsIn rsns' h.cur_vars.toNat mid rlen (rpos + (3 + sz.toNat)) := by
  intro ar'
  have hinfo := refInChain_of_moveRangeChain hmv_buf hrc
  have hred := moveRangeChain_full_all_red (Nat.sub_zero rlen ▸ hmv_buf) hrc
  have hclean : (hdr &&& 0x00880000#32) = 0#32 := by simpa [hhdr, Option.getD_some] using hinfo.2.1
  have hred_hdr : (hdr &&& 0x00400000#32) ≠ 0#32 := by simpa [hhdr, Option.getD_some] using hred
  have hsz3 : 3 ≤ sz.toNat := by simpa [hsz, Option.getD_some] using hinfo.2.2.1
  have hcl := bv32_clear_0020_props hclean
  have h3pos : 0 < 3 + sz.toNat := Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_add_right 3 _)
  have h1lt3 : 1 < 3 + sz.toNat := Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_add_right 3 _)
  have h2lt3 : 2 < 3 + sz.toNat := Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_right 3 _)
  have hod_clen : mid + rpos + (3 + sz.toNat) ≤ dst :=
    Nat.add_assoc mid rpos (3 + sz.toNat) ▸ hmid_rlen ▸ Nat.add_le_add_left hrpos_clen mid
  have hod0 : mid + rpos < arC.length :=
    harC_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h3pos) hod_clen
  have hod1 : mid + rpos + 1 < (arC.set (mid + rpos) (hdr &&& ~~~0x00200000#32)).length := by
    rw [List.length_set, harC_len]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1lt3 (mid + rpos)) hod_clen
  have har'_eq_pre : ∀ i, i < mid + rpos → ar'[i]? = arL[i]? := fun i hi => by
    dsimp only [ar']
    rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hi)),
      List.getElem?_set_ne (Nat.ne_of_gt hi)]
    exact harC_pre i hi
  have har'_0 : ar'[mid + rpos]? = some (hdr &&& ~~~0x00200000#32) := by
    dsimp only [ar']
    rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)), List.getElem?_set_self hod0]
  have har'_1 : ar'[mid + rpos + 1]? = some 2#32 := by
    dsimp only [ar']; rw [List.getElem?_set_self hod1]
  have har'_tail : ∀ j, 2 ≤ j → j < 3 + sz.toNat → ar'[mid + rpos + j]? = buf[rpos + j]? := by
    intro j hj1 hj2; dsimp only [ar']
    have hgt1 : 1 < j := Nat.lt_of_lt_of_le (by decide : 1 < 2) hj1
    have hgt0 : 0 < j := Nat.lt_trans Nat.zero_lt_one hgt1
    rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.add_lt_add_left hgt1 _)),
      List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_add_of_pos_right hgt0))]
    exact harC_cp j hj2
  have har'_2 : ar'[mid + rpos + 2]? = some sz := by
    simpa [hsz] using har'_tail 2 (Nat.le_refl 2) h2lt3
  have hmv_pre' : MoveRangeChain ar' mid (mid + rpos) rpos :=
    moveRangeChain_congr hmv (fun i _ hi2 => har'_eq_pre i hi2)
  have hmv_step :
      MoveRangeChain ar' mid (mid + (rpos + (3 + sz.toNat))) (rpos + (3 + sz.toNat)) := by
    have hp_eq : mid + rpos + 3 + (ar'[mid + rpos + 2]?.getD 0#32).toNat =
        mid + (rpos + (3 + sz.toNat)) := by
      rw [har'_2, Option.getD_some, Nat.add_assoc, Nat.add_assoc]
    have hfl' : (ar'[mid + rpos]?.getD 0#32 &&& 0x00880000#32) = 0#32 := by
      rw [har'_0, Option.getD_some]; exact hcl.1
    have hsz' : 3 ≤ (ar'[mid + rpos + 2]?.getD 0#32).toNat := by
      rw [har'_2, Option.getD_some]; exact hsz3
    have hred' : (ar'[mid + rpos]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 := by
      rw [har'_0, Option.getD_some, hcl.2.1]; exact hred_hdr
    have hsn := moveRangeChain_snoc hmv_pre'
      (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right _ _) hfl' hsz' hp_eq
    rw [ite_eq_left hred', har'_2, Option.getD_some] at hsn
    simpa [Nat.add_assoc] using hsn
  refine ⟨by simp [ar', harC_len],
    fun i hi => by
      rw [har'_eq_pre i (Nat.lt_of_lt_of_le hi (Nat.le_add_right mid rpos)), hpre i hi],
    hmv_step, fun r hr => ?_, fun v hv => ?_⟩
  · rcases refInChain_split hmv_pre' hr with hr_pre | hr_cur
    · have hb := refInChain_bounds hr_pre
      have hr_old := refInChain_congr hr_pre (fun i _ hi2 => (har'_eq_pre i hi2).symm)
      have hfit := (refInChain_of_moveRangeChain hmv hr_old).2.2.2
      have hb_old := hblk r hr_old
      have hr3_le : r + 3 ≤ mid + rpos := Nat.le_trans (Nat.le_add_right _ _) hfit
      have heq_r : ar'[r]? = arL[r]? :=
        har'_eq_pre r (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hr3_le)
      have heq_r1 : ar'[r + 1]? = arL[r + 1]? :=
        har'_eq_pre (r + 1) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) r) hr3_le)
      have heq_r2 : ar'[r + 2]? = arL[r + 2]? :=
        har'_eq_pre (r + 2) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) r) hr3_le)
      dsimp only at hb_old ⊢; rw [heq_r2]
      refine ⟨by rw [heq_r]; exact hb_old.1, by rw [heq_r1]; exact hb_old.2.1, ?_⟩
      obtain ⟨rp, hrp1, hrp2, hrp3, hrp4, hrp5⟩ := hb_old.2.2
      exact ⟨rp, hrp1, hrp2, by rw [heq_r]; exact hrp3, hrp4, fun j hj => by
        rw [har'_eq_pre (r + 3 + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (r + 3)) hfit)]
        exact hrp5 j hj⟩
    · have hr_eq : r = mid + rpos := refInChain_single
        (by rw [har'_2, Option.getD_some, Nat.add_assoc, Nat.add_assoc]) hr_cur
      subst r; dsimp only; rw [har'_2, Option.getD_some]
      refine ⟨by rw [har'_0, Option.getD_some]; exact hcl.2.2, har'_1, rpos, hrc, rfl,
        by rw [hhdr, Option.getD_some]; exact har'_0, by rw [hsz, Option.getD_some],
        fun j hj => by
          rw [Nat.add_assoc, har'_tail (3 + j)
            (Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_add_right 3 j))
            (Nat.add_lt_add_left hj 3), ← Nat.add_assoc]⟩
  · have hr_prev := hrsn v hv
    have hrp_split : ∀ rp, rp < rpos + (3 + sz.toNat) → RefInChain buf 0 rlen rp →
        rp < rpos ∨ rp = rpos := fun rp hlt hrc_rp => by
      by_cases hlt' : rp < rpos
      · exact Or.inl hlt'
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hlt') with rfl | hgt
        · exact Or.inr rfl
        · have hdj := refInChain_disjoint hrc hrc_rp hgt
          rw [hsz, Option.getD_some, Nat.add_assoc] at hdj
          exact absurd hlt (Nat.not_lt_of_ge hdj)
    have hv_mod : (BitVec.ofNat 32 v).toNat = v :=
      Common.bv32_ofNat_toNat
        (p2_lt32 (Nat.lt_of_lt_of_le hv (Nat.le_trans hcv_rsn (Nat.le_of_lt hrsn_bd))))
    have hrp_ext : ∀ rp, rp < rpos → rp < rpos + (3 + sz.toNat) := fun _ hrp =>
      Nat.lt_of_lt_of_le hrp (Nat.le_add_right _ _)
    constructor
    · intro hno
      by_cases hfl : (hdr &&& 0x00200000#32) = 0#32
      · rw [hrsns'_ok.2 hfl]
        exact hr_prev.1 fun rp hrp hrc_rp => hno rp (hrp_ext rp hrp) hrc_rp
      · have hne_rpos : buf[rpos + 1]?.getD 0#32 ≠ BitVec.ofNat 32 v :=
          hno rpos (Nat.lt_add_of_pos_right h3pos) hrc (by rw [hhdr, Option.getD_some]; exact hfl)
        rcases hrsns'_ok.1 hfl with ⟨hset, hnoop⟩
        by_cases hvc : (buf[rpos + 1]?.getD 0#32).toNat < h.cur_vars.toNat
        · rw [hset hvc, List.getElem?_set_ne (fun heq =>
            hne_rpos (BitVec.eq_of_toNat_eq (by rw [heq, hv_mod])))]
          exact hr_prev.1 fun rp hrp hrc_rp => hno rp (hrp_ext rp hrp) hrc_rp
        · rw [hnoop hvc]
          exact hr_prev.1 fun rp hrp hrc_rp => hno rp (hrp_ext rp hrp) hrc_rp
    · intro rp hrp hrc_rp hfl_rp hv_rp huniq
      rcases hrp_split rp hrp hrc_rp with hrp_lt | rfl
      · have hprev_val := hr_prev.2 rp hrp_lt hrc_rp hfl_rp hv_rp
          (fun rp2 hrp2 => huniq rp2 (hrp_ext rp2 hrp2))
        by_cases hfl : (hdr &&& 0x00200000#32) = 0#32
        · rw [hrsns'_ok.2 hfl]; exact hprev_val
        · rcases hrsns'_ok.1 hfl with ⟨hset, hnoop⟩
          by_cases hvc : (buf[rpos + 1]?.getD 0#32).toNat < h.cur_vars.toNat
          · rw [hset hvc, List.getElem?_set_ne (fun heq =>
              Nat.ne_of_gt hrp_lt (huniq rpos (Nat.lt_add_of_pos_right h3pos) hrc
                (by rw [hhdr, Option.getD_some]; exact hfl)
                (BitVec.eq_of_toNat_eq (by rw [heq, hv_mod]))))]
            exact hprev_val
          · rw [hnoop hvc]; exact hprev_val
      · have hfl : (hdr &&& 0x00200000#32) ≠ 0#32 := by simpa [hhdr, Option.getD_some] using hfl_rp
        have hv_nat : (buf[rp + 1]?.getD 0#32).toNat = v := by rw [hv_rp, hv_mod]
        rw [(hrsns'_ok.1 hfl).1 (hv_nat.symm ▸ hv), hv_nat,
          List.getElem?_set_self (hrsnsL_len.symm ▸ Nat.lt_of_lt_of_le hv hcv_rsn)]

private theorem pass2_exit_post {h : FullHdr} {arIn buf rsnsIn arL rsnsL : List (BitVec 32)}
    {mid rlen dst : Nat} (hmid : mid + rlen = dst) (harL_len : arL.length = dst)
    (hrsnsL_len : rsnsL.length = rsnsIn.length) (hpre : ∀ i < mid, arL[i]? = arIn[i]?)
    (hmv_buf : MoveRangeChain buf 0 rlen rlen) (hmv : MoveRangeChain arL mid (mid + rlen) rlen)
    (hblk : P2Blk buf arL mid rlen rlen)
    (hrsn : P2Rsn buf rsnsIn rsnsL h.cur_vars.toNat mid rlen rlen) :
    MovePass2Post h arIn buf rsnsIn arL rsnsL mid rlen dst := by
  unfold P2Blk at hblk
  refine ⟨harL_len, hrsnsL_len, hpre, by rwa [hmid] at hmv, by rwa [hmid] at hblk, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hrsn v hv
  exact ⟨fun hno => h1 fun rp _ hrc => hno rp hrc, fun rp hrc hfl hv_eq huniq =>
    h2 rp (refInChain_of_moveRangeChain hmv_buf hrc).1 hrc hfl hv_eq
      fun rp2 _ hrc2 => huniq rp2 hrc2⟩

/-! ## 3. Main WP Soundness Theorem -/

public theorem kissat_move_redundant_pass2_wp (Γ : Env) :
    ∀ xs m Q X, movePass2Spec xs m Q X →
      Func.wp Γ kissat_move_redundant_pass2_body xs m Q X := by
  rintro ⟨hp, mid, rlen, dst, bufPtr, ⟨⟩⟩ m Q X ⟨h, arIn, buf, rsnsIn, R, hpre, hm, hQ⟩
  obtain ⟨hmid_rlen, hdst_bd, har_len, hr_buf, hbuf_bd, hcv_rsn, hrsn_bd, hmv_buf⟩ := hpre
  have hm : P2Mem hp bufPtr h arIn rsnsIn buf R m := hm
  unfold Func.wp kissat_move_redundant_pass2_body
  refine p2_ld_h3 (by decide) (FullHdr.slice_arena h) (by decide) (FullHdr.slice_reason h)
    (by decide) (FullHdr.slice_cur_vars h) hm ?_
  refine wp_loop_inv (ts := [i64])
    (fun p mL => Pass2Inv h arIn buf rsnsIn hp bufPtr mid.toNat rlen.toNat dst.toNat R p.1.toNat mL)
    (fun p _ => rlen.toNat - p.1.toNat) ?_ ?_
  · intro _ hJ
    refine head_wp_jump rfl rfl <| hJ (0#64, ()) m
      ⟨arIn, rsnsIn, Nat.zero_le _, har_len, rfl, ?_, fun _ _ => rfl, .empty,
        fun _ hr => absurd
          (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
            (Nat.le_trans (Nat.le_add_right _ _) (refInChain_bounds hr).2))
          (Nat.not_lt_of_ge (refInChain_bounds hr).1),
        fun _ _ => ⟨fun _ => rfl, fun _ hrp => absurd hrp (Nat.not_lt_zero _)⟩, hm⟩
    by_cases hr0 : 0 = rlen.toNat
    · exact Or.inl hr0
    · exact Or.inr (moveRangeChain_head_of_lt hmv_buf (Nat.pos_of_ne_zero (Ne.symm hr0)))
  rintro _ ⟨rpos, ⟨⟩⟩ mL ⟨arL, rsnsL, hrpos_le, harL_len, hrsnsL_len, hr_chain, hpre_ar,
    hmvL, hblkL, hrsnL, hmL⟩ hJ
  clear hm; rw [Blocks.get_here]; dsimp only
  refine p2_jnz_ult (fun hrpos_lt => ?_) (fun hrpos_ge => ?_)
  · have hrc : RefInChain buf 0 rlen.toNat rpos.toNat :=
      hr_chain.elim (fun heq => absurd hrpos_lt (heq ▸ Nat.lt_irrefl _)) id
    have hinfo := refInChain_of_moveRangeChain hmv_buf hrc
    have hrpos_lt_buf : rpos.toNat < buf.length := Nat.lt_of_lt_of_le hrpos_lt hr_buf
    have hrpos_2_lt : rpos.toNat + 2 < buf.length :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _)
        (Nat.le_trans (Nat.le_add_right _ _) hinfo.2.2.2)) hr_buf
    have hrpos_1_lt : rpos.toNat + 1 < buf.length := Nat.lt_of_succ_lt hrpos_2_lt
    let hdr := buf[rpos.toNat]'hrpos_lt_buf
    let sz := buf[rpos.toNat + 2]'hrpos_2_lt
    have hhdr : buf[rpos.toNat]? = some hdr := List.getElem?_eq_getElem hrpos_lt_buf
    have hsz : buf[rpos.toNat + 2]? = some sz := List.getElem?_eq_getElem hrpos_2_lt
    have hrpos_clen : rpos.toNat + (3 + sz.toNat) ≤ rlen.toNat := by
      have hfit := hinfo.2.2.2; rw [hsz, Option.getD_some, Nat.add_assoc] at hfit; exact hfit
    have hnext_chain : rpos.toNat + (3 + sz.toNat) = rlen.toNat ∨
        RefInChain buf 0 rlen.toNat (rpos.toNat + (3 + sz.toNat)) := by
      by_cases heq : rpos.toNat + (3 + sz.toNat) = rlen.toNat
      · exact Or.inl heq
      · have hlt := Nat.lt_of_le_of_ne hrpos_clen heq
        have hn := refInChain_next_of_range hmv_buf hrc (by
          rw [hsz, Option.getD_some, Nat.add_assoc]; exact hlt)
        exact Or.inr (by simpa [hsz, Option.getD_some, Nat.add_assoc] using hn)
    have hbuf_clen : rpos.toNat + (3 + sz.toNat) ≤ buf.length := Nat.le_trans hrpos_clen hr_buf
    have hod_clen : mid.toNat + rpos.toNat + (3 + sz.toNat) ≤ dst.toNat :=
      Nat.add_assoc mid.toNat rpos.toNat _ ▸ hmid_rlen ▸ Nat.add_le_add_left hrpos_clen _
    have hrp2_tn : (rpos + 2#64).toNat = rpos.toNat + 2 :=
      p2_add_c (by decide) (Nat.lt_trans hrpos_2_lt (p2_lt64 hbuf_bd))
    have hcl_tn : (3#64 + sz.setWidth 64).toNat = 3 + sz.toNat := bv64_add3_zext_toNat sz
    have hod_tn : (mid + rpos).toNat = mid.toNat + rpos.toNat :=
      p2_add_toNat (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hod_clen)
        (p2_lt64 hdst_bd))
    refine p2_ld_buf rfl hrpos_lt_buf hmL <| head_wp_add rfl rfl <|
      p2_ld_buf hrp2_tn hrpos_2_lt hmL <| head_wp_zext rfl (by decide) <|
      head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
    refine wp_loop_inv (ts := [i64])
      (fun p mK => ∃ arK : List (BitVec 32), p.1.toNat ≤ 3 + sz.toNat ∧ arK.length = dst.toNat ∧
        (∀ i < mid.toNat + rpos.toNat, arK[i]? = arL[i]?) ∧
        (∀ j < p.1.toNat, arK[mid.toNat + rpos.toNat + j]? = buf[rpos.toNat + j]?) ∧
        P2Mem hp bufPtr h arK rsnsL buf R mK)
      (fun p _ => 3 + sz.toNat - p.1.toNat) ?_ ?_
    · intro _ hJc
      exact head_wp_jump rfl rfl <| hJc (0#64, ()) mL ⟨arL, Nat.zero_le _, harL_len,
        fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), hmL⟩
    rintro _ ⟨k, ⟨⟩⟩ mK ⟨arK, hk_le, harK_len, hK_pre, hK_cp, hmK⟩ hJc
    clear hmL; rw [Blocks.get_here]; dsimp only
    refine p2_jnz_ult (fun hk_lt => ?_) (fun hk_ge => ?_)
    · have hk_lt : k.toNat < 3 + sz.toNat := hcl_tn ▸ hk_lt
      have hbk : rpos.toNat + k.toNat < buf.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hbuf_clen
      have hak : mid.toNat + rpos.toNat + k.toNat < arK.length :=
        harK_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hod_clen
      have hrk_tn : (rpos + k).toNat = rpos.toNat + k.toNat :=
        p2_add_toNat (Nat.lt_trans hbk (p2_lt64 hbuf_bd))
      have hok_tn : (mid + rpos + k).toNat = mid.toNat + rpos.toNat + k.toNat := by
        rw [p2_add_toNat (hod_tn.symm ▸ Nat.lt_trans (harK_len ▸ hak) (p2_lt64 hdst_bd)), hod_tn]
      have hk1_tn : (k + 1#64).toNat = k.toNat + 1 :=
        p2_add_c (by decide) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hk_lt)
          (Nat.lt_of_le_of_lt (Nat.le_add_left _ rpos.toNat)
            (Nat.lt_of_le_of_lt hbuf_clen (p2_lt64 hbuf_bd))))
      refine p2_copy_word hok_tn hrk_tn hak hbk hmK fun mK' hmK' => head_wp_add rfl rfl <|
        head_wp_jump rfl rfl <| hJc (k + 1#64, ()) mK'
          (hk1_tn.symm ▸ Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
          ⟨arK.set (mid.toNat + rpos.toNat + k.toNat) (buf[rpos.toNat + k.toNat]'hbk),
            hk1_tn.symm ▸ Nat.succ_le_of_lt hk_lt, by rw [List.length_set, harK_len],
            fun i hi => by
              have hne := Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ k.toNat))
              rw [List.getElem?_set_ne hne]; exact hK_pre i hi,
            fun j hj => by
              rw [hk1_tn] at hj
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
              · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hlt _))]
                exact hK_cp j hlt
              · rw [List.getElem?_set_self hak, List.getElem?_eq_getElem hbk], hmK'⟩
    · have hk_eq : k.toNat = 3 + sz.toNat := Nat.le_antisymm hk_le (hcl_tn ▸ hk_ge)
      have hK_cp' : ∀ j < 3 + sz.toNat, arK[mid.toNat + rpos.toNat + j]? = buf[rpos.toNat + j]? :=
        hk_eq ▸ hK_cp
      refine wp_join0 (fun mR => ∃ rsns', rsns'.length = rsnsIn.length ∧
        P2RsnUpd hdr buf rsnsL rsns' h.cur_vars.toNat mid.toNat rpos.toNat ∧
        P2Mem hp bufPtr h arK rsns' buf R mR) ?_ ?_
      · rintro _ mR ⟨rsns', hrsns'_len, hrsns'_ok, hmR⟩
        clear hmK; rw [Blocks.get_here]
        have h3pos : 0 < 3 + sz.toNat :=
          Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_add_right 3 _)
        have h1lt3 : 1 < 3 + sz.toNat :=
          Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_add_right 3 _)
        have hod0_lt : mid.toNat + rpos.toNat < arK.length :=
          harK_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h3pos) hod_clen
        have hod1_lt : mid.toNat + rpos.toNat + 1 <
            (arK.set (mid.toNat + rpos.toNat) (hdr &&& ~~~0x00200000#32)).length := by
          rw [List.length_set, harK_len]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1lt3 _) hod_clen
        have hod1_dst : mid.toNat + rpos.toNat + 1 < dst.toNat :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1lt3 _) hod_clen
        have hod1_tn : (mid + rpos + 1#64).toNat = mid.toNat + rpos.toNat + 1 := by
          rw [p2_add_c (by decide) (hod_tn.symm ▸ Nat.lt_trans hod1_dst (p2_lt64 hdst_bd)), hod_tn]
        have hrnext_tn : (rpos + (3#64 + sz.setWidth 64)).toNat = rpos.toNat + (3 + sz.toNat) := by
          rw [p2_add_toNat (hcl_tn.symm ▸ Nat.lt_of_le_of_lt hbuf_clen (p2_lt64 hbuf_bd)), hcl_tn]
        refine p2_st_ar_clr hod_tn hod0_lt hmR fun m1 hm1 => head_wp_add rfl rfl <|
          p2_st_ar rfl hod1_tn hod1_lt hm1 fun m2 hm2 => head_wp_add rfl rfl <|
          head_wp_jump rfl rfl <| hJ (rpos + (3#64 + sz.setWidth 64), ()) m2
            (hrnext_tn.symm ▸ Nat.sub_lt_sub_left hrpos_lt (Nat.lt_add_of_pos_right h3pos)) ?_
        have hstp := pass2_step_lemma hmv_buf hrc hhdr hsz hrpos_clen hmid_rlen hpre_ar hmvL hblkL
          hrsnL harK_len hK_pre hK_cp' hcv_rsn hrsn_bd hrsnsL_len hrsns'_ok
        rw [hrnext_tn]
        exact ⟨_, rsns', hrpos_clen, hstp.1, hrsns'_len, hnext_chain, hstp.2.1, hstp.2.2.1,
          hstp.2.2.2.1, hstp.2.2.2.2, hm2⟩
      · intro _ hIf
        refine head_wp_and rfl rfl <| p2_jnz_ne (fun hfl => ?_) (fun hfl0 =>
          head_wp_jump rfl rfl <| hIf mK ⟨rsnsL, hrsnsL_len,
            ⟨fun hne => absurd hfl0 hne, fun _ => rfl⟩, hmK⟩)
        have hrp1_tn : (rpos + 1#64).toNat = rpos.toNat + 1 :=
          p2_add_c (by decide) (Nat.lt_trans hrpos_1_lt (p2_lt64 hbuf_bd))
        refine head_wp_add rfl rfl <| p2_ld_buf hrp1_tn hrpos_1_lt hmK <|
          wp_join0 (fun mR => ∃ rsns', rsns'.length = rsnsIn.length ∧
            P2RsnUpd hdr buf rsnsL rsns' h.cur_vars.toNat mid.toNat rpos.toNat ∧
            P2Mem hp bufPtr h arK rsns' buf R mR)
          (fun _ mR hmR => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl <| hIf mR hmR)
          fun _ hIf2 => head_wp_zext rfl (by decide) <| p2_jnz_ult (fun hvc => ?_) (fun hnvc => ?_)
        · have hv_lt : (buf[rpos.toNat + 1]'hrpos_1_lt).toNat < h.cur_vars.toNat := p2_zext64 ▸ hvc
          have hv_rl : (buf[rpos.toNat + 1]'hrpos_1_lt).toNat < rsnsL.length :=
            hrsnsL_len.symm ▸ Nat.lt_of_lt_of_le hv_lt hcv_rsn
          have hod32 := p2_sw32 hod_tn (p2_lt32 (Nat.lt_of_le_of_lt
            (Nat.le_trans (Nat.le_add_right (mid.toNat + rpos.toNat) (3 + sz.toNat)) hod_clen)
            hdst_bd))
          refine head_wp_zext rfl (by decide) <| p2_st_rsn hod32 p2_zext64 hv_rl hmK fun mR hmR =>
            head_wp_jump rfl rfl <| hIf2 mR ⟨_, by rw [List.length_set, hrsnsL_len],
              ⟨fun _ => ⟨fun _ => by rw [← p2_getD hrpos_1_lt]; rfl,
                fun hno => absurd (p2_getD hrpos_1_lt ▸ hv_lt) hno⟩,
                fun h0 => absurd h0 hfl⟩, hmR⟩
        · have hnvc' : ¬ (buf[rpos.toNat + 1]?.getD 0#32).toNat < h.cur_vars.toNat := by
            rw [← p2_getD hrpos_1_lt]; exact Nat.not_lt_of_ge (p2_zext64 ▸ hnvc)
          exact head_wp_jump rfl rfl <| hIf2 mK ⟨rsnsL, hrsnsL_len,
            ⟨fun _ => ⟨fun hvc => absurd hvc hnvc', fun _ => rfl⟩,
              fun h0 => absurd h0 hfl⟩, hmK⟩
  · have hrpos_eq : rpos.toNat = rlen.toNat := Nat.le_antisymm hrpos_le hrpos_ge
    have hpost := pass2_exit_post hmid_rlen harL_len hrsnsL_len hpre_ar hmv_buf
      (hrpos_eq ▸ hmvL) (hrpos_eq ▸ hblkL) (hrpos_eq ▸ hrsnL)
    refine wp_join_group (ts := [i64])
      (fun p m' => p.1 = (if mid.toNat < dst.toNat then mid else 0xFFFFFFFF#64) ∧ m' = mL) ?_ ?_
    · rintro _ ⟨fred, ⟨⟩⟩ m' ⟨hfred, rfl⟩
      rw [Blocks.get_here]; dsimp only
      refine p2_st_h (by decide) (FullHdr.slice_first_reducible h)
        (FullHdr.set_first_reducible_toBytes h fred) hmL fun mF hmF =>
        head_wp_ret rfl <| hQ arL rsnsL mF hpost (hfred ▸ hmF)
    · intro _ hJt
      exact p2_jnz_ult
        (fun hlt => head_wp_jump rfl rfl <| hJt (mid, ()) mL ⟨(ite_eq_left hlt).symm, rfl⟩)
        (fun hge => head_wp_jump rfl rfl <| hJt (0xFFFFFFFF#64, ()) mL
          ⟨(ite_eq_right (Nat.not_lt_of_ge hge)).symm, rfl⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Collect
