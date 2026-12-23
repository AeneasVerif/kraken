/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Src.Watch
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_prioritize_binaries`
(`Proofs.Watch.kissat_prioritize_binaries`)

Verifies `Src.Watch.kissat_prioritize_binaries_body` against
`Spec.Watch.prioritizeBinariesSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

/-! ## 0. Pure `Nat`, `BitVec`, `PrioMem` & Head-Step Micro-Kit -/

private theorem pr_lt29_lt64 {n : Nat} (h : n < 2 * 2 ^ 28) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem pr_4mv_lt64 {mv : Nat} (h : mv < 2 * 2 ^ 28) : 4 * mv < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem pr_2l1_lt_4mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 := Nat.mul_le_mul_left 2
    (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)))
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem pr_add_ofNat (n k : Nat) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 k = BitVec.ofNat 64 (n + k) := (BitVec.ofNat_add n k).symm
private theorem pr_add1_add1 (n : Nat) :
    BitVec.ofNat 64 n + 1#64 + 1#64 = BitVec.ofNat 64 (n + 2) := by
  rw [pr_add_ofNat n 1, pr_add_ofNat (n + 1) 1]
private theorem pr_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem pr_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]; rfl)

private def PrioMem (hp : BitVec 64) (h : FullHdr)
    (wvec wstk scr : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec wvec ⋆
    (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.scratch_buf scr ⋆ R)))) m

private theorem prioMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h prioBinArrs vs ⋆ R) m) :
    PrioMem hp h vs.watch_vec vs.watch_stk vs.scratch_buf R m := by
  simpa only [PrioMem, prioBinArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
    sep_assoc] using hm

private theorem prioMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wstk' scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PrioMem hp h vs.watch_vec wstk' scr' R m) :
    (Eq (h.At hp) ⋆ ArrSet h prioBinArrs
      ((vs.set .watch_stk wstk').set .scratch_buf scr') ⋆ R) m := by
  have harr : ArrSet h prioBinArrs ((vs.set .watch_stk wstk').set .scratch_buf scr') =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.scratch_buf scr')) := by
    simp only [prioBinArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp]
  rw [harr]
  simpa only [PrioMem, sep_assoc] using hm

private theorem pr_sep2 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (B ⋆ (A ⋆ C)) m := by rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h

section HeadKit
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {hp : BitVec 64} {h : FullHdr}
  {wvec wstk scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem pr_ld_hdr {val : BitVec 64} {off : Nat} {k : Val i64 → Expr Val Cont [.bool]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : PrioMem hp h wvec wstk scr R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.scratch_buf scr ⋆ R)))) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem pr_shl1 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (x <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var x, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := x) rfl rfl hk

private theorem pr_ld_wvec {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < wvec.length) (hm : PrioMem hp h wvec wstk scr R m)
    (hk : wp Γ Q X (k (wvec[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_vec, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (pr_addr4 hn) hlt (pr_sep2 hm) hk

private theorem pr_ld_wstk {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < wstk.length) (hm : PrioMem hp h wvec wstk scr R m)
    (hk : wp Γ Q X (k (wstk[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (pr_addr4 hn) hlt
      (by unfold PrioMem at hm; rw [← sep_assoc] at hm; exact pr_sep2 hm) hk

private theorem pr_st_wstk {idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {k : Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < wstk.length)
    (hm : PrioMem hp h wvec wstk scr R m)
    (hk : ∀ m', PrioMem hp h wvec (wstk.set n v.val) scr R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (pr_addr4 hn) hlt
      (by unfold PrioMem at hm; rw [← sep_assoc] at hm; exact pr_sep2 hm) fun m' hm' =>
      hk m' (by have h1 := pr_sep2 hm'; rw [sep_assoc] at h1; exact h1)

private theorem pr_ld_scr {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < scr.length) (hm : PrioMem hp h wvec wstk scr R m)
    (hk : wp Γ Q X (k (scr[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.scratch_buf, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (pr_addr4 hn) hlt
      (by unfold PrioMem at hm; rw [← sep_assoc, ← sep_assoc] at hm; exact pr_sep2 hm) hk

private theorem pr_st_scr {idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {k : Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < scr.length)
    (hm : PrioMem hp h wvec wstk scr R m)
    (hk : ∀ m', PrioMem hp h wvec wstk (scr.set n v.val) R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.scratch_buf, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (pr_addr4 hn) hlt
      (by unfold PrioMem at hm; rw [← sep_assoc, ← sep_assoc] at hm; exact pr_sep2 hm)
      fun m' hm' => hk m' (by have h1 := pr_sep2 hm'; rw [sep_assoc, sep_assoc] at h1; exact h1)

private theorem pr_jnz_ult {a b : Arg Val i64} {va vb : BitVec 64}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem pr_jnz_ugt {a b : Arg Val i64} {va vb : BitVec 64}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem pr_jnz_and_ne0 {w mask : BitVec 32} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : (w &&& mask) ≠ 0#32 → wp Γ Q X e₁ m) (hF : (w &&& mask) = 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (.var w, .imm mask, ())) fun p =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p.1, .imm 0#32, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

end HeadKit

/-! ## 1. Pure Watch-Slice & Partition Invariant Lemmas -/

private theorem watchSliceOk_append {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p n1 n2 : Nat}
    (h1 : WatchSliceOk F_cur cv al ar wstk lit p n1)
    (h2 : WatchSliceOk F_cur cv al ar wstk lit (p + n1) n2) :
    WatchSliceOk F_cur cv al ar wstk lit p (n1 + n2) := by
  induction h1 with
  | empty => simpa only [Nat.add_zero, Nat.zero_add] using h2
  | @bin p rem w0 hp hflag hne hlt hent _ ih =>
    have h2' : WatchSliceOk F_cur cv al ar wstk lit (p + 1 + rem) n2 := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 rem] using h2
    simpa only [Nat.add_assoc, Nat.add_comm 1 n2] using
      WatchSliceOk.bin hp hflag hne hlt hent (ih h2')
  | @large p rem w0 cref hp hp1 hflag hlt href _ ih =>
    have h2' : WatchSliceOk F_cur cv al ar wstk lit (p + 2 + rem) n2 := by
      simpa only [Nat.add_assoc, Nat.add_comm 2 rem] using h2
    simpa only [Nat.add_assoc, Nat.add_comm 2 n2] using
      WatchSliceOk.large hp hp1 hflag hlt href (ih h2')

private theorem watchSliceOk_snoc_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p n : Nat} {w0 : BitVec 32}
    (h1 : WatchSliceOk F_cur cv al ar wstk lit p n)
    (hp : wstk[p + n]? = some w0) (hflag : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hne : w0 ≠ 0xFFFFFFFF#32) (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    WatchSliceOk F_cur cv al ar wstk lit p (n + 1) :=
  watchSliceOk_append h1 (WatchSliceOk.bin hp hflag hne hlt hent .empty)

private def LargeWatchBufOk (al : Nat) (ar scr : List (BitVec 32)) (ln : Nat) : Prop :=
  ln % 2 = 0 ∧
  ∀ i, 2 * i + 1 < ln →
    ∃ w0 cr, scr[2 * i]? = some w0 ∧ scr[2 * i + 1]? = some cr ∧
      (w0 &&& 0x80000000#32) = 0#32 ∧ cr.toNat < 0x80000000 ∧
      cr.toNat ∈ arenaClauseRefs ar al

private theorem largeWatchBuf_to_slice {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk scr : List (BitVec 32)} {lit q ln : Nat}
    (hbuf : LargeWatchBufOk al ar scr ln) (hcopy : ∀ j < ln, wstk[q + j]? = scr[j]?) :
    WatchSliceOk F_cur cv al ar wstk lit q ln := by
  suffices h : ∀ m q0 off, off + 2 * m = ln →
      (∀ j < 2 * m, wstk[q0 + j]? = scr[off + j]?) →
      (∀ i, off ≤ 2 * i → 2 * i + 1 < ln →
        ∃ w0 cr, scr[2 * i]? = some w0 ∧ scr[2 * i + 1]? = some cr ∧
          (w0 &&& 0x80000000#32) = 0#32 ∧ cr.toNat < 0x80000000 ∧
          cr.toNat ∈ arenaClauseRefs ar al) →
      off % 2 = 0 → WatchSliceOk F_cur cv al ar wstk lit q0 (2 * m) by
    have hln : 2 * (ln / 2) = ln := by
      have hm := Nat.div_add_mod ln 2; rw [hbuf.1, Nat.add_zero] at hm; exact hm
    rw [← hln]
    exact h (ln / 2) q 0 (Nat.zero_add _ ▸ hln)
      (fun j hj => by simpa only [Nat.zero_add] using hcopy j (hln ▸ hj))
      (fun i _ hi => hbuf.2 i hi) rfl
  intro m; induction m with
  | zero => intro _ _ _ _ _ _; exact .empty
  | succ m ih =>
    intro q0 off hoff hcp hall heven
    have hi : 2 * (off / 2) = off := by
      have hm := Nat.div_add_mod off 2; rw [heven, Nat.add_zero] at hm; exact hm
    have h2m_pos : 1 < 2 * (m + 1) :=
      Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_mul_of_pos_right 2 (Nat.succ_pos m))
    have hoff1 : 2 * (off / 2) + 1 < ln := by
      rw [hi, ← hoff]; exact Nat.add_lt_add_left h2m_pos off
    obtain ⟨w0, cr, hw0, hcr, hfl, hlt, href⟩ := hall (off / 2) (Nat.le_of_eq hi.symm) hoff1
    rw [hi] at hw0 hcr
    have hq0 : wstk[q0]? = some w0 := by
      simpa only [Nat.add_zero, hw0] using hcp 0 (Nat.lt_trans (by decide) h2m_pos)
    have hq1 : wstk[q0 + 1]? = some cr := by simpa only [hcr] using hcp 1 h2m_pos
    have hoff' : off + 2 + 2 * m = ln := by
      rw [Nat.add_assoc, Nat.add_comm 2 (2 * m), ← Nat.mul_succ]; exact hoff
    have htail := ih (q0 + 2) (off + 2) hoff'
      (fun j hj => by
        have := hcp (j + 2) (Nat.mul_succ 2 m ▸ Nat.add_lt_add_right hj 2)
        simpa only [Nat.add_assoc, Nat.add_comm 2 j] using this)
      (fun i hi1 hi2 => hall i (Nat.le_trans (Nat.le_add_right off 2) hi1) hi2)
      (by rw [Nat.add_mod_right, heven])
    simpa only [Nat.mul_succ] using WatchSliceOk.large hq0 hq1 hfl hlt href htail

private theorem prio_largeBuf_snoc {al : Nat} {ar scr : List (BitVec 32)} {ln : Nat}
    {w0 cr : BitVec 32} (hbuf : LargeWatchBufOk al ar scr ln) (hln_lt : ln + 1 < scr.length)
    (hfl : (w0 &&& 0x80000000#32) = 0#32) (hlt : cr.toNat < 0x80000000)
    (href : cr.toNat ∈ arenaClauseRefs ar al) :
    LargeWatchBufOk al ar ((scr.set ln w0).set (ln + 1) cr) (ln + 2) := by
  refine ⟨by rw [Nat.add_mod_right, hbuf.1], fun i hi => ?_⟩
  by_cases hie : 2 * i = ln
  · refine ⟨w0, cr, ?_, ?_, hfl, hlt, href⟩
    · rw [hie, List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self ln)),
        List.getElem?_set_self (Nat.lt_of_succ_lt hln_lt)]
    · rw [hie, List.getElem?_set_self (List.length_set.symm ▸ hln_lt)]
  · have hlt_i : 2 * i < ln :=
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hi)) hie
    have hne1 : 2 * i + 1 ≠ ln := fun h => by
      have h1 : (2 * i + 1) % 2 = 1 := by rw [Nat.mul_add_mod]
      exact absurd (h1.symm.trans (h ▸ hbuf.1)) (by decide)
    have hlt2 : 2 * i + 1 < ln := Nat.lt_of_le_of_ne hlt_i hne1
    obtain ⟨w', cr', hw', hcr', hfl', hlt', href'⟩ := hbuf.2 i hlt2
    refine ⟨w', cr', ?_, ?_, hfl', hlt', href'⟩
    · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans hlt_i (Nat.lt_succ_self ln))),
        List.getElem?_set_ne (Nat.ne_of_gt hlt_i)]
      exact hw'
    · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hlt2)),
        List.getElem?_set_ne (Nat.ne_of_gt hlt2)]
      exact hcr'

private theorem prio_disj_out {off1 sz1 off2 sz2 k : Nat} (hk : k < sz1)
    (hd : sz2 = 0 ∨ off1 + sz1 ≤ off2 ∨ off2 + sz2 ≤ off1) :
    off1 + k < off2 ∨ off2 + sz2 ≤ off1 + k := by
  rcases hd with rfl | h1 | h2
  · rw [Nat.add_zero]; exact Nat.lt_or_ge (off1 + k) off2
  · exact Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off1) h1)
  · exact Or.inr (Nat.le_trans h2 (Nat.le_add_right off1 k))

private theorem prio_disj_layout {cv wl : Nat} {wvec wstk : List (BitVec 32)}
    (hlay : WatchStackLayout cv wl wvec wstk) {l l2 : Nat} (hl : l < 2 * cv) (hl2 : l2 < 2 * cv)
    (hne : l2 ≠ l) (hsz2 : 0 < watchSize wvec l2) :
    watchSize wvec l = 0 ∨
      watchOff wvec l2 + watchSize wvec l2 ≤ watchOff wvec l ∨
      watchOff wvec l + watchSize wvec l ≤ watchOff wvec l2 := by
  by_cases hsz0 : watchSize wvec l = 0
  · exact Or.inl hsz0
  · exact Or.inr (hlay.disjoint l2 l hl2 hl hne hsz2 (Nat.pos_of_ne_zero hsz0))

private theorem prio_replace_slice_watches {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)}
    (hwat : WatchesInv F_cur cv al wl ar wvec wstk) {l : Nat} (hl : l < 2 * cv)
    {wstk' : List (BitVec 32)}
    (hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk'[idx]? = wstk[idx]?)
    (hslice : WatchSliceOk F_cur cv al ar wstk' l (watchOff wvec l) (watchSize wvec l)) :
    WatchesInv F_cur cv al wl ar wvec wstk' := by
  have hlay := hwat.layout
  have hlay' : WatchStackLayout cv wl wvec wstk' :=
    { bounds := hlay.bounds
      pos_off := hlay.pos_off
      disjoint := hlay.disjoint
      no_sentinel := fun l2 hl2 k hk => by
        by_cases heq : l2 = l
        · subst heq; exact watchSliceOk_ne_sentinel hslice k hk
        · have hd := prio_disj_layout hlay hl hl2 heq (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)
          rw [hout _ (prio_disj_out hk hd)]
          exact hlay.no_sentinel l2 hl2 k hk }
  refine ⟨hlay', fun l2 hl2 => ?_⟩
  by_cases heq : l2 = l
  · subst heq; exact hslice
  · by_cases hsz2 : watchSize wvec l2 = 0
    · rw [hsz2]; exact .empty
    · have hd := prio_disj_layout hlay hl hl2 heq (Nat.pos_of_ne_zero hsz2)
      exact watchSliceOk_relocate (fun k hk => hout _ (prio_disj_out hk hd)) (hwat.slices l2 hl2)

private theorem prio_replace_slice_largePairs {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk_l wstk_k : List (BitVec 32)}
    (hwat : WatchesInv F_cur cv al wl ar wvec wstk_l) {l : Nat} (hl : l < 2 * cv)
    (hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk_k[idx]? = wstk_l[idx]?)
    (hlarge : Spec.Arena.arenaWatchLargePairs wstk_k (watchOff wvec l) (watchSize wvec l) =
      Spec.Arena.arenaWatchLargePairs wstk_l (watchOff wvec l) (watchSize wvec l)) :
    ∀ l2 < 2 * cv,
      Spec.Arena.arenaWatchLargePairs wstk_k (watchOff wvec l2) (watchSize wvec l2) =
        Spec.Arena.arenaWatchLargePairs wstk_l (watchOff wvec l2) (watchSize wvec l2) := by
  intro l2 hl2
  by_cases heq : l2 = l
  · subst heq; exact hlarge
  · by_cases hsz2 : watchSize wvec l2 = 0
    · rw [hsz2]; rfl
    · have hd := prio_disj_layout hwat.layout hl hl2 heq (Nat.pos_of_ne_zero hsz2)
      exact arenaWatchLargePairs_congr_slice fun k hk => hout _ (prio_disj_out hk hd)

private def PrioPartInv (F_cur : List (List Nat)) (cv al wc scap : Nat)
    (ar wstk_l : List (BitVec 32)) (l off sz p q ln : Nat)
    (wstk_p scr_p : List (BitVec 32)) : Prop :=
  off ≤ q ∧ q ≤ p ∧ p ≤ off + sz ∧ (q - off) + ln = p - off ∧
  wstk_p.length = wc ∧ scr_p.length = scap ∧
  (∀ idx, idx < off ∨ p ≤ idx → wstk_p[idx]? = wstk_l[idx]?) ∧
  WatchSliceOk F_cur cv al ar wstk_p l off (q - off) ∧
  WatchSliceOk F_cur cv al ar wstk_p l p (off + sz - p) ∧
  LargeWatchBufOk al ar scr_p ln ∧
  Spec.Arena.arenaWatchLargePairs wstk_p off (q - off) = [] ∧
  Spec.Arena.arenaWatchLargePairs wstk_l off sz =
    Spec.Arena.arenaWatchLargePairs scr_p 0 ln ++
      Spec.Arena.arenaWatchLargePairs wstk_p p (off + sz - p)

private theorem prio_part_step_bin {F_cur : List (List Nat)} {cv al wc scap : Nat}
    {ar wstk_l : List (BitVec 32)} {l off sz p q ln : Nat}
    {wstk_p scr_p : List (BitVec 32)}
    (hinv : PrioPartInv F_cur cv al wc scap ar wstk_l l off sz p q ln wstk_p scr_p)
    (hlt : p < off + sz) (hw_lt : p < wstk_p.length)
    (hbin : (wstk_p[p]'hw_lt &&& 0x80000000#32) ≠ 0#32) :
    PrioPartInv F_cur cv al wc scap ar wstk_l l off sz
      (p + 1) (q + 1) ln (wstk_p.set q (wstk_p[p]'hw_lt)) scr_p := by
  rcases hinv with
    ⟨hq_ge, hq_le, hp_le, hsum, hwpl, hspl, hout, hbin_p, hrem_p, hbuf_p, hbin_nil, hsplit⟩
  have hw0_at : wstk_p[p]? = some (wstk_p[p]'hw_lt) := List.getElem?_eq_getElem hw_lt
  generalize hrem_eq : off + sz - p = rem_n at hrem_p
  cases hrem_p with
  | empty => exact absurd hrem_eq (Nat.sub_ne_zero_of_lt hlt)
  | @large _ _ w0' _ hw0' _ hfl' _ _ _ =>
    exact absurd (Option.some.inj (hw0_at.symm.trans hw0') ▸ hfl') hbin
  | @bin _ rem1 w0' hw0' _ hne_ff hlt_ot hent_ot htail =>
    have hw0_eq : wstk_p[p]'hw_lt = w0' := Option.some.inj (hw0_at.symm.trans hw0')
    let wstk_n := wstk_p.set q (wstk_p[p]'hw_lt)
    have hq_lt : q < wstk_p.length := Nat.lt_of_le_of_lt hq_le hw_lt
    have hpref : WatchSliceOk F_cur cv al ar wstk_n l off (q - off) :=
      watchSliceOk_relocate (fun k hk =>
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_sub_iff_add_lt'.mp hk))) hbin_p
    have hq_add : off + (q - off) = q := Nat.add_sub_of_le hq_ge
    have hq_sub1 : q + 1 - off = q - off + 1 := Nat.sub_add_comm hq_ge
    have hp_sub1 : p + 1 - off = p - off + 1 := Nat.sub_add_comm (Nat.le_trans hq_ge hq_le)
    have hsn := watchSliceOk_snoc_bin hpref (by
      rw [hq_add]; dsimp only [wstk_n]; rw [List.getElem?_set_self hq_lt, hw0_eq])
      (hw0_eq ▸ hbin) hne_ff hlt_ot hent_ot
    have heq_r : rem1 = off + sz - (p + 1) := by
      rw [Nat.sub_add_eq, hrem_eq, Nat.add_sub_cancel]
    have hsum' : (q + 1 - off) + ln = p + 1 - off := by
      rw [hq_sub1, hp_sub1, Nat.add_right_comm, hsum]
    refine ⟨Nat.le_succ_of_le hq_ge, Nat.add_le_add_right hq_le 1, Nat.succ_le_of_lt hlt,
      hsum', List.length_set.trans hwpl, hspl, fun idx hidx => ?_, hq_sub1.symm ▸ hsn,
      heq_r ▸ watchSliceOk_relocate (fun _ _ => List.getElem?_set_ne
        (Nat.ne_of_lt (Nat.lt_of_le_of_lt hq_le (Nat.lt_of_succ_le (Nat.le_add_right _ _)))))
        htail, hbuf_p, ?_, ?_⟩
    · have hne : q ≠ idx := hidx.elim
        (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 hq_ge))
        (fun h2 => Nat.ne_of_lt (Nat.lt_of_le_of_lt hq_le (Nat.lt_of_succ_le h2)))
      rw [List.getElem?_set_ne hne]
      exact hout idx (Or.imp id (Nat.le_trans (Nat.le_succ p)) hidx)
    · have hnil1 : Spec.Arena.arenaWatchLargePairs wstk_n off (q - off) = [] := by
        rw [arenaWatchLargePairs_congr_slice (w2 := wstk_p)
          (fun k hk => List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_sub_iff_add_lt'.mp hk))),
          hbin_nil]
      rw [hq_sub1, arenaWatchLargePairs_append_slice 1 hpref, hnil1, List.nil_append,
        show (1 : Nat) = 0 + 1 by rfl, arenaWatchLargePairs_succ, hq_add]
      have hq_get : wstk_n[q]? = some w0' := by
        dsimp only [wstk_n]; rw [List.getElem?_set_self hq_lt, hw0_eq]
      simp only [hq_get, Option.getD_some, hw0_eq ▸ hbin, ↓reduceIte,
        Spec.Arena.arenaWatchLargePairs]
    · have hp_pairs : Spec.Arena.arenaWatchLargePairs wstk_p p (off + sz - p) =
          Spec.Arena.arenaWatchLargePairs wstk_n (p + 1) (off + sz - (p + 1)) := by
        rw [hrem_eq, arenaWatchLargePairs_succ, hw0', Option.getD_some,
          ite_eq_right (hw0_eq ▸ hbin), ← heq_r]
        exact arenaWatchLargePairs_congr_slice fun _ _ =>
          (List.getElem?_set_ne (Nat.ne_of_lt
            (Nat.lt_of_le_of_lt hq_le (Nat.lt_of_succ_le (Nat.le_add_right _ _))))).symm
      rw [hsplit, hp_pairs]

private theorem prio_part_step_large {F_cur : List (List Nat)} {cv al wc scap : Nat}
    {ar wstk_l : List (BitVec 32)} {l off sz p q ln : Nat}
    {wstk_p scr_p : List (BitVec 32)}
    (hinv : PrioPartInv F_cur cv al wc scap ar wstk_l l off sz p q ln wstk_p scr_p)
    (hend : off + sz ≤ wc) (hlt : p < off + sz) (hsz_le : sz ≤ scap)
    (hw_lt : p < wstk_p.length) (hlg : (wstk_p[p]'hw_lt &&& 0x80000000#32) = 0#32) :
    ∃ (hp1_w : p + 1 < wstk_p.length),
      p + 1 < off + sz ∧ ln + 1 < scr_p.length ∧
      PrioPartInv F_cur cv al wc scap ar wstk_l l off sz (p + 2) q (ln + 2) wstk_p
        ((scr_p.set ln (wstk_p[p]'hw_lt)).set (ln + 1) (wstk_p[p + 1]'hp1_w)) := by
  rcases hinv with
    ⟨hq_ge, hq_le, hp_le, hsum, hwpl, hspl, hout, hbin_p, hrem_p, hbuf_p, hbin_nil, hsplit⟩
  have hw0_at : wstk_p[p]? = some (wstk_p[p]'hw_lt) := List.getElem?_eq_getElem hw_lt
  obtain ⟨rem_n, hrem_eq, hrem_p''⟩ := (⟨off + sz - p, rfl, hrem_p⟩ :
    ∃ rem_n, off + sz - p = rem_n ∧ WatchSliceOk F_cur cv al ar wstk_p l p rem_n)
  cases hrem_p'' with
  | empty => exact absurd hrem_eq (Nat.sub_ne_zero_of_lt hlt)
  | @bin _ _ w0' hw0' hfl' =>
    exact absurd (Option.some.inj (hw0_at.symm.trans hw0') ▸ hlg) hfl'
  | @large _ rem2 w0' cr' hw0' hcr' _ hlt_cr href_cr htail =>
    have hadd : p + (rem2 + 2) = off + sz := hrem_eq ▸ Nat.add_sub_of_le (Nat.le_of_lt hlt)
    have hp2_le : p + 2 ≤ off + sz := hadd ▸ Nat.add_le_add_left (Nat.le_add_left 2 rem2) p
    have hp1_lt : p + 1 < off + sz := Nat.lt_of_succ_le hp2_le
    have hp1_w : p + 1 < wstk_p.length := hwpl.symm ▸ Nat.lt_of_lt_of_le hp1_lt hend
    have hpo_le : p - off + 2 ≤ sz := by
      rw [← Nat.sub_add_comm (Nat.le_trans hq_ge hq_le)]
      have h1 := Nat.sub_le_sub_right hp2_le off
      rwa [Nat.add_sub_cancel_left] at h1
    have hln_le : ln + 2 ≤ sz :=
      Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left ln (q - off)) 2) (hsum ▸ hpo_le)
    have hln1_scr : ln + 1 < scr_p.length :=
      hspl.symm ▸ Nat.lt_of_succ_le (Nat.le_trans hln_le hsz_le)
    have hw0_eq : wstk_p[p]'hw_lt = w0' := Option.some.inj (hw0_at.symm.trans hw0')
    have hcr_eq : wstk_p[p + 1]'hp1_w = cr' := by
      change wstk_p[p + 1]? = some cr' at hcr'
      rw [List.getElem?_eq_getElem hp1_w] at hcr'; exact Option.some.inj hcr'
    let scr_n := (scr_p.set ln (wstk_p[p]'hw_lt)).set (ln + 1) (wstk_p[p + 1]'hp1_w)
    have hsum' : (q - off) + (ln + 2) = p + 2 - off := by
      rw [← Nat.add_assoc, hsum, ← Nat.sub_add_comm (Nat.le_trans hq_ge hq_le)]
    have heq_r : rem2 = off + sz - (p + 2) := by
      rw [Nat.sub_add_eq, hrem_eq, Nat.add_sub_cancel]
    refine ⟨hp1_w, hp1_lt, hln1_scr, hq_ge, Nat.le_trans hq_le (Nat.le_add_right p 2), hp2_le,
      hsum', hwpl, List.length_set.trans (List.length_set.trans hspl),
      fun idx hidx => hout idx (Or.imp id (Nat.le_trans (Nat.le_add_right p 2)) hidx),
      hbin_p, heq_r ▸ htail,
      prio_largeBuf_snoc hbuf_p hln1_scr (hw0_eq ▸ hlg) (hcr_eq ▸ hlt_cr) (hcr_eq ▸ href_cr),
      hbin_nil, ?_⟩
    have hscr_eq : ∀ j < ln, scr_n[j]? = scr_p[j]? := fun j hj => by
      dsimp only [scr_n]
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hj)),
        List.getElem?_set_ne (Nat.ne_of_gt hj)]
    have hbuf_sl : WatchSliceOk F_cur cv al ar scr_n l 0 ln :=
      largeWatchBuf_to_slice hbuf_p fun j hj => by rw [Nat.zero_add]; exact hscr_eq j hj
    have hscr_pre : Spec.Arena.arenaWatchLargePairs scr_n 0 ln =
        Spec.Arena.arenaWatchLargePairs scr_p 0 ln :=
      arenaWatchLargePairs_congr_slice fun j hj => by rw [Nat.zero_add]; exact hscr_eq j hj
    have hscr_n : Spec.Arena.arenaWatchLargePairs scr_n 0 (ln + 2) =
        Spec.Arena.arenaWatchLargePairs scr_p 0 ln ++ [(w0', cr')] := by
      rw [arenaWatchLargePairs_append_slice 2 hbuf_sl, hscr_pre, Nat.zero_add,
        show (2 : Nat) = (0 + 1) + 1 by rfl, arenaWatchLargePairs_succ]
      have hs0 : scr_n[ln]? = some w0' := by
        dsimp only [scr_n]
        rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self ln)),
          List.getElem?_set_self (Nat.lt_of_succ_lt hln1_scr), hw0_eq]
      have hs1 : scr_n[ln + 1]? = some cr' := by
        dsimp only [scr_n]; rw [List.getElem?_set_self (List.length_set.symm ▸ hln1_scr), hcr_eq]
      simp only [hs0, hs1, Option.getD_some, hw0_eq ▸ hlg, ↓reduceIte,
        Spec.Arena.arenaWatchLargePairs]
    have hrem_p_eq : Spec.Arena.arenaWatchLargePairs wstk_p p (off + sz - p) =
        (w0', cr') :: Spec.Arena.arenaWatchLargePairs wstk_p (p + 2) (off + sz - (p + 2)) := by
      rw [hrem_eq, show rem2 + 2 = (rem2 + 1) + 1 from rfl, arenaWatchLargePairs_succ]
      simp only [hw0', hcr', Option.getD_some, hw0_eq ▸ hlg, ↓reduceIte, heq_r]
    rw [hscr_n, List.append_assoc, List.singleton_append, ← hrem_p_eq]
    exact hsplit

private theorem prio_part_large_bad {F_cur : List (List Nat)} {cv al wc scap : Nat}
    {ar wstk_l : List (BitVec 32)} {l off sz p q ln : Nat}
    {wstk_p scr_p : List (BitVec 32)}
    (hinv : PrioPartInv F_cur cv al wc scap ar wstk_l l off sz p q ln wstk_p scr_p)
    (hlt : p < off + sz) (hw_lt : p < wstk_p.length)
    (hlg : (wstk_p[p]'hw_lt &&& 0x80000000#32) = 0#32) (hge : off + sz ≤ p + 1) : False := by
  rcases hinv with ⟨_, _, _, _, _, _, _, _, hrem_p, _, _, _⟩
  have hw0_at : wstk_p[p]? = some (wstk_p[p]'hw_lt) := List.getElem?_eq_getElem hw_lt
  obtain ⟨rem_n, hrem_eq, hrem_p''⟩ := (⟨off + sz - p, rfl, hrem_p⟩ :
    ∃ rem_n, off + sz - p = rem_n ∧ WatchSliceOk F_cur cv al ar wstk_p l p rem_n)
  cases hrem_p'' with
  | empty => exact absurd hrem_eq (Nat.sub_ne_zero_of_lt hlt)
  | @bin _ _ w0' hw0' hfl' => exact absurd (Option.some.inj (hw0_at.symm.trans hw0') ▸ hlg) hfl'
  | @large _ rem2 =>
    have hadd : p + (rem2 + 2) = off + sz := hrem_eq ▸ Nat.add_sub_of_le (Nat.le_of_lt hlt)
    exact Nat.not_lt_of_ge hge
      (Nat.lt_of_succ_le (hadd ▸ Nat.add_le_add_left (Nat.le_add_left 2 rem2) p))

private theorem prio_copy_post {F_cur : List (List Nat)} {cv al wl wc scap : Nat}
    {ar wvec wstk_l wstk_p wstk_k scr_p : List (BitVec 32)} {l off sz q ln : Nat}
    (hl : l < 2 * cv) (hwat : WatchesInv F_cur cv al wl ar wvec wstk_l)
    (hoff : off = watchOff wvec l) (hsz : sz = watchSize wvec l)
    (hinv_end : PrioPartInv F_cur cv al wc scap ar wstk_l l off sz (off + sz) q ln wstk_p scr_p)
    (hout_k : ∀ idx, idx < off ∨ off + sz ≤ idx → wstk_k[idx]? = wstk_l[idx]?)
    (hpref_k : ∀ idx, off ≤ idx → idx < q → wstk_k[idx]? = wstk_p[idx]?)
    (hcp_k : ∀ j < ln, wstk_k[q + j]? = scr_p[j]?) :
    WatchesInv F_cur cv al wl ar wvec wstk_k ∧
    ∀ l2 < 2 * cv,
      Spec.Arena.arenaWatchLargePairs wstk_k (watchOff wvec l2) (watchSize wvec l2) =
        Spec.Arena.arenaWatchLargePairs wstk_l (watchOff wvec l2) (watchSize wvec l2) := by
  rcases hinv_end with ⟨hq_ge, _, _, hsum, _, _, _, hbin_p, _, hbuf_p, hbin_nil, hsplit⟩
  have hq_add : off + (q - off) = q := Nat.add_sub_of_le hq_ge
  have hsz_add : (q - off) + ln = sz := by rwa [Nat.add_sub_cancel_left] at hsum
  have hbin_k : WatchSliceOk F_cur cv al ar wstk_k l off (q - off) :=
    watchSliceOk_relocate (fun j hj =>
      hpref_k (off + j) (Nat.le_add_right off j) (Nat.lt_sub_iff_add_lt'.mp hj)) hbin_p
  have hlg_k : WatchSliceOk F_cur cv al ar wstk_k l q ln :=
    largeWatchBuf_to_slice hbuf_p hcp_k
  have hwa := watchSliceOk_append hbin_k (by rwa [hq_add])
  rw [hsz_add, hoff, hsz] at hwa
  have hlarge_l : Spec.Arena.arenaWatchLargePairs wstk_k (watchOff wvec l) (watchSize wvec l) =
      Spec.Arena.arenaWatchLargePairs wstk_l (watchOff wvec l) (watchSize wvec l) := by
    rw [← hoff, ← hsz]
    conv => lhs; rw [← hsz_add]
    rw [arenaWatchLargePairs_append_slice ln hbin_k, hq_add]
    have h1 : Spec.Arena.arenaWatchLargePairs wstk_k off (q - off) = [] := by
      rw [arenaWatchLargePairs_congr_slice (w2 := wstk_p) (fun j hj =>
        hpref_k (off + j) (Nat.le_add_right off j) (Nat.lt_sub_iff_add_lt'.mp hj)), hbin_nil]
    have h2 : Spec.Arena.arenaWatchLargePairs wstk_k q ln =
        Spec.Arena.arenaWatchLargePairs scr_p 0 ln :=
      arenaWatchLargePairs_congr_slice fun j hj => by rw [Nat.zero_add]; exact hcp_k j hj
    rw [Nat.sub_self] at hsplit
    simpa only [h1, h2, List.nil_append, List.append_nil,
      Spec.Arena.arenaWatchLargePairs] using hsplit.symm
  exact ⟨prio_replace_slice_watches hwat hl (hoff ▸ hsz ▸ hout_k) hwa,
    prio_replace_slice_largePairs hwat hl (hoff ▸ hsz ▸ hout_k) hlarge_l⟩

/-! ## 2. Factored Inner Partition + Copy WP & Main Soundness Theorem -/

private def PrioLitPost (hp : BitVec 64) (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat)
    (ar wvec wstk_l : List (BitVec 32)) (R : Mem 64 → Prop)
    (st : Bool × List (BitVec 32) × List (BitVec 32)) (mn : Mem 64) : Prop :=
  PrioMem hp h wvec st.2.1 st.2.2 R mn ∧
  st.2.1.length = h.wcap.toNat ∧ st.2.2.length = h.scratch_cap.toNat ∧
  WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar wvec st.2.1 ∧
  ∀ l2 < 2 * h.cur_vars.toNat,
    Spec.Arena.arenaWatchLargePairs st.2.1 (watchOff wvec l2) (watchSize wvec l2) =
      Spec.Arena.arenaWatchLargePairs wstk_l (watchOff wvec l2) (watchSize wvec l2)

/-- WP soundness proof for `kissat_prioritize_binaries` against
`Spec.Watch.prioritizeBinariesSpec`. -/
public theorem kissat_prioritize_binaries_wp (Γ : Env) :
    ∀ a m Q X, prioritizeBinariesSpec a m Q X →
      Func.wp Γ kissat_prioritize_binaries_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, alen, ar, vs, R, hb, hlen, _, hwat, hm0, hQ⟩
  have hmem0 := prioMem_of_arrSet hm0; clear hm0
  have hmx : h.max_vars.toNat < 2 * 2 ^ 28 := hb.hdr.max_vars_lt
  have hwc : h.wcap.toNat < 2 * 2 ^ 28 := hb.hdr.wcap_lt
  have hcv := hb.hdr.cur_vars_le; have hwle := hb.hdr.wlen_le
  have hwv : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hwl : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hscl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have h2cv64 : 2 * h.cur_vars.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) (pr_4mv_lt64 hmx))
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := wt_bv64_shl1 h2cv64
  dsimp only [Func.wp, kissat_prioritize_binaries_body, Prod.fst, Prod.snd]
  refine pr_ld_hdr (by decide) h.slice_cur_vars hmem0 <| pr_shl1 <|
    pr_ld_hdr (by decide) h.slice_watch_vec hmem0 <|
    pr_ld_hdr (by decide) h.slice_watch_stk hmem0 <|
    pr_ld_hdr (by decide) h.slice_scratch_buf hmem0 <|
    pr_ld_hdr (by decide) h.slice_scratch_cap hmem0 ?_
  refine wp_while_state (ts := [.bool, i64])
    (α := Bool × Nat × List (BitVec 32) × List (BitVec 32))
    (fun st => (st.1, BitVec.ofNat 64 st.2.1, ()))
    (fun st => 2 * h.cur_vars.toNat - st.2.1)
    (fun st ml =>
      PrioMem hp h vs.watch_vec st.2.2.1 st.2.2.2 R ml ∧
      st.2.1 ≤ 2 * h.cur_vars.toNat ∧ st.2.2.1.length = h.wcap.toNat ∧
      st.2.2.2.length = h.scratch_cap.toNat ∧
      WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec st.2.2.1 ∧
      ∀ l2 < 2 * h.cur_vars.toNat,
        Spec.Arena.arenaWatchLargePairs st.2.2.1 (watchOff vs.watch_vec l2)
          (watchSize vs.watch_vec l2) =
          Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l2)
            (watchSize vs.watch_vec l2))
    (fun _ hJ => head_wp_jump rfl rfl <| hJ (true, 0, vs.watch_stk, vs.scratch_buf) m0
      ⟨hmem0, Nat.zero_le _, hwl, hscl, hwat, fun _ _ => rfl⟩) ?_
  rintro J ⟨ok_l, l, wstk_l, scr_l⟩ ml ⟨hml, hl_le, hwll, hspl, hwat_l, hlg_l⟩ ih
  rw [Blocks.get_here]
  have hl_n : (BitVec.ofNat 64 l).toNat = l := wt_bv64_ofNat (Nat.lt_of_le_of_lt hl_le h2cv64)
  refine pr_jnz_ult rfl rfl (fun hc_lt => ?_) (fun hc_ge => ?_)
  · have hl_lt : l < 2 * h.cur_vars.toNat := hl_n ▸ hnlits ▸ hc_lt
    have h2l1_4m := pr_2l1_lt_4mv hl_lt hcv
    have h2l1_64 := Nat.lt_trans h2l1_4m (pr_4mv_lt64 hmx)
    have hwv1 : 2 * l + 1 < vs.watch_vec.length := hwv.symm ▸ h2l1_4m
    have hwv0 : 2 * l < vs.watch_vec.length := Nat.lt_of_succ_lt hwv1
    have h2l_n : (BitVec.ofNat 64 l <<< (1 : Nat)).toNat = 2 * l := by
      rw [wt_bv64_shl1 (hl_n.symm ▸ Nat.lt_of_succ_lt h2l1_64), hl_n]
    have h2l1_n : (BitVec.ofNat 64 l <<< (1 : Nat) + 1#64).toNat = 2 * l + 1 := by
      rw [pr_add_toNat (h2l_n.symm ▸ h2l1_64), h2l_n]; rfl
    let off := watchOff vs.watch_vec l; let sz := watchSize vs.watch_vec l
    have hoff_eq : off = (vs.watch_vec[2 * l]'hwv0).toNat := by
      unfold off watchOff; rw [List.getElem?_eq_getElem hwv0, Option.getD_some]
    have hsz_eq : sz = (vs.watch_vec[2 * l + 1]'hwv1).toNat := by
      unfold sz watchSize; rw [List.getElem?_eq_getElem hwv1, Option.getD_some]
    have hbd_le : off + sz ≤ h.wlen.toNat := hwat_l.layout.bounds l hl_lt
    have hbd_wc : off + sz ≤ h.wcap.toNat := Nat.le_trans hbd_le hwle
    have hbd64 : off + sz < 2 ^ 64 := pr_lt29_lt64 (Nat.lt_of_le_of_lt hbd_wc hwc)
    refine pr_shl1 <| pr_ld_wvec h2l_n hwv0 hml <| head_wp_zext rfl (by decide) <|
      pr_shl1 <| head_wp_add rfl rfl <| pr_ld_wvec h2l1_n hwv1 hml <|
      head_wp_zext rfl (by decide) ?_
    refine wp_join_state1 (t := .bool) (α := Bool × List (BitVec 32) × List (BitVec 32))
      (fun st => st.1) (PrioLitPost hp h F_cur alen ar vs.watch_vec wstk_l R) ?_ ?_
    · rintro _ ⟨all_p, wstk_n, scr_n⟩ mn ⟨hmn, hwln, hspn, hwat_n, hlg_n⟩
      rw [Blocks.get_here]
      exact head_wp_add rfl rfl <|
        head_wp_jump rfl (congrArg (fun a => (all_p, a, ())) (pr_add_ofNat l 1)) <|
        ih (all_p, l + 1, wstk_n, scr_n) mn (Nat.sub_lt_sub_left hl_lt (Nat.lt_succ_self l))
          ⟨hmn, Nat.succ_le_of_lt hl_lt, hwln, hspn, hwat_n,
            fun l2 hl2 => (hlg_n l2 hl2).trans (hlg_l l2 hl2)⟩
    · intro Js hJs
      refine pr_jnz_ugt rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl <|
        hJs (ok_l, wstk_l, scr_l) ml ⟨hml, hwll, hspl, hwat_l, fun _ _ => rfl⟩)
      refine wp_join_state1 (t := .bool) (α := Bool × List (BitVec 32) × List (BitVec 32))
        (fun st => st.1) (PrioLitPost hp h F_cur alen ar vs.watch_vec wstk_l R)
        (fun _ st mn hst => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs st mn hst)) ?_
      intro Js1 hJs1
      refine pr_jnz_ugt rfl rfl (fun _ => head_wp_jump rfl rfl <|
        hJs1 (false, wstk_l, scr_l) ml ⟨hml, hwll, hspl, hwat_l, fun _ _ => rfl⟩) (fun hsz_le => ?_)
      have hsz_cap : sz ≤ h.scratch_cap.toNat := by
        rw [hsz_eq]; exact wt_bv32_setWidth64 _ ▸ hsz_le
      have hoff_bv : (vs.watch_vec[2 * l]'hwv0).setWidth 64 = BitVec.ofNat 64 off :=
        BitVec.eq_of_toNat_eq ((wt_bv32_setWidth64 _).trans <| hoff_eq.symm.trans
          (wt_bv64_ofNat (Nat.lt_of_le_of_lt (Nat.le_add_right off sz) hbd64)).symm)
      have hend_n : ((vs.watch_vec[2 * l]'hwv0).setWidth 64 +
          (vs.watch_vec[2 * l + 1]'hwv1).setWidth 64).toNat = off + sz := by
        have hlt64 : ((vs.watch_vec[2 * l]'hwv0).setWidth 64).toNat +
            ((vs.watch_vec[2 * l + 1]'hwv1).setWidth 64).toNat < 2 ^ 64 := by
          rw [wt_bv32_setWidth64, wt_bv32_setWidth64, ← hoff_eq, ← hsz_eq]; exact hbd64
        rw [pr_add_toNat hlt64, wt_bv32_setWidth64, wt_bv32_setWidth64, ← hoff_eq, ← hsz_eq]
      refine head_wp_add rfl rfl ?_
      refine wp_while_state (ts := [i64, i64, i64])
        (α := Nat × Nat × Nat × List (BitVec 32) × List (BitVec 32))
        (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, BitVec.ofNat 64 st.2.2.1, ()))
        (fun st => off + sz - st.1)
        (fun st mp => PrioMem hp h vs.watch_vec st.2.2.2.1 st.2.2.2.2 R mp ∧
          PrioPartInv F_cur h.cur_vars.toNat alen h.wcap.toNat h.scratch_cap.toNat ar wstk_l l
            off sz st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2)
        (fun _ hJp => head_wp_jump rfl (congrArg (fun a => (a, a, 0#64, ())) hoff_bv) <|
          hJp (off, off, 0, wstk_l, scr_l) ml ⟨hml, Nat.le_refl _, Nat.le_refl _,
            Nat.le_add_right _ _, by rw [Nat.sub_self, Nat.add_zero], hwll, hspl, fun _ _ => rfl,
            by rw [Nat.sub_self]; exact .empty,
            by rw [Nat.add_sub_cancel_left]; exact hwat_l.slices l hl_lt,
            ⟨rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩,
            by rw [Nat.sub_self]; rfl,
            by rw [Nat.add_sub_cancel_left]; rfl⟩) ?_
      rintro Jp ⟨p, q, ln, wstk_p, scr_p⟩ mp ⟨hmp, hinv_p⟩ ihp
      rw [Blocks.get_here]; dsimp only at hmp hinv_p ⊢
      have hp_le := hinv_p.2.2.1
      have hp_n : (BitVec.ofNat 64 p).toNat = p := wt_bv64_ofNat (Nat.lt_of_le_of_lt hp_le hbd64)
      refine pr_jnz_ult rfl rfl (fun hp_ult => ?_) (fun hp_uge => ?_)
      · have hp_lt : p < off + sz := hp_n ▸ hend_n ▸ hp_ult
        have hq_ge := hinv_p.1; have hq_le := hinv_p.2.1
        have hwpl := hinv_p.2.2.2.2.1
        have hp_w : p < wstk_p.length := hwpl.symm ▸ Nat.lt_of_lt_of_le hp_lt hbd_wc
        have hq_w : q < wstk_p.length := Nat.lt_of_le_of_lt hq_le hp_w
        have hq_n : (BitVec.ofNat 64 q).toNat = q :=
          wt_bv64_ofNat (Nat.lt_of_le_of_lt (Nat.le_trans hq_le hp_le) hbd64)
        refine pr_ld_wstk hp_n hp_w hmp <| head_wp_add rfl rfl ?_
        refine wp_join_state (ts := [i64, i64, i64])
          (α := Nat × Nat × Nat × List (BitVec 32) × List (BitVec 32))
          (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, BitVec.ofNat 64 st.2.2.1, ()))
          (fun st ma => p < st.1 ∧ PrioMem hp h vs.watch_vec st.2.2.2.1 st.2.2.2.2 R ma ∧
            PrioPartInv F_cur h.cur_vars.toNat alen h.wcap.toNat h.scratch_cap.toNat ar wstk_l l
              off sz st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2)
          (fun _ st ma ⟨hgt, hma, hinva⟩ => by
            rw [Blocks.get_here]
            exact head_wp_jump rfl rfl <| ihp st ma (Nat.sub_lt_sub_left hp_lt hgt) ⟨hma, hinva⟩) ?_
        intro Ja hJa
        refine pr_jnz_and_ne0 (fun hbin => ?_) (fun hlg => ?_)
        · refine pr_st_wstk (v := .var (wstk_p[p]'hp_w)) hq_n hq_w hmp fun m1 hm1 =>
            head_wp_add rfl rfl <| head_wp_jump rfl
              (by exact Prod.ext (pr_add_ofNat p 1) (Prod.ext (pr_add_ofNat q 1) rfl)) <|
            hJa (p + 1, q + 1, ln, wstk_p.set q (wstk_p[p]'hp_w), scr_p) m1
              ⟨Nat.lt_succ_self p, hm1, prio_part_step_bin hinv_p hp_lt hp_w hbin⟩
        · refine wp_join_state (ts := [i64, i64]) (α := Nat × Nat × List (BitVec 32))
            (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
            (fun st mb => p < st.1 ∧ PrioMem hp h vs.watch_vec wstk_p st.2.2 R mb ∧
              PrioPartInv F_cur h.cur_vars.toNat alen h.wcap.toNat h.scratch_cap.toNat ar wstk_l l
                off sz st.1 q st.2.1 wstk_p st.2.2)
            (fun _ st mb ⟨hgt, hmb, hinvb⟩ => by
              rw [Blocks.get_here]
              exact head_wp_jump rfl rfl <| hJa (st.1, q, st.2.1, wstk_p, st.2.2) mb
                ⟨hgt, hmb, hinvb⟩) ?_
          intro Jb hJb
          have hp1_n : (BitVec.ofNat 64 p + 1#64).toNat = p + 1 := by
            rw [pr_add_ofNat p 1,
              wt_bv64_ofNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hp_lt) hbd64)]
          refine pr_jnz_ult rfl rfl (fun _ => ?_) (fun hge =>
            False.elim (prio_part_large_bad hinv_p hp_lt hp_w hlg (hp1_n ▸ hend_n ▸ hge)))
          obtain ⟨hp1_w, hp1_lt, hln1_scr, hstep⟩ :=
            prio_part_step_large hinv_p hbd_wc hp_lt hsz_cap hp_w hlg
          have hln_le : ln + 1 < 2 ^ 64 :=
            Nat.lt_trans (Nat.lt_of_lt_of_le hln1_scr (Nat.le_of_eq hinv_p.2.2.2.2.2.1))
              (pr_lt29_lt64 (Nat.lt_trans hb.scratch_cap_lt
                (by decide : dimacsBound < 2 * 2 ^ 28)))
          have hln0_n : (BitVec.ofNat 64 ln).toNat = ln := wt_bv64_ofNat (Nat.lt_of_succ_lt hln_le)
          have hln1_n : (BitVec.ofNat 64 ln + 1#64).toNat = ln + 1 := by
            rw [pr_add_ofNat ln 1, wt_bv64_ofNat hln_le]
          refine pr_ld_wstk hp1_n hp1_w hmp <| head_wp_add rfl rfl <|
            pr_st_scr (v := .var (wstk_p[p]'hp_w)) hln0_n (Nat.lt_of_succ_lt hln1_scr) hmp
              fun m1 hm1 => head_wp_add rfl rfl <|
            pr_st_scr (v := .var (wstk_p[p + 1]'hp1_w)) hln1_n (List.length_set.symm ▸ hln1_scr) hm1
              fun m2 hm2 => head_wp_add rfl rfl <| head_wp_jump rfl
              (by exact Prod.ext (pr_add1_add1 p) (Prod.ext (pr_add_ofNat ln 2) rfl)) <|
            hJb (p + 2, ln + 2, (scr_p.set ln (wstk_p[p]'hp_w)).set (ln + 1) (wstk_p[p + 1]'hp1_w))
              m2 ⟨Nat.lt_add_of_pos_right (by decide), hm2, hstep⟩
      · have hp_eq : p = off + sz := Nat.le_antisymm hp_le (hp_n ▸ hend_n ▸ hp_uge)
        subst hp_eq
        have hq_ge := hinv_p.1; have hq_le := hinv_p.2.1; have hsum := hinv_p.2.2.2.1
        have hwpl := hinv_p.2.2.2.2.1; have hspl_p := hinv_p.2.2.2.2.2.1
        have hout_p := hinv_p.2.2.2.2.2.2.1
        have hsz_add : (q - off) + ln = sz := by rwa [Nat.add_sub_cancel_left] at hsum
        have hln_le_sz : ln ≤ sz := hsz_add ▸ Nat.le_add_left ln (q - off)
        have hq_ln_eq : q + ln = off + sz := by
          rw [← Nat.add_sub_of_le hq_ge, Nat.add_assoc, hsz_add]
        have hln64 : ln < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.le_trans hln_le_sz (Nat.le_add_left sz off)) hbd64
        have hln_n : (BitVec.ofNat 64 ln).toNat = ln := wt_bv64_ofNat hln64
        refine wp_while_state1 (t := i64) (α := Nat × List (BitVec 32))
          (fun st => BitVec.ofNat 64 st.1) (fun st => ln - st.1)
          (fun st mk => PrioMem hp h vs.watch_vec st.2 scr_p R mk ∧
            st.1 ≤ ln ∧ st.2.length = h.wcap.toNat ∧
            (∀ idx, idx < off ∨ off + sz ≤ idx → st.2[idx]? = wstk_l[idx]?) ∧
            (∀ idx, off ≤ idx → idx < q → st.2[idx]? = wstk_p[idx]?) ∧
            (∀ j < st.1, st.2[q + j]? = scr_p[j]?))
          (fun _ hJk => head_wp_jump rfl rfl <|
            hJk (0, wstk_p) mp ⟨hmp, Nat.zero_le _, hwpl, hout_p, fun _ _ _ => rfl,
              fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩) ?_
        rintro Jk ⟨k, wstk_k⟩ mk ⟨hmk, hk_le, hwkl, hout_k, hpref_k, hcp_k⟩ ihk
        rw [Blocks.get_here]; dsimp only at hmk hk_le hwkl hout_k hpref_k hcp_k ⊢
        have hk_n : (BitVec.ofNat 64 k).toNat = k := wt_bv64_ofNat (Nat.lt_of_le_of_lt hk_le hln64)
        refine pr_jnz_ult rfl rfl (fun hk_ult => ?_) (fun hk_uge => ?_)
        · have hk_lt : k < ln := hk_n ▸ hln_n ▸ hk_ult
          have hk_scr : k < scr_p.length :=
            hspl_p.symm ▸ Nat.lt_of_lt_of_le hk_lt (Nat.le_trans hln_le_sz hsz_cap)
          have hqk_end : q + k < off + sz := hq_ln_eq ▸ Nat.add_lt_add_left hk_lt q
          have hqk_w : q + k < wstk_k.length := hwkl.symm ▸ Nat.lt_of_lt_of_le hqk_end hbd_wc
          have hqk_n : (BitVec.ofNat 64 q + BitVec.ofNat 64 k).toNat = q + k := by
            rw [pr_add_ofNat q k, wt_bv64_ofNat (Nat.lt_trans hqk_end hbd64)]
          refine head_wp_add rfl rfl <| pr_ld_scr hk_n hk_scr hmk <|
            pr_st_wstk (v := .var (scr_p[k]'hk_scr)) hqk_n hqk_w hmk fun m1 hm1 =>
            head_wp_add rfl rfl <| head_wp_jump rfl (congrArg (·, ()) (pr_add_ofNat k 1)) <|
            ihk (k + 1, wstk_k.set (q + k) (scr_p[k]'hk_scr)) m1
              (Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self k))
              ⟨hm1, Nat.succ_le_of_lt hk_lt, List.length_set.trans hwkl,
                fun idx hidx => by
                  have hne : q + k ≠ idx := hidx.elim
                    (fun h1 => Nat.ne_of_gt
                      (Nat.lt_of_lt_of_le h1 (Nat.le_trans hq_ge (Nat.le_add_right q k))))
                    (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le hqk_end h2))
                  rw [List.getElem?_set_ne hne]; exact hout_k idx hidx,
                fun idx hi1 hi2 => by
                  rw [List.getElem?_set_ne
                    (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi2 (Nat.le_add_right q k)))]
                  exact hpref_k idx hi1 hi2,
                fun j hj => by
                  by_cases hje : j = k
                  · subst hje; rw [List.getElem?_set_self hqk_w, List.getElem?_eq_getElem hk_scr]
                  · rw [List.getElem?_set_ne (fun he => hje (Nat.add_left_cancel he).symm)]
                    exact hcp_k j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hje)⟩
        · have hk_eq : k = ln := Nat.le_antisymm hk_le (hk_n ▸ hln_n ▸ hk_uge)
          subst hk_eq
          have hcp := prio_copy_post hl_lt hwat_l rfl rfl hinv_p hout_k hpref_k hcp_k
          exact head_wp_jump rfl rfl <| hJs1 (ok_l, wstk_k, scr_p) mk
            ⟨hmk, hwkl, hspl_p, hcp.1, hcp.2⟩
  · have hl_eq : l = 2 * h.cur_vars.toNat := Nat.le_antisymm hl_le (hl_n ▸ hnlits ▸ hc_ge)
    subst hl_eq
    have hlen' : ArrLensOk h prioBinArrs ((vs.set .watch_stk wstk_l).set .scratch_buf scr_l) :=
      wt_arrLensOk_set (wt_arrLensOk_set hlen hwll) hspl
    exact head_wp_ret rfl <| hQ ok_l wstk_l scr_l ml hlen' hwat_l hlg_l (prioMem_to_arrSet hml)

end LeanQbe.T.Examples.Kissat.Proofs.Watch
