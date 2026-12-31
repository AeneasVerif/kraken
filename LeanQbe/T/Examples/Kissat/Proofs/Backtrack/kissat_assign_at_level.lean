/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Basic
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_assign_at_level`

(`Proofs/Backtrack/kissat_assign_at_level.lean`, `0` `Proof.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Backtrack

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Src.Backtrack LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure `Nat`/`BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem as_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h
private theorem as_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat :=
  Common.bv32_setWidth64_toNat x
private theorem as_shr1 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem as_xor1 (x : BitVec 32) : (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  rw [BitVec.toNat_xor]; rfl
private theorem as_sw32 (x : BitVec 64) : x.setWidth 32 = BitVec.ofNat 32 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
private theorem as_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem as_addr1 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change idx.toNat = (BitVec.ofNat 64 (1 * n)).toNat
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt]
private theorem as_lt_2cv {n cv : Nat} (h : n / 2 < cv) : n < 2 * cv := by
  have h1 : 2 * (n / 2) + 2 ≤ 2 * cv := by
    have := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at this; exact this
  have h2 : n < 2 * (n / 2) + 2 :=
    calc n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      _ < 2 * (n / 2) + 2 := Nat.add_lt_add_left (Nat.mod_lt n (by decide)) _
  exact Nat.lt_of_lt_of_le h2 h1
private theorem as_hdr_repack (h : FullHdr) (unass' unfl' te' : BitVec 64) :
    ((h.set_unassigned unass').set_unflushed unfl').set_trail_end te' =
      ((h.set_trail_end te').set_unassigned unass').set_unflushed unfl' := by cases h; rfl
private theorem as_hdr_lvl0_repack (h : FullHdr) (u0 unass' qsi' qss' qf' ql' hl' : BitVec 64) :
    ((((((((h.set_unassigned u0).set_unassigned unass').set_q_search_idx qsi').set_q_search_stamp
      qss').set_q_first qf').set_q_last ql').set_heap_len hl').set_unflushed
      (h.unflushed + 1#64)).set_trail_end (h.trail_end + 1#64) =
    assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl' := by cases h; rfl

private def AsMem (p : BitVec 64) (h0 h : FullHdr) (vals ph : List (BitVec 8))
    (fl lvl rsns trl tpos : List (BitVec 32)) (F : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h0.At p) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.phases ph ⋆
    array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆
    array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
    array (t := i32) h.trail_pos tpos ⋆ F) m

private theorem as_cfg_mem {p : BitVec 64} {h0 h : FullHdr} (hcfg : h0.cfg = h.cfg)
    (vals ph : List (BitVec 8)) (fl lvl rsns trl tpos : List (BitVec 32)) (F : Mem 64 → Prop) :
    (AssignMem p h0 vals ph fl lvl rsns trl tpos ⋆ F) =
      AsMem p h0 h vals ph fl lvl rsns trl tpos F := by
  funext m; dsimp only [AssignMem, AsMem]
  rw [show h0.values = h.values from congrArg (·.values) hcfg,
    show h0.phases = h.phases from congrArg (·.phases) hcfg,
    show h0.flags = h.flags from congrArg (·.flags) hcfg,
    show h0.level = h.level from congrArg (·.level) hcfg,
    show h0.reason = h.reason from congrArg (·.reason) hcfg,
    show h0.trail = h.trail from congrArg (·.trail) hcfg,
    show h0.trail_pos = h.trail_pos from congrArg (·.trail_pos) hcfg]

private theorem as_deact_extra_cfg {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    (qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64)) :
    AssignDeactExtraMem h1 qp qn qs hp ps sc = AssignDeactExtraMem h2 qp qn qs hp ps sc := by
  dsimp only [AssignDeactExtraMem]
  rw [show h1.q_prev = h2.q_prev from congrArg (·.q_prev) hcfg,
    show h1.q_next = h2.q_next from congrArg (·.q_next) hcfg,
    show h1.q_stamp = h2.q_stamp from congrArg (·.q_stamp) hcfg,
    show h1.heap = h2.heap from congrArg (·.heap) hcfg,
    show h1.pos = h2.pos from congrArg (·.pos) hcfg,
    show h1.score = h2.score from congrArg (·.score) hcfg]

private theorem as_hdr_iff (p : BitVec 64) (h0 h : FullHdr) (vals ph : List (BitVec 8))
    (fl lvl rsns trl tpos : List (BitVec 32)) (F : Mem 64 → Prop) :
    AsMem p h0 h vals ph fl lvl rsns trl tpos F =
    (Eq (h0.At p) ⋆ (array (t := i8) h.values vals ⋆ array (t := i8) h.phases ph ⋆
      array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.trail_pos tpos ⋆ F)) := by funext m; simp only [AsMem, sep_assoc]
private theorem as_vals_iff (p : BitVec 64) (h0 h : FullHdr) (vals ph : List (BitVec 8))
    (fl lvl rsns trl tpos : List (BitVec 32)) (F : Mem 64 → Prop) :
    AsMem p h0 h vals ph fl lvl rsns trl tpos F =
    (array (t := i8) h.values vals ⋆ (Eq (h0.At p) ⋆ array (t := i8) h.phases ph ⋆
      array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.trail_pos tpos ⋆ F)) := by
  funext m; dsimp only [AsMem]
  rw [sep_comm (Eq (h0.At p)) (array (t := i8) h.values vals)]; simp only [sep_assoc]
private theorem as_ph_iff (p : BitVec 64) (h0 h : FullHdr) (vals ph : List (BitVec 8))
    (fl lvl rsns trl tpos : List (BitVec 32)) (F : Mem 64 → Prop) :
    AsMem p h0 h vals ph fl lvl rsns trl tpos F =
    (array (t := i8) h.phases ph ⋆ (Eq (h0.At p) ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.trail_pos tpos ⋆ F)) := by
  funext m; dsimp only [AsMem]
  rw [sep_comm (Eq (h0.At p) ⋆ array (t := i8) h.values vals) (array (t := i8) h.phases ph)]
  simp only [sep_assoc]
private theorem as_fl_iff (p : BitVec 64) (h0 h : FullHdr) (vals ph : List (BitVec 8))
    (fl lvl rsns trl tpos : List (BitVec 32)) (F : Mem 64 → Prop) :
    AsMem p h0 h vals ph fl lvl rsns trl tpos F =
    (array (t := i32) h.flags fl ⋆ (Eq (h0.At p) ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.phases ph ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.trail_pos tpos ⋆ F)) := by
  funext m; dsimp only [AsMem]
  rw [sep_comm (Eq (h0.At p) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.phases ph)
      (array (t := i32) h.flags fl)]; simp only [sep_assoc]
private theorem as_lvl_iff (p : BitVec 64) (h0 h : FullHdr) (vals ph : List (BitVec 8))
    (fl lvl rsns trl tpos : List (BitVec 32)) (F : Mem 64 → Prop) :
    AsMem p h0 h vals ph fl lvl rsns trl tpos F =
    (array (t := i32) h.level lvl ⋆ (Eq (h0.At p) ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.phases ph ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.trail_pos tpos ⋆ F)) := by
  funext m; dsimp only [AsMem]
  rw [sep_comm (Eq (h0.At p) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.phases ph ⋆
      array (t := i32) h.flags fl) (array (t := i32) h.level lvl)]; simp only [sep_assoc]
private theorem as_rsns_iff (p : BitVec 64) (h0 h : FullHdr) (vals ph : List (BitVec 8))
    (fl lvl rsns trl tpos : List (BitVec 32)) (F : Mem 64 → Prop) :
    AsMem p h0 h vals ph fl lvl rsns trl tpos F =
    (array (t := i32) h.reason rsns ⋆ (Eq (h0.At p) ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.phases ph ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆ F)) := by
  funext m; dsimp only [AsMem]
  rw [sep_comm (Eq (h0.At p) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.phases ph ⋆
      array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl)
      (array (t := i32) h.reason rsns)]; simp only [sep_assoc]
private theorem as_trl_iff (p : BitVec 64) (h0 h : FullHdr) (vals ph : List (BitVec 8))
    (fl lvl rsns trl tpos : List (BitVec 32)) (F : Mem 64 → Prop) :
    AsMem p h0 h vals ph fl lvl rsns trl tpos F =
    (array (t := i32) h.trail trl ⋆ (Eq (h0.At p) ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.phases ph ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail_pos tpos ⋆ F)) := by
  funext m; dsimp only [AsMem]
  rw [sep_comm (Eq (h0.At p) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.phases ph ⋆
      array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns)
      (array (t := i32) h.trail trl)]; simp only [sep_assoc]
private theorem as_tpos_iff (p : BitVec 64) (h0 h : FullHdr) (vals ph : List (BitVec 8))
    (fl lvl rsns trl tpos : List (BitVec 32)) (F : Mem 64 → Prop) :
    AsMem p h0 h vals ph fl lvl rsns trl tpos F =
    (array (t := i32) h.trail_pos tpos ⋆ (Eq (h0.At p) ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.phases ph ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆ F)) := by
  funext m; dsimp only [AsMem]
  rw [sep_comm (Eq (h0.At p) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.phases ph ⋆
      array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.trail trl) (array (t := i32) h.trail_pos tpos)]; simp only [sep_assoc]

private theorem as_deact_iff {p : BitVec 64} {h0 h : FullHdr} (hcfg : h0.cfg = h.cfg)
    (vals ph : List (BitVec 8)) (fl lvl rsns trl tpos qp qn qs hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) (R : Mem 64 → Prop) :
    AsMem p h0 h vals ph fl lvl rsns trl tpos (AssignDeactExtraMem h qp qn qs hp ps sc ⋆ R) =
    (deactivateMem p h0 vals fl qp qn qs hp ps sc ⋆
      (array (t := i8) h.phases ph ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
        array (t := i32) h.trail_pos tpos ⋆ R)) := by
  funext m
  have hde := as_deact_extra_cfg hcfg qp qn qs hp ps sc
  dsimp only [AsMem, deactivateMem, AssignDeactExtraMem] at hde ⊢
  rw [show h0.values = h.values from congrArg (·.values) hcfg,
    show h0.flags = h.flags from congrArg (·.flags) hcfg, ← hde]
  simp only [sep_assoc]
  have hsw : ∀ (A B C : Mem 64 → Prop), (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := fun A B C => by
    rw [← sep_assoc A B C, sep_comm A B, sep_assoc]
  rw [hsw (array (t := i8) h.phases ph) (array (t := i32) h.flags fl)]
  let Ph := array (t := i8) h.phases ph
  let L := array (t := i32) h.level lvl; let Rs := array (t := i32) h.reason rsns
  let Tr := array (t := i32) h.trail trl; let Tp := array (t := i32) h.trail_pos tpos
  let Qp := array (t := i32) h0.q_prev qp; let Qn := array (t := i32) h0.q_next qn
  let Qs := array (t := i32) h0.q_stamp qs; let Hp := array (t := i32) h0.heap hp
  let Ps := array (t := i32) h0.pos ps; let Sc := array64 h0.score sc
  have hmv : (Ph ⋆ (L ⋆ (Rs ⋆ (Tr ⋆ (Tp ⋆ (Qp ⋆ (Qn ⋆ (Qs ⋆ (Hp ⋆ (Ps ⋆ (Sc ⋆ R))))))))))) =
      (Qp ⋆ (Qn ⋆ (Qs ⋆ (Hp ⋆ (Ps ⋆ (Sc ⋆ (Ph ⋆ (L ⋆ (Rs ⋆ (Tr ⋆ (Tp ⋆ R))))))))))) := by
    have hm1 : (Ph ⋆ (L ⋆ (Rs ⋆ (Tr ⋆ (Tp ⋆ (Qp ⋆ (Qn ⋆ (Qs ⋆ (Hp ⋆ (Ps ⋆ (Sc ⋆ R))))))))))) =
        ((Ph ⋆ (L ⋆ (Rs ⋆ (Tr ⋆ Tp)))) ⋆ ((Qp ⋆ (Qn ⋆ (Qs ⋆ (Hp ⋆ (Ps ⋆ Sc))))) ⋆ R)) := by
      simp only [sep_assoc]
    have hm2 : (Qp ⋆ (Qn ⋆ (Qs ⋆ (Hp ⋆ (Ps ⋆ (Sc ⋆ (Ph ⋆ (L ⋆ (Rs ⋆ (Tr ⋆ (Tp ⋆ R))))))))))) =
        ((Qp ⋆ (Qn ⋆ (Qs ⋆ (Hp ⋆ (Ps ⋆ Sc))))) ⋆ ((Ph ⋆ (L ⋆ (Rs ⋆ (Tr ⋆ Tp)))) ⋆ R)) := by
      simp only [sep_assoc]
    rw [hm1, hm2, hsw]
  change (Eq (h0.At p) ⋆ (array (t := i8) h.values vals ⋆ (array (t := i32) h.flags fl ⋆
    (Ph ⋆ (L ⋆ (Rs ⋆ (Tr ⋆ (Tp ⋆ (Qp ⋆ (Qn ⋆ (Qs ⋆ (Hp ⋆ (Ps ⋆ (Sc ⋆ R)))))))))))))) m =
    (Eq (h0.At p) ⋆ (array (t := i8) h.values vals ⋆ (array (t := i32) h.flags fl ⋆
    (Qp ⋆ (Qn ⋆ (Qs ⋆ (Hp ⋆ (Ps ⋆ (Sc ⋆ (Ph ⋆ (L ⋆ (Rs ⋆ (Tr ⋆ (Tp ⋆ R)))))))))))))) m
  rw [hmv]

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
variable {p : BitVec 64} {h0 h : FullHdr} {vals ph : List (BitVec 8)}
variable {fl lvl rsns trl tpos : List (BitVec 32)} {F : Mem 64 → Prop}

private theorem as_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem as_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem as_hdr_ld_base {val : BitVec 64} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h0.At p = m1) : loadVal m1 i64 (p + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice p h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes p h0.toBytes m1 := hh; rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem as_hdr_st_base {h1 : FullHdr} {v0 v : BitVec 64} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At p = m1) : storeOk m1 i64 (p + BitVec.ofNat 64 off) ∧
      Eq (h1.At p) (storeMem m1 i64 (p + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice p h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes p h0.toBytes m1 := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes p h1.toBytes _
  rw [← hupd, bytes_slice_replace p h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2
private theorem as_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : AsMem p h0 h vals ph fl lvl rsns trl tpos F m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (BitVec.ofNat 64 off), ())) fun q =>
      .load i64 (.var q.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl
    (as_ld_l (as_hdr_iff p h0 h vals ph fl lvl rsns trl tpos F ▸ hm) (as_hdr_ld_base hoff hs)) hk
private theorem as_st_hdr {h1 : FullHdr} {off : Nat} {v0 v : BitVec 64} {k : Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hm : AsMem p h0 h vals ph fl lvl rsns trl tpos F m)
    (hk : ∀ m', AsMem p h1 h vals ph fl lvl rsns trl tpos F m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (BitVec.ofNat 64 off), ())) fun q =>
      .store (t := i64) (.var v) (.var q.1) k) m :=
  head_wp_add rfl rfl <| head_wp_store rfl rfl
    (as_st_l (as_hdr_iff p h0 h vals ph fl lvl rsns trl tpos F ▸ hm) (as_hdr_st_base hoff hs hupd))
    fun m' hm' => hk m' ((as_hdr_iff p h1 h vals ph fl lvl rsns trl tpos F).symm ▸ hm')
private theorem as_ld8 {base idx : BitVec 64} {xs : List (BitVec 8)} {S : Mem 64 → Prop} {n : Nat}
    {k : Val i8 → Expr Val Cont rs} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i8) base xs ⋆ S) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .var idx, ())) fun q =>
      .load i8 (.var q.1) k) m :=
  head_wp_add rfl rfl <| wp_load_array (t := i8) (by decide) (as_addr1 hn) hlt hm hk
private theorem as_st8 {base idx : BitVec 64} {xs : List (BitVec 8)} {S : Mem 64 → Prop} {n : Nat}
    {v : BitVec 8} {k : Expr Val Cont rs} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i8) base xs ⋆ S) m)
    (hk : ∀ m', (array (t := i8) base (xs.set n v) ⋆ S) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .var idx, ())) fun q =>
      .store (t := i8) (.var v) (.var q.1) k) m :=
  head_wp_add rfl rfl <| wp_store_array (t := i8) (by decide) (as_addr1 hn) hlt hm hk
private theorem as_ld32 {base idx : BitVec 64} {xs : List (BitVec 32)} {S : Mem 64 → Prop} {n : Nat}
    {k : Val i32 → Expr Val Cont rs} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ S) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun q => .load i32 (.var q.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (as_addr4 hn) hlt hm hk
private theorem as_st32 {base idx : BitVec 64} {xs : List (BitVec 32)} {S : Mem 64 → Prop} {n : Nat}
    {v : Arg Val i32} {k : Expr Val Cont rs} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ S) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ S) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun q =>
      .store (t := i32) v (.var q.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (as_addr4 hn) hlt hm hk
private theorem as_sext8_eq0 {x : BitVec 8} (h : x.signExtend 32 = (0#8).signExtend 32) :
    x = 0#8 := BitVec.eq_of_getLsbD_eq fun i hi => by
  have ht := congrArg (·.getLsbD i) h
  simpa only [BitVec.getLsbD_signExtend, hi, Nat.lt_trans hi (by decide : 8 < 32),
    decide_true, Bool.true_and, ↓reduceIte] using ht
private theorem as_z32 {x : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) k) m := head_wp_zext rfl (by decide) hk
private theorem as_t8 {x : BitVec 32} {k : Tup Val [i8] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x.setWidth 8, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.var x, ())) k) m := head_wp_trunc rfl (by decide) hk
private theorem as_t8I {x : BitVec 32} {k : Tup Val [i8] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x.setWidth 8, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm x, ())) k) m := head_wp_trunc rfl (by decide) hk
private theorem as_t32 {x : BitVec 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x.setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 64 32) (.var x, ())) k) m := head_wp_trunc rfl (by decide) hk
private theorem as_shrI {x c : BitVec 32} {n : Nat} {k : Tup Val [i32] → Expr Val Cont rs}
    (hc : c.toNat % 32 = n) (hk : wp Γ Q X (k (x >>> n, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i32) (.var x, .imm c, ())) k) m := head_wp_lshr_imm rfl hc hk
private theorem as_xorI {x c : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x ^^^ c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.xor i32) (.var x, .imm c, ())) k) m := head_wp_xor rfl rfl hk
private theorem as_andI {x c : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x &&& c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (.var x, .imm c, ())) k) m := head_wp_and rfl rfl hk
private theorem as_negI {c : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (-c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.neg i32) (.imm c, ())) k) m := head_wp_neg rfl hk
private theorem as_addI {x c : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x + c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var x, .imm c, ())) k) m := head_wp_add rfl rfl hk
private theorem as_subI {x c : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x - c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (.var x, .imm c, ())) k) m := head_wp_sub rfl rfl hk
private theorem as_uge {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem as_ugtI {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem as_eqI {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (of_decide_eq_false hf))
private theorem as_neI {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Classical.byContradiction (of_decide_eq_false hf)))
private theorem as_sext8 {x : BitVec 8} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x.signExtend 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 8 32) (.var x, ())) k) m := head_wp_sext rfl (by decide) hk
private theorem as_neV {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Classical.byContradiction (of_decide_eq_false hf)))
end HeadKit

/-! ## 2. Unified WP Proof for `kissat_assign_at_level` -/

private theorem kissat_assign_at_level_core (Γ : Env)
    {p : BitVec 64} {lit rsn alvl : BitVec 32} {m : Mem 64} {Q : Post []} {X : XPost}
    {h : FullHdr} {vals ph : List (BitVec 8)} {fl lvl rsns trl tpos : List (BitVec 32)}
    {F : Mem 64 → Prop}
    (hok : AssignOk h vals ph fl lvl rsns trl tpos)
    (hm : AsMem p h h vals ph fl lvl rsns trl tpos F m)
    (hEarly : (h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vals[lit.toNat]?.getD 0#8 ≠ 0#8) → Q () m)
    (hZero : ∀ (h_u : FullHdr) (m0 : Mem 64),
      alvl = 0#32 → lit.toNat / 2 < h.cur_vars.toNat → h.trail_end.toNat < h.max_vars.toNat →
      vals[lit.toNat]?.getD 0#8 = 0#8 →
      h_u = h.set_unassigned
        (if (fl[lit.toNat / 2]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧ 0 < h.unassigned.toNat
         then h.unassigned - 1#64 else h.unassigned) →
      let vals' := (vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
      let ph' := if h.probing = 0#64 then
        ph.set (lit.toNat / 2) (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else ph
      let lvl' := lvl.set (lit.toNat / 2) 0#32
      let rsns' := rsns.set (lit.toNat / 2) 0xFFFFFFFF#32
      AsMem p h_u h vals' ph' fl lvl' rsns' trl tpos F m0 →
      ∀ (J3 : Cont []),
        (∀ m_a,
          (∃ (h_a : FullHdr) (fl_g rsns_g : List (BitVec 32)) (F' : Mem 64 → Prop),
            h_a.cfg = h.cfg ∧ h_a.trail_end = h.trail_end ∧
            AsMem p h_a h vals' ph' fl_g lvl' rsns_g trl tpos F' m_a ∧
            (∀ m_f, AsMem p (h_a.set_trail_end (h.trail_end + 1#64)) h vals' ph' fl_g lvl' rsns_g
              (trl.set h.trail_end.toNat lit)
              (tpos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)) F' m_f →
              Q () m_f)) → J3 () m_a) →
        wp Γ Q X (.call (as := [i64, i32, i32]) (bs := []) "kissat_deactivate_variable"
          (.var p, .var (lit >>> (1 : Nat)), .imm 0#32, ()) fun _ =>
          .let_ (Op.mk (.add i64) (.var p, .imm 512#64, ())) fun q1 =>
          .load i64 (.var q1.1) fun ld =>
          .let_ (Op.mk (.add i64) (.var ld, .imm 1#64, ())) fun q2 =>
          .let_ (Op.mk (.add i64) (.var p, .imm 512#64, ())) fun q3 =>
          .store (t := i64) (.var q2.1) (.var q3.1) (.jump J3 ())) m0)
    (hPos : ∀ (m_f : Mem 64),
      alvl ≠ 0#32 → lit.toNat / 2 < h.cur_vars.toNat → h.trail_end.toNat < h.max_vars.toNat →
      vals[lit.toNat]?.getD 0#8 = 0#8 →
      let vals' := (vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
      let ph' := if h.probing = 0#64 then
        ph.set (lit.toNat / 2) (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else ph
      let h_u := h.set_unassigned
        (if (fl[lit.toNat / 2]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧ 0 < h.unassigned.toNat
         then h.unassigned - 1#64 else h.unassigned)
      AsMem p (h_u.set_trail_end (h.trail_end + 1#64)) h vals' ph' fl
        (lvl.set (lit.toNat / 2) alvl) (rsns.set (lit.toNat / 2) rsn)
        (trl.set h.trail_end.toNat lit)
        (tpos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)) F m_f →
      Q () m_f) :
    Func.wp Γ kissat_assign_at_level_body (p, lit, rsn, alvl, ()) m Q X := by
  have hv_to : ((lit >>> (1 : Nat)).setWidth 64).toNat = lit.toNat / 2 :=
    (as_z64 _).trans (as_shr1 lit)
  have hxor_div : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := nat_xor1_div2 lit.toNat
  refine as_func_wp rfl <| as_shrI (n := 1) (by decide) <|
    as_z32 <| as_ld_hdr (by decide) h.slice_cur_vars hm <|
    as_uge (fun hge => head_wp_ret rfl (hEarly (Or.inl (hv_to ▸ hge)))) (fun hv_lt0 => ?_)
  have hv_lt : lit.toNat / 2 < h.cur_vars.toNat := hv_to ▸ hv_lt0
  refine as_ld_hdr (by decide) h.slice_trail_end hm <|
    as_ld_hdr (by decide) h.slice_max_vars hm <|
    as_uge (fun hge => head_wp_ret rfl (hEarly (Or.inr (Or.inl hge)))) (fun hte_lt => ?_)
  have hlit_lt : lit.toNat < vals.length := Nat.lt_of_lt_of_le (as_lt_2cv hv_lt) hok.vals_len
  have hxor_lt : (lit.toNat ^^^ 1) < vals.length :=
    Nat.lt_of_lt_of_le (as_lt_2cv (hxor_div.symm ▸ hv_lt)) hok.vals_len
  have hfl_lt : lit.toNat / 2 < fl.length := Nat.lt_of_lt_of_le hv_lt hok.fl_len
  have hph_lt : lit.toNat / 2 < ph.length := Nat.lt_of_lt_of_le hv_lt hok.ph_len
  have hlvl_lt : lit.toNat / 2 < lvl.length := Nat.lt_of_lt_of_le hv_lt hok.lvl_len
  have hrsns_lt : lit.toNat / 2 < rsns.length := Nat.lt_of_lt_of_le hv_lt hok.rsns_len
  have htpos_lt : lit.toNat / 2 < tpos.length := Nat.lt_of_lt_of_le hv_lt hok.tpos_len
  have htrl_lt : h.trail_end.toNat < trl.length := Nat.lt_of_lt_of_le hte_lt hok.trl_len
  refine as_ld_hdr (by decide) h.slice_values hm <| as_z32 <|
    as_ld8 (as_z64 lit) hlit_lt (as_vals_iff p h h vals ph fl lvl rsns trl tpos F ▸ hm) <|
    as_t8I <| as_sext8 <| as_sext8 <| as_neV (fun hne => head_wp_ret rfl ?_) (fun hval_z => ?_)
  · refine hEarly (Or.inr (Or.inr fun h0 => ?_))
    rw [List.getElem?_eq_getElem hlit_lt, Option.getD_some] at h0
    rw [h0] at hne; exact hne rfl
  · have hval0 : vals[lit.toNat]?.getD 0#8 = 0#8 := by
      rw [List.getElem?_eq_getElem hlit_lt, Option.getD_some]
      exact as_sext8_eq0 hval_z
    let vals' := (vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
    let unass' :=
      if (fl[lit.toNat / 2]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧ 0 < h.unassigned.toNat
      then h.unassigned - 1#64 else h.unassigned
    let h_u := h.set_unassigned unass'
    let ph' := if h.probing = 0#64 then
      ph.set (lit.toNat / 2) (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else ph
    refine as_ld_hdr (by decide) h.slice_phases hm <| as_ld_hdr (by decide) h.slice_level hm <|
      as_ld_hdr (by decide) h.slice_reason hm <| as_ld_hdr (by decide) h.slice_trail hm <|
      as_ld_hdr (by decide) h.slice_trail_pos hm <| as_ld_hdr (by decide) h.slice_flags hm <|
      as_z32 <| head_wp_add rfl rfl <| as_t8I <|
      wp_store_array (t := i8) (by decide) (as_addr1 (as_z64 lit)) hlit_lt
        (as_vals_iff p h h vals ph fl lvl rsns trl tpos F ▸ hm)
        fun m1 hm1 => as_xorI <| as_z32 <| head_wp_add rfl rfl <| as_negI <| as_t8 <|
      wp_store_array (t := i8) (by decide) (as_addr1 ((as_z64 _).trans (as_xor1 lit)))
        (by rw [List.length_set]; exact hxor_lt) hm1 fun m2 hm2 => ?_
    have hm2' : AsMem p h h vals' ph fl lvl rsns trl tpos F m2 :=
      (as_vals_iff p h h vals' ph fl lvl rsns trl tpos F).symm ▸ hm2
    -- Join 1: if ((fl[v] & 1) != 0 && h->unassigned > 0) h->unassigned -= 1;
    refine wp_join0 (AsMem p h_u h vals' ph fl lvl rsns trl tpos F)
      (fun _ m_u hm_u => by
        rw [Blocks.get_here]
        have hprob_u : h_u.probing = h.probing := by dsimp only [h_u]; cases h; rfl
        -- Join 2: if (h->probing == 0) ph[v] = ((lit & 1) != 0) ? -1 : 1;
        refine wp_join0 (AsMem p h_u h vals' ph' fl lvl rsns trl tpos F)
          (fun _ m_p hm_p => by
            rw [Blocks.get_here]
            refine as_z32 <| as_st32 hv_to hlvl_lt
              (as_lvl_iff p h_u h vals' ph' fl lvl rsns trl tpos F ▸ hm_p) fun m3 hm3 => ?_
            have hm3' : AsMem p h_u h vals' ph' fl (lvl.set (lit.toNat / 2) alvl) rsns
                trl tpos F m3 :=
              (as_lvl_iff p h_u h vals' ph' fl _ rsns trl tpos F).symm ▸ hm3
            -- Join 3: if (alvl == 0) { ... } else { rsns[v] = rsn; }
            refine wp_join0
              (fun m_a => ∃ (h_a : FullHdr) (fl_g rsns_g : List (BitVec 32)) (F' : Mem 64 → Prop),
                h_a.cfg = h.cfg ∧ h_a.trail_end = h.trail_end ∧
                AsMem p h_a h vals' ph' fl_g (lvl.set (lit.toNat / 2) alvl) rsns_g trl tpos F' m_a ∧
                (∀ m_f, AsMem p (h_a.set_trail_end (h.trail_end + 1#64)) h vals' ph' fl_g
                  (lvl.set (lit.toNat / 2) alvl) rsns_g (trl.set h.trail_end.toNat lit)
                  (tpos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)) F' m_f → Q () m_f))
              (fun _ m_a ⟨h_a, fl_g, rsns_g, F', _, hte_a, hm_a, hFin⟩ => by
                rw [Blocks.get_here]
                have htr_lt_a : h_a.trail_end.toNat < trl.length := hte_a ▸ htrl_lt
                refine as_z32 <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
                  as_ld_hdr (by decide) h_a.slice_trail_end hm_a <| as_t32 <|
                  wp_store_array (t := i32) (by decide) (as_addr4 hv_to) htpos_lt
                    (as_tpos_iff p h_a h vals' ph' fl_g _ rsns_g trl tpos F' ▸ hm_a)
                    fun m4 hm4 => ?_
                have hm4' : AsMem p h_a h vals' ph' fl_g (lvl.set (lit.toNat / 2) alvl) rsns_g
                    trl (tpos.set (lit.toNat / 2) (h_a.trail_end.setWidth 32)) F' m4 :=
                  (as_tpos_iff p h_a h vals' ph' fl_g _ rsns_g trl _ F').symm ▸ hm4
                refine as_ld_hdr (by decide) h_a.slice_trail_end hm4' <|
                  as_st32 rfl htr_lt_a
                    (as_trl_iff p h_a h vals' ph' fl_g _ rsns_g trl _ F' ▸ hm4') fun m5 hm5 => ?_
                have hm5' : AsMem p h_a h vals' ph' fl_g (lvl.set (lit.toNat / 2) alvl) rsns_g
                    (trl.set h_a.trail_end.toNat lit)
                    (tpos.set (lit.toNat / 2) (h_a.trail_end.setWidth 32)) F' m5 :=
                  (as_trl_iff p h_a h vals' ph' fl_g _ rsns_g _ _ F').symm ▸ hm5
                refine as_ld_hdr (by decide) h_a.slice_trail_end hm5' <| as_addI <|
                  as_st_hdr (by decide) h_a.slice_trail_end (h_a.set_trail_end_toBytes _) hm5'
                    fun m6 hm6 => head_wp_ret rfl <| hFin m6 (by
                      rw [as_sw32, hte_a] at hm6; exact hm6))
              (fun J3 hJ3 => as_eqI
                (fun hal0 => by
                  subst hal0
                  refine as_z32 <| as_st32 hv_to hrsns_lt
                    (as_rsns_iff p h_u h vals' ph' fl _ rsns trl tpos F ▸ hm3') fun m4 hm4 =>
                    hZero h_u m4 rfl hv_lt hte_lt hval0 rfl
                      ((as_rsns_iff p h_u h vals' ph' fl _ _ trl tpos F).symm ▸ hm4) J3 hJ3)
                (fun halne => as_z32 <| as_st32 hv_to hrsns_lt
                  (as_rsns_iff p h_u h vals' ph' fl _ rsns trl tpos F ▸ hm3') fun m4 hm4 =>
                  head_wp_jump rfl rfl <| hJ3 m4
                    ⟨h_u, fl, rsns.set (lit.toNat / 2) rsn, F,
                      by dsimp only [h_u]; cases h; rfl, by dsimp only [h_u]; cases h; rfl,
                      (as_rsns_iff p h_u h vals' ph' fl _ _ trl tpos F).symm ▸ hm4,
                      fun m_f hm_f => hPos m_f halne hv_lt hte_lt hval0 hm_f⟩)))
          (fun J2 hJ2 => as_ld_hdr (by decide) h_u.slice_probing hm_u <| as_eqI
            (fun hpr0 => as_z32 <| head_wp_add rfl rfl <| wp_join_group (ts := [i32])
              (fun res m_in => res = ((if (lit &&& 1#32) ≠ 0#32 then 0xFFFFFFFF#32 else 1#32), ()) ∧
                m_in = m_u)
              (fun _ ⟨v32, ⟨⟩⟩ m_in ⟨hv32, hmeq⟩ => by
                subst hmeq; rw [Blocks.get_here]; dsimp only
                have hv32' : v32 = if (lit &&& 1#32) ≠ 0#32 then 0xFFFFFFFF#32 else 1#32 :=
                  (Prod.mk.inj hv32).1
                have htr8 : v32.setWidth 8 = if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8 := by
                  rw [hv32']
                  by_cases hb : (lit &&& 1#32) ≠ 0#32
                  · rw [ite_eq_left hb, ite_eq_left hb]; rfl
                  · rw [ite_eq_right hb, ite_eq_right hb]; rfl
                refine as_t8 <| wp_store_array (t := i8) (by decide) (as_addr1 hv_to) hph_lt
                  (as_ph_iff p h_u h vals' ph fl lvl rsns trl tpos F ▸ hm_u) fun m3 hm3 =>
                  head_wp_jump rfl rfl <| hJ2 m3 <| by
                    have hm3' : AsMem p h_u h vals' (ph.set (lit.toNat / 2) (v32.setWidth 8))
                        fl lvl rsns trl tpos F m3 :=
                      (as_ph_iff p h_u h vals' _ fl lvl rsns trl tpos F).symm ▸ hm3
                    rw [htr8] at hm3'
                    have hph_eq : ph' = ph.set (lit.toNat / 2)
                        (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) := by
                      dsimp only [ph']; rw [ite_eq_left (hprob_u ▸ hpr0)]
                    exact hph_eq.symm ▸ hm3')
              (fun J2b hJ2b => as_andI <| as_neI
                (fun hne => as_negI <| as_t8 <| as_sext8 <| head_wp_jump rfl rfl <|
                  hJ2b _ m_u ⟨by
                    have hne' : lit &&& 1#32 ≠ 0#32 := hne
                    rw [ite_eq_left hne']; rfl, rfl⟩)
                (fun heq => as_t8I <| as_sext8 <| head_wp_jump rfl rfl <|
                  hJ2b _ m_u ⟨by
                    have heq' : lit &&& 1#32 = 0#32 := heq
                    rw [ite_eq_right (fun hn => hn heq')]; rfl, rfl⟩)))
            (fun hnp0 => head_wp_jump rfl rfl <| hJ2 m_u <| by
              have hph_eq : ph' = ph := by dsimp only [ph']; rw [ite_eq_right (hprob_u ▸ hnp0)]
              exact hph_eq.symm ▸ hm_u)))
      (fun J1 hJ1 => as_z32 <| as_ld32 hv_to hfl_lt
        (as_fl_iff p h h vals' ph fl lvl rsns trl tpos F ▸ hm2') <|
        as_andI <| as_neI
          (fun hact => as_ld_hdr (by decide) h.slice_unassigned hm2' <| as_ugtI
            (fun hpos => as_ld_hdr (by decide) h.slice_unassigned hm2' <| as_subI <|
              as_st_hdr (by decide) h.slice_unassigned (h.set_unassigned_toBytes _) hm2'
                fun m3 hm3 => head_wp_jump rfl rfl <| hJ1 m3 <| by
                  have hfl_g : (fl[lit.toNat / 2]?.getD 0#32 &&& 1#32) ≠ 0#32 := by
                    rw [List.getElem?_eq_getElem hfl_lt, Option.getD_some]; exact hact
                  have hu_eq : h_u = h.set_unassigned (h.unassigned - 1#64) := by
                    dsimp only [h_u, unass']; rw [ite_eq_left ⟨hfl_g, hpos⟩]
                  exact hu_eq.symm ▸ hm3)
            (fun hle0 => head_wp_jump rfl rfl <| hJ1 m2 <| by
              have hnot : ¬((fl[lit.toNat / 2]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧
                  0 < h.unassigned.toNat) := fun hc => Nat.not_lt.mpr hle0 hc.2
              have hu_eq : h_u = h := by
                dsimp only [h_u, unass']; rw [ite_eq_right hnot]; cases h; rfl
              exact hu_eq.symm ▸ hm2'))
          (fun hnact => head_wp_jump rfl rfl <| hJ1 m2 <| by
            have hnot : ¬((fl[lit.toNat / 2]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧
                0 < h.unassigned.toNat) := by
              rw [List.getElem?_eq_getElem hfl_lt, Option.getD_some]; exact fun hc => hc.1 hnact
            have hu_eq : h_u = h := by
              dsimp only [h_u, unass']; rw [ite_eq_right hnot]; cases h; rfl
            exact hu_eq.symm ▸ hm2'))

/-- WP soundness proof for `kissat_assign_at_level`. -/
public theorem kissat_assign_at_level_wp (Γ : Env)
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec) :
    ∀ a m Q X, assignAtLevelSpec a m Q X →
      Func.wp Γ kissat_assign_at_level_body a m Q X := by
  rintro ⟨p, lit, rsn, alvl, ⟨⟩⟩ m Q X
    ⟨h, vals, ph, fl, lvl, rsns, trl, tpos, R, hok, hBranch⟩
  by_cases hcond : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vals[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ alvl ≠ 0#32
  · rw [ite_eq_left hcond] at hBranch
    rcases hBranch with ⟨hm, hPost⟩
    refine kissat_assign_at_level_core Γ hok (as_cfg_mem rfl vals ph fl lvl rsns trl tpos R ▸ hm)
      (fun he => by simp only [he, ↓reduceIte] at hPost; exact hPost)
      (fun _ _ hal0 hcv hte hv0 _ _ _ => absurd hcond fun hc => by
        rcases hc with h1 | h2 | h3 | h4
        · exact Nat.not_le.mpr hcv h1
        · exact Nat.not_le.mpr hte h2
        · exact h3 hv0
        · exact h4 hal0)
      (fun m_f halne hcv hte hv0 hm_f => by
        have hnot : ¬(h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
            vals[lit.toNat]?.getD 0#8 ≠ 0#8) := fun hc => by
          rcases hc with h1 | h2 | h3
          · exact Nat.not_le.mpr hcv h1
          · exact Nat.not_le.mpr hte h2
          · exact h3 hv0
        simp only [hnot, ↓reduceIte] at hPost
        refine hPost m_f ?_
        dsimp only [assignPostMem, assignHdrSet]
        simp only [halne, ↓reduceIte]
        have hhdr : (h.set_unassigned
            (if (fl[lit.toNat / 2]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧ 0 < h.unassigned.toNat
             then h.unassigned - 1#64 else h.unassigned)).set_trail_end (h.trail_end + 1#64) =
          ((h.set_trail_end (h.trail_end + 1#64)).set_unassigned
            (if (fl[lit.toNat / 2]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧ 0 < h.unassigned.toNat
             then h.unassigned - 1#64 else h.unassigned)).set_unflushed h.unflushed := by
          rw [← as_hdr_repack]; cases h; rfl
        rw [hhdr] at hm_f
        have hcfg : (((h.set_trail_end (h.trail_end + 1#64)).set_unassigned
            (if (fl[lit.toNat / 2]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧ 0 < h.unassigned.toNat
             then h.unassigned - 1#64 else h.unassigned)).set_unflushed
             h.unflushed).cfg = h.cfg := by cases h; rfl
        exact (as_cfg_mem hcfg _ _ _ _ _ _ _ R).symm ▸ hm_f)
  · rw [ite_eq_right hcond] at hBranch
    rcases hBranch with ⟨qp, qn, qs, hp, ps, sc, hdeact, hm, hPost⟩
    have hal0 : alvl = 0#32 :=
      Classical.byContradiction fun hne => hcond (Or.inr (Or.inr (Or.inr hne)))
    have hm' : AsMem p h h vals ph fl lvl rsns trl tpos
        (AssignDeactExtraMem h qp qn qs hp ps sc ⋆ R) m :=
      as_cfg_mem rfl vals ph fl lvl rsns trl tpos _ ▸
        (sep_assoc (AssignMem p h vals ph fl lvl rsns trl tpos) _ R ▸ hm)
    refine kissat_assign_at_level_core Γ hok hm'
      (fun he => absurd (he.imp id (fun h2 => h2.imp id (fun h3 => Or.inl h3))) hcond)
      (fun h_u m0 _ hcv _ _ hh_u hm0 J3 hJ3 => by
        let vals' := (vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        let ph' := if h.probing = 0#64 then
          ph.set (lit.toNat / 2) (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else ph
        let lvl' := lvl.set (lit.toNat / 2) 0#32
        let rsns' := rsns.set (lit.toNat / 2) 0xFFFFFFFF#32
        have hcfg_u : h_u.cfg = h.cfg := by rw [hh_u]; cases h; rfl
        have hcv_u : h_u.cur_vars = h.cur_vars := by rw [hh_u]; cases h; rfl
        have hunf_u : h_u.unflushed = h.unflushed := by rw [hh_u]; cases h; rfl
        have hte_u : h_u.trail_end = h.trail_end := by rw [hh_u]; cases h; rfl
        refine head_wp_call (vs := (p, lit >>> (1 : Nat), 0#32, ())) rfl <|
          hDeact _ _ _ _ ⟨h_u, vals', fl, qp, qn, qs, hp, ps, sc, _,
            hcv_u.symm ▸ Nat.lt_of_le_of_lt hok.cur_vars_le
              (Nat.lt_trans hok.max_vars_lt (by decide)),
            by rw [hcv_u, List.length_set, List.length_set]; exact hok.vals_len,
            hcv_u.symm ▸ hok.fl_len, hcv_u.symm ▸ hdeact.qp_len, hcv_u.symm ▸ hdeact.qn_len,
            hcv_u.symm ▸ hdeact.qs_len, hcv_u.symm ▸ hdeact.hp_len, hcv_u.symm ▸ hdeact.ps_len,
            hcv_u.symm ▸ hdeact.sc_len,
            as_deact_iff hcfg_u vals' ph' fl lvl' rsns' trl tpos qp qn qs hp ps sc R ▸ hm0, ?_⟩
        have hnot_d : ¬ h_u.cur_vars.toNat ≤ (lit >>> (1 : Nat)).toNat := by
          rw [hcv_u, as_shr1]; exact Nat.not_le.mpr hcv
        rw [ite_eq_right hnot_d]
        intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m_d
          h_d hfl' hqp' hqn' hhp' hps' hm_d
        have hcfg_d : h_d.cfg = h.cfg :=
          (by dsimp only [h_d]; cases h_u; rfl : h_d.cfg = h_u.cfg).trans hcfg_u
        have hunf_d : h_d.unflushed = h.unflushed :=
          (by dsimp only [h_d]; cases h_u; rfl : h_d.unflushed = h_u.unflushed).trans hunf_u
        have hte_d : h_d.trail_end = h.trail_end :=
          (by dsimp only [h_d]; cases h_u; rfl : h_d.trail_end = h_u.trail_end).trans hte_u
        have hm_d' : AsMem p h_d h vals' ph' fl' lvl' rsns' trl tpos
            (AssignDeactExtraMem h qp' qn' qs hp' ps' sc ⋆ R) m_d :=
          (as_deact_iff hcfg_d vals' ph' fl' lvl' rsns' trl tpos
            qp' qn' qs hp' ps' sc R).symm ▸ hm_d
        refine as_ld_hdr (by decide) h_d.slice_unflushed hm_d' <| as_addI <|
          as_st_hdr (by decide) h_d.slice_unflushed (h_d.set_unflushed_toBytes _) hm_d'
            fun m_a hm_a => head_wp_jump rfl rfl <| hJ3 m_a
              ⟨h_d.set_unflushed (h_d.unflushed + 1#64), fl', rsns',
                AssignDeactExtraMem h qp' qn' qs hp' ps' sc ⋆ R,
                (by cases h_d; rfl : (h_d.set_unflushed _).cfg = h_d.cfg).trans hcfg_d,
                (by cases h_d; rfl : (h_d.set_unflushed _).trail_end = h_d.trail_end).trans hte_d,
                hm_a, fun m_f hm_f => by
                  have hhdr : (h_d.set_unflushed (h_d.unflushed + 1#64)).set_trail_end
                      (h.trail_end + 1#64) = assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl' := by
                    rw [hunf_d]; dsimp only [h_d]; rw [hh_u, as_hdr_lvl0_repack]
                  rw [hhdr] at hm_f
                  have hcfg_f : (assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl').cfg = h.cfg := by
                    dsimp only [assignHdrLvl0Set]; cases h; rfl
                  refine hPost unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m_f
                    hfl' hqp' hqn' hhp' hps' ?_
                  dsimp only [assignPostLvl0Mem]
                  rw [as_deact_extra_cfg hcfg_f]
                  exact (sep_assoc (AssignMem p _ _ _ _ _ _ _ _) _ R).symm ▸
                    ((as_cfg_mem hcfg_f _ _ _ _ _ _ _ _).symm ▸ hm_f)⟩)
      (fun _ halne _ _ _ _ => absurd hal0 halne)

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
