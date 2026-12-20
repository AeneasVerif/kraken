/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ResolventPairHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-! # WP Soundness Proof for `kissat_generate_resolvent_pair_lit` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat Ref Spec Spec.Dense Spec.Forward Spec.Gates Spec.Limits
  Spec.Eliminate Src.Eliminate Proofs.Dense Proofs.Forward Proofs.Eliminate.ResolventPair
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`/`BitVec`, Opaque Frame & Fused `O(1)` Head-Step Kit -/
private theorem bv32_z64_nat (x : B32) : (x.setWidth 64).toNat = x.toNat :=
  Common.bv32_setWidth64_toNat x
private theorem bv64_mul4_eq (idx : B64) : idx * 4#64 = BitVec.ofNat 64 (4 * idx.toNat) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])
private theorem bv64_add_nat {a b : B64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem addr8_u32 (base : B64) (idx : B32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [bv32_z64_nat, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
private theorem addr32_u32 (base : B64) (idx : B32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  congr 1; rw [bv64_mul4_eq, bv32_z64_nat]; rfl
private theorem addr32_off2 (base : B64) (c : B32) :
    base + (c.setWidth 64 + 2#64) * 4#64 = base + BitVec.ofNat 64 (i32.bytes * (c.toNat + 2)) := by
  congr 1; rw [bv64_mul4_eq, bv64_add_nat, bv32_z64_nat]; rfl
  rw [bv32_z64_nat]; exact Nat.lt_trans (Nat.add_lt_add_right c.isLt 2) (by decide)
private theorem addr32_off3i (base : B64) (c i : B32) :
    base + (c.setWidth 64 + 3#64 + i.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (c.toNat + i.toNat + 3)) := by
  have hc3 : (c.setWidth 64 + 3#64).toNat = c.toNat + 3 := by
    rw [bv64_add_nat, bv32_z64_nat]; rfl
    rw [bv32_z64_nat]; exact Nat.lt_trans (Nat.add_lt_add_right c.isLt 3) (by decide)
  have hsum : (c.setWidth 64 + 3#64 + i.setWidth 64).toNat = c.toNat + i.toNat + 3 := by
    rw [bv64_add_nat, hc3, bv32_z64_nat, Nat.add_right_comm]
    rw [hc3, bv32_z64_nat]
    exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right c.isLt 3) i.isLt) (by decide)
  congr 1; rw [bv64_mul4_eq, hsum]; rfl
private theorem addr8_shl1 (base : B64) (p : B32) :
    base + (p.setWidth 64 <<< (1 : Nat)) = base + BitVec.ofNat 64 (i8.bytes * (2 * p.toNat)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv32_z64_nat, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl,
    Nat.one_mul, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
private theorem lt_two_mv {x cv mv : Nat} (hx : x < 2 * cv) (hcv : cv ≤ mv) : x < 2 * mv :=
  Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left 2 hcv)
private theorem eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hnl : ¬a < b) : a = b :=
  Nat.le_antisymm hle (Nat.le_of_not_lt hnl)
private theorem sep_ar {A B C : M64} {m : Mem 64} (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by
  rw [← sep_assoc]; exact h
private theorem sep_s2 {A B R : M64} {m : Mem 64} (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem sep_s3 {A B C R : M64} {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ R))) m) :
    (C ⋆ (A ⋆ (B ⋆ R))) m := sep_s2 (sep_mono_r (fun _ => sep_s2) h)
private theorem sep_u3 {A B C R : M64} {m : Mem 64} (h : (C ⋆ (A ⋆ (B ⋆ R))) m) :
    (A ⋆ (B ⋆ (C ⋆ R))) m := sep_mono_r (fun _ => sep_s2) (sep_s2 h)
private theorem sep_s4 {A B C D R : M64} {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) :
    (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m := sep_s2 (sep_mono_r (fun _ => sep_s3) h)
private theorem sep_u4 {A B C D R : M64} {m : Mem 64} (h : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m := sep_mono_r (fun _ => sep_u3) (sep_s2 h)
private theorem sep_s5 {A B C D E R : M64} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m) : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m :=
  sep_s2 (sep_mono_r (fun _ => sep_s4) h)
private theorem sep_u5 {A B C D E R : M64} {m : Mem 64}
    (h : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m :=
  sep_mono_r (fun _ => sep_u4) (sep_s2 h)
private noncomputable def RHM6 (h : FullHdr) (vs : ArrVals) (ws1 : L32) (ss : L64) : M64 :=
  array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
    (array (t := i32) h.q_stamp vs.q_stamp ⋆ (array64 h.score vs.score ⋆
      (array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss))))
private noncomputable def RHT (h : FullHdr) (vs : ArrVals) (R : M64) : M64 :=
  array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R
private noncomputable def RHMid (h : FullHdr) (vs : ArrVals) (R : M64) (ws1 : L32) (ss : L64)
    (scr : L32) : M64 := RHM6 h vs ws1 ss ⋆ (array (t := i32) h.scratch_buf scr ⋆ RHT h vs R)
private noncomputable def RHMidT (h : FullHdr) (vs : ArrVals) (R : M64) (ws1 : L32) (ss : L64)
    (scr tmp : L32) : M64 :=
  RHM6 h vs ws1 ss ⋆ (array (t := i32) h.scratch_buf scr ⋆ (array (t := i32) h.tmp_lits tmp ⋆
    RHT h vs R))
private noncomputable def RHRest (hp : B64) (h : FullHdr) (vs : ArrVals) (R : M64)
    (ag ni nr tl : B64) (fl ws1 : L32) (ss : L64) (scr : L32) : M64 :=
  Eq ((resHdr h ag ni nr tl).At hp) ⋆ (array (t := i32) h.flags fl ⋆ RHMid h vs R ws1 ss scr)
private noncomputable def RHFvRest (hp : B64) (h : FullHdr) (vs : ArrVals) (R : M64)
    (ag ni nr tl : B64) (lm : L8) (ar ws1 : L32) (ss : L64) (scr tmp : L32) : M64 :=
  Eq ((resHdr h ag ni nr tl).At hp) ⋆ (array (t := i8) h.lit_mark lm ⋆
    (array (t := i32) h.arena ar ⋆ RHMidT h vs R ws1 ss scr tmp))
private noncomputable def RHHltRest (h : FullHdr) (vs : ArrVals) (R : M64) (fl ar ws1 : L32)
    (ss : L64) (scr : L32) : M64 :=
  array (t := i8) h.values vs.values ⋆ (array (t := i32) h.flags fl ⋆
    (array (t := i32) h.arena ar ⋆ RHMid h vs R ws1 ss scr))
private noncomputable def RHScrRest (hp : B64) (h : FullHdr) (vs : ArrVals) (R : M64)
    (ag ni nr tl : B64) (lm : L8) (fl ar ws1 : L32) (ss : L64) (tmp : L32) : M64 :=
  Eq ((resHdr h ag ni nr tl).At hp) ⋆ (array (t := i8) h.lit_mark lm ⋆
    (array (t := i8) h.values vs.values ⋆ (array (t := i32) h.flags fl ⋆
      (array (t := i32) h.arena ar ⋆ (RHM6 h vs ws1 ss ⋆
        (array (t := i32) h.tmp_lits tmp ⋆ RHT h vs R))))))
private noncomputable def RHHdrRest (h : FullHdr) (vs : ArrVals) (R : M64) (lm : L8)
    (fl ar ws1 : L32) (ss : L64) (scr tmp : L32) : M64 :=
  array (t := i8) h.lit_mark lm ⋆ (array (t := i8) h.values vs.values ⋆
    (array (t := i32) h.flags fl ⋆ (array (t := i32) h.arena ar ⋆ RHMidT h vs R ws1 ss scr tmp)))
private noncomputable abbrev RHHPush (hp : B64) (h : FullHdr) (vs : ArrVals) (R : M64)
    (ag ni nr tl : B64) (lm : L8) (fl ar ws1 : L32) (ss : L64) (scr tmp : L32) : M64 :=
  Eq ((resHdr h ag ni nr tl).At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆
    array64 h.score vs.score ⋆ array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆
    bveOccFrame (resHdr h ag ni nr tl) (some vs.work_stk2) ⋆
    (array (t := i8) h.lit_mark lm ⋆ array (t := i8) h.values vs.values ⋆
     array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
     array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.tmp_lits tmp ⋆ R)
section RHPerms
variable {hp : B64} {h : FullHdr} {vs : ArrVals} {R : M64}
  {ag ni nr tl : B64} {lm : L8} {fl ar ws1 : L32} {ss : L64} {scr tmp : L32} {m : Mem 64}
private theorem rh_eq_hdr : ResHeap hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp =
    (Eq ((resHdr h ag ni nr tl).At hp) ⋆ RHHdrRest h vs R lm fl ar ws1 ss scr tmp) := by
  dsimp only [ResHeap, RHHdrRest, RHMidT, RHM6, RHT]; simp only [sep_assoc]
private theorem rh_to_hdr (hm : ResHeap hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp m) :
    (Eq ((resHdr h ag ni nr tl).At hp) ⋆ RHHdrRest h vs R lm fl ar ws1 ss scr tmp) m :=
  rh_eq_hdr ▸ hm
private theorem rh_of_hdr
    (hm : (Eq ((resHdr h ag ni nr tl).At hp) ⋆ RHHdrRest h vs R lm fl ar ws1 ss scr tmp) m) :
    ResHeap hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp m := rh_eq_hdr.symm ▸ hm
private theorem rh_to_scr (hm : ResHeap hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp m) :
    (array (t := i32) h.scratch_buf scr ⋆ RHScrRest hp h vs R ag ni nr tl lm fl ar ws1 ss tmp) m :=
  sep_s2 (sep_mono_r (fun _ x => sep_s2 (sep_mono_r (fun _ => sep_s5) x)) (rh_to_hdr hm))
private theorem rh_of_scr (hm : (array (t := i32) h.scratch_buf scr ⋆
    RHScrRest hp h vs R ag ni nr tl lm fl ar ws1 ss tmp) m) :
    ResHeap hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp m :=
  rh_of_hdr (sep_mono_r (fun _ x => sep_mono_r (fun _ => sep_u5) (sep_s2 x)) (sep_s2 hm))
private theorem rh_to_fv (hm : ResHeap hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp m) :
    (array (t := i32) h.flags fl ⋆ (array (t := i8) h.values vs.values ⋆
      RHFvRest hp h vs R ag ni nr tl lm ar ws1 ss scr tmp)) m :=
  sep_mono_r (fun _ => sep_s3) (sep_s4 (rh_to_hdr hm))
private theorem rh_of_fv (hm : (array (t := i32) h.flags fl ⋆ (array (t := i8) h.values vs.values ⋆
    RHFvRest hp h vs R ag ni nr tl lm ar ws1 ss scr tmp)) m) :
    ResHeap hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp m :=
  rh_of_hdr (sep_u4 (sep_mono_r (fun _ => sep_u3) hm))
private theorem rh_to_hlt (hm : ResHeap hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp m) :
    (Eq ((resHdr h ag ni nr tl).At hp) ⋆ (array (t := i8) h.lit_mark lm ⋆
      (array (t := i32) h.tmp_lits tmp ⋆ RHHltRest h vs R fl ar ws1 ss scr))) m :=
  sep_mono_r (fun _ => sep_mono_r (fun _ x => sep_s2 (sep_mono_r (fun _ => sep_s5) x)))
    (rh_to_hdr hm)
private theorem rh_of_hlt (hm : (Eq ((resHdr h ag ni nr tl).At hp) ⋆ (array (t := i8) h.lit_mark lm
    ⋆ (array (t := i32) h.tmp_lits tmp ⋆ RHHltRest h vs R fl ar ws1 ss scr))) m) :
    ResHeap hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp m :=
  rh_of_hdr (sep_mono_r (fun _ => sep_mono_r (fun _ x => sep_mono_r (fun _ => sep_u5) (sep_s2 x)))
    hm)
private theorem rh_to_lvat (hm : ResHeap hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp m) :
    (array (t := i8) h.lit_mark lm ⋆ (array (t := i8) h.values vs.values ⋆
      (array (t := i32) h.arena ar ⋆ (array (t := i32) h.tmp_lits tmp ⋆
        RHRest hp h vs R ag ni nr tl fl ws1 ss scr)))) m :=
  sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_s5)))
    (sep_mono_r (fun _ => sep_mono_r (fun _ => sep_s3))
      (sep_mono_r (fun _ => sep_s2) (sep_s2 (rh_to_hdr hm))))
private theorem rh_of_lvat (hm : (array (t := i8) h.lit_mark lm ⋆
    (array (t := i8) h.values vs.values ⋆ (array (t := i32) h.arena ar ⋆
      (array (t := i32) h.tmp_lits tmp ⋆ RHRest hp h vs R ag ni nr tl fl ws1 ss scr)))) m) :
    ResHeap hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp m :=
  rh_of_hdr (sep_s2 (sep_mono_r (fun _ => sep_s2) (sep_mono_r (fun _ => sep_mono_r (fun _ =>
    sep_u3)) (sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_u5))) hm))))
private theorem rh_hpush_eq : RHHPush hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp =
    (Eq ((resHdr h ag ni nr tl).At hp) ⋆ (RHM6 h vs ws1 ss ⋆
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (array (t := i8) h.lit_mark lm ⋆
      (array (t := i8) h.values vs.values ⋆ (array (t := i32) h.flags fl ⋆
      (array (t := i32) h.arena ar ⋆ (array (t := i32) h.scratch_buf scr ⋆
      (array (t := i32) h.tmp_lits tmp ⋆ R))))))))) := by
  dsimp only [RHHPush, bveOccFrame, RHM6]
  change (Eq ((resHdr h ag ni nr tl).At hp) ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆
    array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (_ ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ R)) = _
  simp only [sep_assoc]
private theorem rh_to_hpush (hm : ResHeap hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp m) :
    RHHPush hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp m :=
  rh_hpush_eq.symm ▸ sep_mono_r (fun _ x => sep_mono_r (fun _ y => sep_s5 (sep_mono_r (fun _ =>
    sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_s3)))) y)) (sep_s5 x))
    (rh_to_hdr hm)
private theorem rh_of_hpush (hm : RHHPush hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp m) :
    ResHeap hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp m :=
  rh_of_hdr <| sep_mono_r (fun _ x => sep_u5 (sep_mono_r (fun _ y =>
    sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ =>
      sep_mono_r (fun _ => sep_u3)))) (sep_u5 y)) x)) (rh_hpush_eq ▸ hm)
private theorem rh_of_arrSet (hm : (Eq (h.At hp) ⋆ ArrSet h bveResolvePairArrs vs ⋆ R) m) :
    RH0 hp h vs R vs.lit_mark vs.tmp_lits m := by
  dsimp only [RH0, ResHeap]; rw [hdr_self]; rw [arrSet_unp] at hm
  simp only [sep_assoc] at hm ⊢; exact hm
private theorem rh_to_arrSet (hm : ResHeap hp h vs R ag ni nr tl lm fl ar ws1 ss scr tmp m) :
    (Eq ((resHdr h ag ni nr tl).At hp) ⋆ ArrSet (resHdr h ag ni nr tl) bveResolvePairArrs
      { vs with lit_mark := lm, flags := fl, arena := ar, work_stk1 := ws1,
                sim_sig := ss, scratch_buf := scr, tmp_lits := tmp } ⋆ R) m := by
  rw [← ArrSet.congr_hdr (h := h) (h' := resHdr h ag ni nr tl) rfl, arrSet_unp]
  dsimp only [ResHeap] at hm; simp only [sep_assoc] at hm ⊢; exact hm
end RHPerms
section HeadKit
variable {τ : List Ty} {Γ : Env} {Q : Post τ} {X : XPost} {m : Mem 64}
private noncomputable abbrev qLdH (hp off : B64) (k : Val i64 → EC τ) : EC τ :=
  qL ⟨OpCode.add i64, (qV hp, qI off, ())⟩ fun p => Expr.load i64 (qV p.fst) k
private noncomputable abbrev qZ64 (x : B32) (k : Val i64 → EC τ) : EC τ :=
  qL ⟨OpCode.zext 32 64, (qV x, ())⟩ fun p => k p.fst
private noncomputable abbrev qOp32 (c : OpCode [i32, i32] [i32]) (x imm : B32)
    (k : Val i32 → EC τ) : EC τ := qL ⟨c, (qV x, qI imm, ())⟩ fun p => k p.fst
private noncomputable abbrev qIdx32 (b : B64) (i : B32) (k : Val i64 → EC τ) : EC τ :=
  qZ64 i fun p1 => qL ⟨OpCode.mul i64, (qV p1, qI 4, ())⟩ fun p2 =>
  qL ⟨OpCode.add i64, (qV b, qV p2.fst, ())⟩ fun p3 => k p3.fst
private noncomputable abbrev qLd32 (b : B64) (i : B32) (k : Val i32 → EC τ) : EC τ :=
  qIdx32 b i fun p => Expr.load i32 (qV p) k
private noncomputable abbrev qSt32 (b : B64) (i v : B32) (k : EC τ) : EC τ :=
  qIdx32 b i fun p => Expr.store (@Arg.var Val i32 v) (qV p) k
private noncomputable abbrev qSz32 (ar_p : B64) (c : B32) (k : Val i32 → EC τ) : EC τ :=
  qZ64 c fun p1 => qL ⟨OpCode.add i64, (qV p1, qI 2, ())⟩ fun p2 =>
  qL ⟨OpCode.mul i64, (qV p2.fst, qI 4, ())⟩ fun p3 =>
  qL ⟨OpCode.add i64, (qV ar_p, qV p3.fst, ())⟩ fun p4 => Expr.load i32 (qV p4.fst) k
private noncomputable abbrev qOffLd32 (ar_p : B64) (b i : B32) (k : Val i32 → EC τ) : EC τ :=
  qZ64 b fun p1 => qL ⟨OpCode.add i64, (qV p1, qI 3, ())⟩ fun p2 => qZ64 i fun p3 =>
  qL ⟨OpCode.add i64, (qV p2.fst, qV p3, ())⟩ fun p4 =>
  qL ⟨OpCode.mul i64, (qV p4.fst, qI 4, ())⟩ fun p5 =>
  qL ⟨OpCode.add i64, (qV ar_p, qV p5.fst, ())⟩ fun p6 => Expr.load i32 (qV p6.fst) k
private noncomputable abbrev qIdx8 (b : B64) (i : B32) (k : Val i64 → EC τ) : EC τ :=
  qZ64 i fun p1 => qL ⟨OpCode.add i64, (qV b, qV p1, ())⟩ fun p2 => k p2.fst
private noncomputable abbrev qLd8 (b : B64) (i : B32) (k : Val i8 → EC τ) : EC τ :=
  qIdx8 b i fun p => Expr.load i8 (qV p) k
private noncomputable abbrev qSt8 (b : B64) (i v : B32) (k : EC τ) : EC τ :=
  qIdx8 b i fun p => qL ⟨OpCode.trunc 32 8, (qI v, ())⟩ fun v => Expr.store (qV v.fst) (qV p) k
private noncomputable abbrev qCmp32 (op : CmpOp) (a b : Arg Val i32) (k : Val .bool → EC τ) :
    EC τ := qL ⟨OpCode.cmp op i32 .bool rfl, (a, b, ())⟩ fun r => k r.fst
private noncomputable abbrev qCmp8 (ext : OpCode [i8] [i32]) (op : CmpOp) (ld : B8) (v : B32)
    (k : Val .bool → EC τ) : EC τ := qL ⟨OpCode.trunc 32 8, (qI v, ())⟩ fun c =>
  qL ⟨ext, (qV ld, ())⟩ fun a => qL ⟨ext, (qV c.fst, ())⟩ fun b => qCmp32 op (qV a.fst) (qV b.fst) k
private noncomputable abbrev qGrp (s : List Ty) (b : Tup Val s → EC τ) (k : Cont s → EC τ) :
    EC τ := Expr.group (sig := [s]) (fun _ => Blocks.cons b Blocks.nil) fun Js => k Js.fst
private noncomputable abbrev qLoop (s : List Ty) (b : Cont s → Tup Val s → EC τ)
    (init : Tup (Arg Val) s) : EC τ :=
  Expr.group (sig := [s]) (fun Js => Blocks.cons (b Js.fst) Blocks.nil) fun Js => qJ Js.fst init
private theorem st_ld_hdr {h : FullHdr} {hp : B64} {R : M64} {off : Nat} {val : B64}
    {k : Val i64 → EC τ} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : wp Γ Q X (k val) m) : wp Γ Q X (qLdH hp (BitVec.ofNat 64 off) k) m := head_wp_add rfl rfl
  (by have hbl := FullHdr.toBytes_length h
      have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
      rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
      rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)
private theorem st_st_hdr {h h' : FullHdr} {hp : B64} {R : M64} {off : Nat} {v0 : B64}
    {v : Arg Val i64} {k : EC τ} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (qL ⟨.add i64, (qV hp, qI (BitVec.ofNat 64 off), ())⟩ fun p =>
      Expr.store (t := i64) v (qV p.1) k) m := head_wp_add rfl rfl (by
  have hlen := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_; show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm')
private theorem st_ng_ag {h : FullHdr} {hp : B64} {R : M64} {nsz : B32} {k : EC τ}
    (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq ((h.set_arena_garbage (h.arena_garbage + 3#64 + nsz.setWidth 64)).At hp) ⋆ R)
      m' → wp Γ Q X k m') :
    wp Γ Q X (qLdH hp 472 fun ld => qL ⟨.add i64, (qV ld, qI 3, ())⟩ fun p => qZ64 nsz fun p2 =>
      qL ⟨OpCode.add i64, (qV p.fst, qV p2, ())⟩ fun p =>
      qL ⟨OpCode.add i64, (qV hp, qI 472, ())⟩ fun p3 => Expr.store (qV p.fst) (qV p3.fst) k) m :=
  st_ld_hdr (by decide) (FullHdr.slice_arena_garbage h) hm <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| st_st_hdr (by decide)
      (FullHdr.slice_arena_garbage h) (FullHdr.set_arena_garbage_toBytes h _) hm hk
private theorem st_or_ar {R : M64} {base : B64} {idx v mask : B32} {xs : L32} {k : EC τ}
    (hlt : idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set idx.toNat (v ||| mask)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (qIdx32 base idx fun dst => qOp32 (.or i32) v mask fun v1 =>
      Expr.store (qV v1) (qV dst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_or rfl rfl <| wp_store_array (t := i32) (by decide) (addr32_u32 base idx) hlt hm hk
private theorem st_ld32 {R : M64} {base : B64} {idx : B32} {xs : L32} {k : Val i32 → EC τ}
    (hlt : idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) : wp Γ Q X (qLd32 base idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (addr32_u32 base idx) hlt hm hk
private theorem st_ld32_0 {R : M64} {base : B64} {xs : L32} {k : Val i32 → EC τ}
    (hlt : 0 < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[0]'hlt)) m) :
    wp Γ Q X (qL ⟨OpCode.sext 32 64, (qI 0, ())⟩ fun p1 =>
      qL ⟨OpCode.mul i64, (qV p1.fst, qI 4, ())⟩ fun p2 =>
      qL ⟨OpCode.add i64, (qV base, qV p2.fst, ())⟩ fun p3 => Expr.load i32 (qV p3.fst) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) rfl hlt hm hk
private theorem st_st32_arg {R : M64} {base : B64} {idx v : Arg Val i32} {vi val : B32}
    {xs : L32} {k : EC τ} (hi : idx.val = vi) (hv : v.val = val) (hlt : vi.toNat < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set vi.toNat val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (qL ⟨OpCode.zext 32 64, (idx, ())⟩ fun p1 =>
      qL ⟨OpCode.mul i64, (qV p1.fst, qI 4, ())⟩ fun p2 =>
      qL ⟨OpCode.add i64, (qV base, qV p2.fst, ())⟩ fun p3 => Expr.store v (qV p3.fst) k) m :=
  head_wp_zext hi (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (addr32_u32 base vi) hlt hm
      (fun m' hm' => hk m' (hv ▸ hm'))
private theorem st_sz32 {R : M64} {ar_p : B64} {c : B32} {ar : L32} {k : Val i32 → EC τ}
    (hlt : c.toNat + 2 < ar.length) (hm : (array (t := i32) ar_p ar ⋆ R) m)
    (hk : wp Γ Q X (k (ar[c.toNat + 2]'hlt)) m) : wp Γ Q X (qSz32 ar_p c k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide) (addr32_off2 ar_p c) hlt hm hk
private theorem st_offLd32 {R : M64} {ar_p : B64} {c i : B32} {ar : L32} {k : Val i32 → EC τ}
    (hlt : c.toNat + i.toNat + 3 < ar.length) (hm : (array (t := i32) ar_p ar ⋆ R) m)
    (hk : wp Γ Q X (k (ar[c.toNat + i.toNat + 3]'hlt)) m) : wp Γ Q X (qOffLd32 ar_p c i k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (addr32_off3i ar_p c i) hlt hm hk
private theorem st_ld8 {R : M64} {base : B64} {idx : B32} {xs : L8} {k : Val i8 → EC τ}
    (hlt : idx.toNat < xs.length) (hm : (array (t := i8) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) : wp Γ Q X (qLd8 base idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (addr8_u32 base idx) hlt hm hk
private theorem st_st8 {R : M64} {base : B64} {idx v : B32} {xs : L8} {k : EC τ}
    (hlt : idx.toNat < xs.length) (hm : (array (t := i8) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i8) base (xs.set idx.toNat (v.setWidth 8)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (qSt8 base idx v k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i8) (by decide) (addr8_u32 base idx) hlt hm hk
private theorem st_ld8_shl1 {R : M64} {base : B64} {p : B32} {xs : L8} {k : Val i8 → EC τ}
    (hlt : 2 * p.toNat < xs.length) (hm : (array (t := i8) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[2 * p.toNat]'hlt)) m) :
    wp Γ Q X (qZ64 p fun p1 => qL ⟨OpCode.sext 32 64, (qI 1, ())⟩ fun p2 =>
      qL ⟨OpCode.shl i64, (qV p1, qV p2.fst, ())⟩ fun p3 =>
      qL ⟨OpCode.add i64, (qV base, qV p3.fst, ())⟩ fun p4 => Expr.load i8 (qV p4.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (va := p.setWidth 64) (c := 1) rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (addr8_shl1 base p) hlt hm hk
private theorem st_jnz_eq_vi {n : Nat} {va vb : BitVec n} {e1 e2 : EC τ}
    (hT : va = vb → wp Γ Q X e1 m) (hF : va ≠ vb → wp Γ Q X e2 m) :
    wp Γ Q X (qL ⟨.cmp .eq (.bits n) .bool rfl, (qV va, qI vb, ())⟩ fun c => qB (qV c.1) e1 e2) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem st_jnz_ne_vv {n : Nat} {va vb : BitVec n} {e1 e2 : EC τ}
    (hT : va ≠ vb → wp Γ Q X e1 m) (hF : va = vb → wp Γ Q X e2 m) :
    wp Γ Q X (qL ⟨.cmp .ne (.bits n) .bool rfl, (qV va, qV vb, ())⟩ fun c => qB (qV c.1) e1 e2) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem st_jnz_ult_vv {n : Nat} {va vb : BitVec n} {e1 e2 : EC τ}
    (hT : va.toNat < vb.toNat → wp Γ Q X e1 m) (hF : ¬va.toNat < vb.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (qL ⟨.cmp .ult (.bits n) .bool rfl, (qV va, qV vb, ())⟩ fun c =>
      qB (qV c.1) e1 e2) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (of_decide_eq_false hf))
private theorem st_jnz_and_eq0 {x mask : B32} {e1 e2 : EC τ}
    (hT : (x &&& mask) = 0#32 → wp Γ Q X e1 m) (hF : (x &&& mask) ≠ 0#32 → wp Γ Q X e2 m) :
    wp Γ Q X (qOp32 (.and i32) x mask fun p => qCmp32 .eq (qV p) (qI 0) fun c =>
      qB (qV c) e1 e2) m := head_wp_and rfl rfl <| st_jnz_eq_vi hT hF
private theorem st_jnz_and_ne0 {x mask : B32} {e1 e2 : EC τ}
    (hT : (x &&& mask) ≠ 0#32 → wp Γ Q X e1 m) (hF : (x &&& mask) = 0#32 → wp Γ Q X e2 m) :
    wp Γ Q X (qOp32 (.and i32) x mask fun p => qCmp32 .ne (qV p) (qI 0) fun c =>
      qB (qV c) e1 e2) m := head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
  (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem st_jnz_sext8_eq0 {ld : B8} {e1 e2 : EC τ}
    (hT : ld.signExtend 32 = 0#32 → wp Γ Q X e1 m) (hF : ld.signExtend 32 ≠ 0#32 → wp Γ Q X e2 m) :
    wp Γ Q X (qCmp8 (.sext 8 32) .eq ld 0 fun r => qB (qV r) e1 e2) m :=
  head_wp_trunc_lit (by decide) rfl <| head_wp_sext rfl (by decide) <| head_wp_sext_lit (by decide)
    rfl <| head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem st_jnz_sext8_sgt0 {ld : B8} {e1 e2 : EC τ}
    (hT : (0#32 : B32).slt (ld.signExtend 32) = true → wp Γ Q X e1 m)
    (hF : (0#32 : B32).slt (ld.signExtend 32) = false → wp Γ Q X e2 m) :
    wp Γ Q X (qCmp8 (.sext 8 32) .sgt ld 0 fun r => qB (qV r) e1 e2) m :=
  head_wp_trunc_lit (by decide) rfl <| head_wp_sext rfl (by decide) <|
    head_wp_sext_lit (by decide) rfl <| head_wp_cmp_sgt rfl rfl <| head_wp_jnz rfl hT hF
private theorem st_ld8_sext0 {R : M64} {base : B64} {idx : B32} {xs : L8} {e1 e2 : EC τ}
    (hlt : idx.toNat < xs.length) (hm : (array (t := i8) base xs ⋆ R) m)
    (hT : (xs[idx.toNat]'hlt).signExtend 32 = 0#32 → wp Γ Q X e1 m)
    (hF : (xs[idx.toNat]'hlt).signExtend 32 ≠ 0#32 → wp Γ Q X e2 m) :
    wp Γ Q X (qLd8 base idx fun ld => qCmp8 (.sext 8 32) .eq ld 0 fun r => qB (qV r) e1 e2) m :=
  st_ld8 hlt hm <| st_jnz_sext8_eq0 hT hF
private theorem st_ld8_zext_eq {R : M64} {base : B64} {idx v vc : B32} {xs : L8} {e1 e2 : EC τ}
    (hlt : idx.toNat < xs.length) (hvc : (v.setWidth 8).setWidth 32 = vc)
    (hm : (array (t := i8) base xs ⋆ R) m)
    (hT : (xs[idx.toNat]'hlt).setWidth 32 = vc → wp Γ Q X e1 m)
    (hF : (xs[idx.toNat]'hlt).setWidth 32 ≠ vc → wp Γ Q X e2 m) :
    wp Γ Q X (qLd8 base idx fun ld => qCmp8 (.zext 8 32) .eq ld v fun r => qB (qV r) e1 e2) m :=
  st_ld8 hlt hm <| head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_zext_lit (by decide) hvc <| head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
      (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem st_ld8_xor1_ne0 {R : M64} {base : B64} {idx : B32} {xs : L8} {e1 e2 : EC τ}
    (hlt : (idx ^^^ 1#32).toNat < xs.length) (hm : (array (t := i8) base xs ⋆ R) m)
    (hT : (xs[(idx ^^^ 1#32).toNat]'hlt).setWidth 32 ≠ 0#32 → wp Γ Q X e1 m)
    (hF : (xs[(idx ^^^ 1#32).toNat]'hlt).setWidth 32 = 0#32 → wp Γ Q X e2 m) :
    wp Γ Q X (qOp32 (.xor i32) idx 1 fun p0 => qLd8 base p0 fun ld =>
      qCmp8 (.zext 8 32) .ne ld 0 fun r => qB (qV r) e1 e2) m :=
  head_wp_xor rfl rfl <| st_ld8 hlt hm <| head_wp_trunc_lit (by decide) rfl <|
    head_wp_zext rfl (by decide) <| head_wp_zext_lit (by decide) rfl <| head_wp_cmp_ne rfl rfl <|
    head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
end HeadKit

/-! ## 2. Large `nc` Positive Literal Garbage Marking & Heap Push (`ng_wp`) -/
section
variable {τ : List Ty} {Γ : Env} {X : XPost} {hp : B64} {F_cur : LLN}
  {h : FullHdr} {vs : ArrVals} {R : M64}
private noncomputable def hpE (hp scr_p : B64) (hidx v : B32) (J : Cont []) : EC τ :=
  qIdx32 scr_p hidx fun dst => qIdx32 scr_p hidx fun src => Expr.load i32 (qV src) fun ld =>
  qZ64 ld fun p38 => Expr.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_elim_heap_push"
    (qV hp, qV p38, qV v, ()) fun p => qL ⟨OpCode.trunc 64 32, (qV p.fst, ())⟩ fun p =>
  Expr.store (qV p.fst) (qV dst) (qJ J ())
private theorem hp_wp {Q : Post τ} (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (ag ni nr : B64) (hidx v : B32) (lm : L8) (fl ar ws1 : L32) (ss : L64) (scr tmp : L32)
    (m0 : Mem 64) (J : Cont []) (ctx : ResCtx F_cur h vs) (hhidx : hidx.toNat = bveHeapIdx h)
    (hws1 : ws1.length = 2 * h.max_vars.toNat) (hss : ss.length = h.max_vars.toNat)
    (hfr : ScrFrame vs.scratch_buf scr (bveHeapIdx h) (bveHeapIdx h + 1))
    (hhlen : (scr[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hm0 : ResHeap hp h vs R ag ni nr h.tmp_len lm fl ar ws1 ss scr tmp m0)
    (hCont : ∀ (ws1' : L32) (ss' : L64) (scr' : L32) (m' : Mem 64),
      ws1'.length = 2 * h.max_vars.toNat → ss'.length = h.max_vars.toNat →
      ScrFrame vs.scratch_buf scr' (bveHeapIdx h) (bveHeapIdx h + 1) →
      (scr'[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
      ResHeap hp h vs R ag ni nr h.tmp_len lm fl ar ws1' ss' scr' tmp m' → J () m') :
    wp Γ Q X (hpE hp h.scratch_buf hidx v J) m0 := by
  have hidx_lt : hidx.toNat < scr.length := by
    rw [hfr.1, ctx.scr, hhidx]; unfold bveHeapIdx
    by_cases hge : 16384 ≤ h.scratch_cap.toNat
    · rw [ite_eq_left hge]; exact Nat.lt_of_lt_of_le (by decide) hge
    · rw [ite_eq_right hge]; exact Nat.lt_of_lt_of_le (by decide) ctx.h1060
  unfold hpE
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    st_ld32 hidx_lt (rh_to_scr hm0) <| head_wp_zext rfl (by decide) <|
    wp_call_of_spec _ _ (hHPush _ _ _ X ?_)
  dsimp only [elimHeapPushSpec, vals, Arg.val]
  refine ⟨resHdr h ag ni nr h.tmp_len, vs.watch_vec, vs.watch_stk, vs.q_stamp, ws1, vs.score, ss,
    some vs.work_stk2, _, hp_arrs ctx hws1 hss, ctx.ws2, ctx.hwl, rh_to_hpush hm0,
    fun hlen' ws1' ss' m2 hws1' hss' hbd hm2 => ?_⟩
  have hbd' : hlen'.toNat ≤ h.cur_vars.toNat := by
    apply hbd; rw [bv32_z64_nat, ← hhidx, gD_eq hidx_lt] at *; exact hhlen
  have hcv32 : h.cur_vars.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt ctx.cv (Nat.lt_trans ctx.mx (by decide))
  refine head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i32) (by decide) (addr32_u32 h.scratch_buf hidx) hidx_lt
      (rh_to_scr (rh_of_hpush hm2)) fun m3 hm3 => head_wp_jump rfl rfl ?_
  have hsp := scr_set_hp hfr ctx.scr ctx.h1060 hcv32 hbd'
  exact hCont ws1' ss' (scr.set hidx.toNat (hlen'.setWidth 32)) m3 hws1' hss'
    (hhidx ▸ hsp.1) (hhidx ▸ hsp.2) (rh_of_scr hm3)
private noncomputable def ngCandE (vals_p fl_p cv : B64) (p nhdr : B32)
    (Js : Cont []) (kPush : Cont [] → EC τ) : EC τ :=
  qGrp [] (fun _ => qJ Js ()) fun Js => qZ64 p fun p11 =>
    qL ⟨OpCode.cmp CmpOp.ult i64 .bool rfl, (qV p11, qV cv, ())⟩ fun p12 =>
    qB (qV p12.fst) (qLd32 fl_p p fun ld =>
      qOp32 (OpCode.and i32) ld 1 fun p16 => qCmp32 CmpOp.ne (qV p16) (qI 0) fun p17 =>
      qB (qV p17) (qLd32 fl_p p fun ld => qOp32 (OpCode.and i32) ld 2 fun p21 =>
        qCmp32 CmpOp.eq (qV p21) (qI 0) fun p22 => qB (qV p22) (qZ64 p fun p23 =>
          qL ⟨OpCode.sext 32 64, (qI 1, ())⟩ fun p24 => qL ⟨OpCode.shl i64,
            (qV p23, qV p24.fst, ())⟩ fun p25 => qL ⟨OpCode.add i64, (qV vals_p,
            qV p25.fst, ())⟩ fun p26 => Expr.load i8 (qV p26.fst) fun ld => qCmp8
            (OpCode.sext 8 32) CmpOp.eq ld 0 fun b30 => qB (qV b30) (qGrp [] (fun _ =>
            kPush Js) fun Js => qOp32 (OpCode.and i32) nhdr 4194304 fun p31 =>
            qCmp32 CmpOp.eq (qV p31) (qI 0) fun p32 => qB (qV p32) (qIdx32 fl_p p fun dst =>
              qLd32 fl_p p fun ld => qOp32 (OpCode.or i32) ld 16 fun v =>
              Expr.store (qV v) (qV dst) (qJ Js ())) (qJ Js ())) (qJ Js ())) (qJ Js ()))
        (qJ Js ())) (qJ Js ())
private noncomputable def ngE (hp vals_p fl_p ar_p scr_p cv : B64) (nc hidx nsz l nhdr : B32)
    (JJ : Cont []) : EC τ :=
  qOp32 (OpCode.and i32) nhdr 524288 fun p => qCmp32 CmpOp.eq (qV p) (qI 0) fun p =>
  qB (qV p) (Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count" (qV hp, qV nhdr, ())
    fun _ => qIdx32 ar_p nc fun p_ar => qOp32 (OpCode.or i32) nhdr 524288 fun p1 =>
    Expr.store (qV p1) (qV p_ar) (qL ⟨OpCode.add i64, (qV hp, qI 472, ())⟩ fun p =>
    Expr.load i64 (qV p.fst) fun ld => qL ⟨OpCode.add i64, (qV ld, qI 3, ())⟩ fun p =>
    qZ64 nsz fun p2 => qL ⟨OpCode.add i64, (qV p.fst, qV p2, ())⟩ fun p =>
    qL ⟨OpCode.add i64, (qV hp, qI 472, ())⟩ fun p3 => Expr.store (qV p.fst) (qV p3.fst)
      (qLoop [i32] (fun Js1 p => qCmp32 CmpOp.ult (qV p.fst) (qV nsz) fun p4 => qB (qV p4)
        (qOffLd32 ar_p nc p.fst fun ld => qGrp [] (fun _ => qOp32 (OpCode.add i32) p.fst 1
          fun p => qJ Js1 (qV p, ())) fun Js => qCmp32 CmpOp.ne (qV ld) (qV l) fun p =>
          qB (qV p) (qOp32 (OpCode.lshr i32) ld 1 fun p =>
            ngCandE vals_p fl_p cv p nhdr Js (hpE hp scr_p hidx p))
          (qJ Js ())) (qJ JJ ())) (qI 0, ())))) (qJ JJ ())
private abbrev ResNgKSt : Type := B32 × L32 × L32 × L64 × L32
private abbrev ResNgSSt : Type := L32 × L32 × L64 × L32
private noncomputable def ResNgSInv (hp : B64) (h : FullHdr) (vs : ArrVals) (R : M64)
    (nc : B32) (ag1 ni1 nr1 : B64) (lm : L8) (ar1 tmp : L32) (s : ResNgSSt) (mS : Mem 64) : Prop :=
  s.1.length = h.max_vars.toNat ∧
    GInv hp h vs R nc lm tmp ⟨ag1, ni1, nr1, s.1, ar1, s.2.1, s.2.2.1, s.2.2.2⟩ mS
private noncomputable def ResNgKInv (hp : B64) (h : FullHdr) (vs : ArrVals) (R : M64)
    (nc nsz : B32) (ag1 ni1 nr1 : B64) (lm : L8) (ar1 tmp : L32) (s : ResNgKSt) (mK : Mem 64) :
    Prop := s.1.toNat ≤ nsz.toNat ∧ ResNgSInv hp h vs R nc ag1 ni1 nr1 lm ar1 tmp s.2 mK
private noncomputable def ResNgFlagMiniInv (h : FullHdr) (vs : ArrVals) (R_fv : M64) (flF : L32)
    (mF : Mem 64) : Prop := flF.length = h.max_vars.toNat ∧ BveFlagsRel vs.values vs.flags flF ∧
  (array (t := i32) h.flags flF ⋆ (array (t := i8) h.values vs.values ⋆ R_fv)) mF
private theorem ng_cand_wp {Q : Post τ} {R_fv SInv : M64} {uv nhdr : B32} {flK : L32} {mK : Mem 64}
    {Js : Cont []} {kPush : Cont [] → EC τ} (ctx : ResCtx F_cur h vs)
    (hflK : flK.length = h.max_vars.toNat) (hfrelK : BveFlagsRel vs.values vs.flags flK)
    (hm_fv : (array (t := i32) h.flags flK ⋆ (array (t := i8) h.values vs.values ⋆ R_fv)) mK)
    (hS0 : SInv mK) (hJs : ∀ mS, SInv mS → Js () mS)
    (hPush : ∀ (flF : L32) (mF : Mem 64) (Ju : Cont []), flF.length = h.max_vars.toNat →
      BveFlagsRel vs.values vs.flags flF →
      (array (t := i32) h.flags flF ⋆ (array (t := i8) h.values vs.values ⋆ R_fv)) mF →
      (∀ m', SInv m' → Ju () m') → wp Γ Q X (kPush Ju) mF) :
    wp Γ Q X (ngCandE h.values h.flags h.cur_vars uv nhdr Js kPush) mK := by
  unfold ngCandE
  refine wp_join_group (ts := []) (fun _ m => SInv m)
    (fun _ _ mS hS => head_wp_jump rfl rfl (hJs mS hS)) fun Ju hJu =>
    head_wp_zext rfl (by decide) <| st_jnz_ult_vv (fun huv_lt' => ?_)
      (fun _ => head_wp_jump rfl rfl (hJu () mK hS0))
  have huv_lt : uv.toNat < h.cur_vars.toNat := by rwa [bv32_z64_nat] at huv_lt'
  have huv_fl : uv.toNat < flK.length := hflK.symm ▸ Nat.lt_of_lt_of_le huv_lt ctx.cv
  have h2_lt : 2 * uv.toNat < vs.values.length :=
    ctx.va.symm ▸ lt_two_mv (Nat.mul_lt_mul_of_pos_left huv_lt (by decide)) ctx.cv
  refine st_ld32 huv_fl hm_fv <| st_jnz_and_ne0 (fun _ =>
    st_ld32 huv_fl hm_fv <| st_jnz_and_eq0 (fun _ =>
      st_ld8_shl1 h2_lt (sep_s2 hm_fv) <| st_jnz_sext8_eq0 (fun hv0 =>
        wp_join_state (ts := []) (α := L32) (fun _ => ()) (ResNgFlagMiniInv h vs R_fv)
          (fun _ flF mF hF => hPush flF mF Ju hF.1 hF.2.1 hF.2.2 (fun m' hs' => hJu () m' hs'))
          fun _ hJf => st_jnz_and_eq0 (fun _ =>
            head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
            st_ld32 huv_fl hm_fv <| head_wp_or rfl rfl <|
            wp_store_array (t := i32) (by decide) (addr32_u32 h.flags uv) huv_fl hm_fv
              fun mF hmF => head_wp_jump rfl rfl <| hJf _ mF
                ⟨by rw [List.length_set]; exact hflK,
                  fl_rel_set hfrelK huv_fl (by rw [gD_eq h2_lt]; exact sx32_z hv0), hmF⟩)
            (fun _ => head_wp_jump rfl rfl (hJf flK mK ⟨hflK, hfrelK, hm_fv⟩)))
        (fun _ => head_wp_jump rfl rfl (hJu () mK hS0)))
      (fun _ => head_wp_jump rfl rfl (hJu () mK hS0)))
    (fun _ => head_wp_jump rfl rfl (hJu () mK hS0))
private theorem ng_wp {Q : Post τ} (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) (nc hidx l : B32) (lm : L8)
    (tmp : L32) (m0 : Mem 64) (JJ : Cont []) (ctx : ResCtx F_cur h vs)
    (hcr2 : nc.toNat + 2 < vs.arena.length) (hhidx : hidx.toNat = bveHeapIdx h)
    (hnc_nb : (nc &&& 0x80000000#32) = 0#32) (hnc_ar : nc.toNat < vs.arena.length)
    (hsz_bd : nc.toNat + 3 + (vs.arena[nc.toNat + 2]'hcr2).toNat ≤ vs.arena.length)
    (hhlen : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hm0 : RH0 hp h vs R lm tmp m0) (hCont : ∀ g' m', GInv hp h vs R nc lm tmp g' m' → JJ () m') :
    wp Γ Q X (ngE hp h.values h.flags h.arena h.scratch_buf h.cur_vars nc hidx
      (vs.arena[nc.toNat + 2]'hcr2) l (vs.arena[nc.toNat]'hnc_ar) JJ) m0 := by
  have hg0 := g0_ok h vs ctx.ws1 ctx.ss hhlen nc
  let nsz := vs.arena[nc.toNat + 2]'hcr2
  obtain ⟨ni1, nr1, hdec_eq⟩ := resHdr_dec h h.arena_garbage h.num_irred h.num_redundant
    h.tmp_len (vs.arena[nc.toNat]'hnc_ar)
  rw [hdr_self] at hdec_eq; unfold ngE
  refine st_jnz_and_eq0 (fun _ => wp_call_of_spec _ _ (hDec _ _ _ X ?_))
    (fun _ => head_wp_jump rfl rfl (hCont (g0 h vs) m0 ⟨hg0, hm0⟩))
  dsimp only [decClauseCountSpec, vals, Arg.val]
  refine ⟨h, _, by have h0 := rh_to_hdr hm0; rw [hdr_self] at h0; exact h0, fun m1 hm1 => ?_⟩
  rw [hdec_eq] at hm1
  refine st_or_ar hnc_ar (sep_s5 hm1) fun m1a hm1a => ?_
  let ar1 := vs.arena.set nc.toNat ((vs.arena[nc.toNat]'hnc_ar) ||| 0x00080000#32)
  have hgarb1 : GateClausesMarkedGarb (fun i => (nc &&& 0x80000000#32) = 0#32 ∧ i = nc.toNat)
      vs.arena ar1 := ⟨List.length_set, fun i hi => by
    by_cases hin : i = nc.toNat
    · subst hin; rw [List.getElem?_set_self hnc_ar]
      exact Or.inr ⟨⟨hnc_nb, rfl⟩, by rw [gD_eq hnc_ar]⟩
    · rw [List.getElem?_set_ne (Ne.symm hin)]; exact Or.inl rfl⟩
  let ag1 := h.arena_garbage + 3#64 + nsz.setWidth 64
  refine st_ng_ag (sep_u5 hm1a) fun m2 hm2 => ?_
  rw [hdr_ag] at hm2
  refine wp_while_state1 (t := i32) (α := ResNgKSt) (fun s => s.1)
    (fun s => nsz.toNat - s.1.toNat) (ResNgKInv hp h vs R nc nsz ag1 ni1 nr1 lm ar1 tmp)
    (fun _ hK => head_wp_jump rfl rfl <|
      hK (0#32, vs.flags, vs.work_stk1, vs.sim_sig, vs.scratch_buf) m2
        ⟨Nat.zero_le _, ctx.fl, ⟨hg0.fl_rel, hgarb1, hg0.scr_fr, hhlen, ctx.ws1, ctx.ss⟩,
          rh_of_hdr hm2⟩) ?_
  intro _ sK mK hsK hK
  refine st_jnz_ult_vv (fun hqk_lt => ?_) (fun _ => head_wp_jump rfl rfl <|
    hCont ⟨ag1, ni1, nr1, sK.2.1, ar1, sK.2.2.1, sK.2.2.2.1, sK.2.2.2.2⟩ mK hsK.2.2)
  have hqk1_n := bv1_add hqk_lt nsz.isLt
  have har1_lt : nc.toNat + sK.1.toNat + 3 < ar1.length := by
    rw [List.length_set, ← Nat.add_right_comm]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqk_lt (nc.toNat + 3)) hsz_bd
  refine st_offLd32 har1_lt (sep_s5 (rh_to_hdr hsK.2.2.2)) <|
    wp_join_state (ts := []) (α := ResNgSSt) (fun _ => ())
      (ResNgSInv hp h vs R nc ag1 ni1 nr1 lm ar1 tmp)
      (fun _ sS mS hS => head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hK (sK.1 + 1#32, sS) mS
        (by dsimp only; rw [hqk1_n]; exact Nat.sub_succ_lt_self nsz.toNat sK.1.toNat hqk_lt)
        ⟨hqk1_n ▸ Nat.succ_le_of_lt hqk_lt, hS⟩)
      fun _ hJs => st_jnz_ne_vv (fun _ => head_wp_lshr_imm (c := 1) rfl rfl <| ng_cand_wp
        (SInv := fun mS => ∃ s : ResNgSSt, ResNgSInv hp h vs R nc ag1 ni1 nr1 lm ar1 tmp s mS)
        ctx hsK.2.1 hsK.2.2.1.fl_rel (rh_to_fv hsK.2.2.2) ⟨sK.2, hsK.2⟩
        (fun mS hS => hJs hS.choose mS hS.choose_spec)
        (fun flF mF Ju hflF hfrelF hmF hJu =>
          hp_wp hHPush ag1 ni1 nr1 hidx _ lm flF ar1 sK.2.2.1 sK.2.2.2.1 sK.2.2.2.2 tmp mF Ju ctx
            hhidx hsK.2.2.1.ws1_l hsK.2.2.1.ss_l hsK.2.2.1.scr_fr hsK.2.2.1.hlen (rh_of_fv hmF)
            fun ws1' ss' scr' m' h1' h2' h3' h4' h5' => hJu m' ⟨(flF, ws1', ss', scr'),
              ⟨hflF, ⟨hfrelF, hsK.2.2.1.garb, h3', h4', h1', h2'⟩, h5'⟩⟩))
        (fun _ => head_wp_jump rfl rfl (hJs sK.2 mK hsK.2))

/-! ## 3. Phase 1 (`p1_wp`) and Phase 3 + Cleanup (`p3_cln_wp`) -/
private noncomputable def p1LgE (vals_p lm_p ar_p : B64) (l0 pc : B32) (J1 : Cont []) : EC τ :=
  qSz32 ar_p pc fun ld7 => qLoop [i32] (fun Js1 p => qCmp32 CmpOp.ult (qV p.fst) (qV ld7) fun p2 =>
    qB (qV p2) (qOffLd32 ar_p pc p.fst fun ld => qGrp [] (fun _ => qOp32 (OpCode.add i32)
      p.fst 1 fun p => qJ Js1 (qV p, ())) fun Js => qCmp32 CmpOp.ne (qV ld) (qV l0) fun p =>
      qB (qV p) (qLd8 vals_p ld fun ld8 => qCmp8 (OpCode.sext 8 32) CmpOp.eq ld8 0 fun b =>
        qB (qV b) (qSt8 lm_p ld 1 (qJ Js ())) (qJ Js ())) (qJ Js ())) (qJ J1 ())) (qI 0, ())
private noncomputable def p1E (vals_p lm_p ar_p : B64) (l0 pc : B32) (J1 : Cont []) : EC τ :=
  qOp32 (OpCode.and i32) pc 2147483648 fun p => qCmp32 CmpOp.ne (qV p) (qI 0) fun p =>
  qB (qV p) (qOp32 (OpCode.and i32) pc 2147483647 fun p => qGrp [] (fun _ => qJ J1 ()) fun Js =>
    qLd8 vals_p p fun ld => qCmp8 (OpCode.sext 8 32) CmpOp.eq ld 0 fun b =>
    qB (qV b) (qSt8 lm_p p 1 (qJ Js ())) (qJ Js ())) (p1LgE vals_p lm_p ar_p l0 pc J1)
private noncomputable def ResP1L (F_cur : LLN) (h : FullHdr) (vs : ArrVals) (l0 pc : B32)
    (R_p1 : M64) (n : Nat) (lmJ : L8) (mJ : Mem 64) : Prop :=
  RLS h vs l0 pc 0 lmJ vs.tmp_lits ∧ P1Ok h vs l0 pc lmJ ∧
  (∀ j < n, let x := (vs.arena[pc.toNat + 3 + j]?.getD 0#32).toNat
    x ≠ l0.toNat → vs.values[x]?.getD 0#8 = 0#8 → lmJ[x]?.getD 0#8 = 1#8) ∧
  (∀ j < n, cov F_cur l0.toNat lmJ vs.tmp_lits 0 (vs.arena[pc.toNat + 3 + j]?.getD 0#32).toNat) ∧
  (array (t := i8) h.lit_mark lmJ ⋆ (array (t := i8) h.values vs.values ⋆
    (array (t := i32) h.arena vs.arena ⋆ R_p1))) mJ
private theorem p1_lg_wp {Q : Post τ} {R_p1 : M64} (l0 pc : B32) (m : Mem 64) (J1 : Cont [])
    (ctx : ResCtx F_cur h vs) (hclr : LitMarksClear h.max_vars.toNat vs.lit_mark)
    (hpc_ok : PcOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena l0.toNat pc)
    (hpc_nb : (pc &&& 0x80000000#32) = 0#32)
    (hnsat : ∀ l ∈ arenaClauseLits vs.arena pc.toNat, l ≠ l0.toNat → vs.values[l]?.getD 0#8 ≠ 1#8)
    (hm0 : (array (t := i8) h.lit_mark vs.lit_mark ⋆ (array (t := i8) h.values vs.values ⋆
      (array (t := i32) h.arena vs.arena ⋆ R_p1))) m)
    (hJ1 : ∀ lm1 m1, RLS h vs l0 pc 0 lm1 vs.tmp_lits → P1Ok h vs l0 pc lm1 →
      PMrk vs.values vs.arena l0.toNat pc lm1 → PCov F_cur vs l0 pc 0 lm1 vs.tmp_lits →
      (array (t := i8) h.lit_mark lm1 ⋆ (array (t := i8) h.values vs.values ⋆
        (array (t := i32) h.arena vs.arena ⋆ R_p1))) m1 → J1 () m1) :
    wp Γ Q X (p1LgE h.values h.lit_mark h.arena l0 pc J1) m := by
  have hst0 := rls_init (cv := h.cur_vars.toNat) (ar := vs.arena) (l0 := l0.toNat) (pc := pc)
    (pcLits := pLits vs.arena pc) ctx.lm ctx.tmp hclr
  have h1ok0 : P1Ok h vs l0 pc vs.lit_mark := fun x hx h1 => by
    rw [hclr x hx] at h1; exact absurd h1 (by decide)
  obtain ⟨hC1_eq, _, hpc_ll, hcr2_lt, hbd⟩ := pc_lg_bd (ctx.ar.symm ▸ ctx.al) ctx.ha hpc_ok hpc_nb
  let psz := vs.arena[pc.toNat + 2]'hcr2_lt
  have hsz_pc : arenaClauseSize vs.arena pc.toNat = psz.toNat := by
    unfold arenaClauseSize; rw [gD_eq hcr2_lt]
  unfold p1LgE
  refine st_sz32 hcr2_lt (sep_s3 hm0) <| wp_while_state1 (t := i32) (α := B32 × L8) (fun s => s.1)
    (fun s => psz.toNat - s.1.toNat)
    (fun s mL => s.1.toNat ≤ psz.toNat ∧ ResP1L F_cur h vs l0 pc R_p1 s.1.toNat s.2 mL)
    (fun _ hL => head_wp_jump rfl rfl <| hL (0#32, vs.lit_mark) m
      ⟨Nat.zero_le _, hst0, h1ok0, fun _ hj => absurd hj (Nat.not_lt_zero _),
        fun _ hj => absurd hj (Nat.not_lt_zero _), hm0⟩) ?_
  intro _ sL mL hsL hL
  refine st_jnz_ult_vv (fun hi_lt => ?_) (fun hnl => head_wp_jump rfl rfl ?_)
  · obtain ⟨hcr3i, hbi⟩ := lg_it_bd ctx.cv ctx.va hsL.2.1.lm_len hpc_ll hcr2_lt hbd hi_lt
    let lcur := vs.arena[pc.toNat + sL.1.toNat + 3]'hcr3i
    have hl_mem : lcur.toNat ∈ arenaClauseLits vs.arena pc.toNat := by
      rw [arenaClauseLits_mem_iff (by rw [hsz_pc]; exact hbd)]
      exact ⟨sL.1.toNat, by rw [hsz_pc]; exact hi_lt, by rw [hbi.2.2.2.2.2.2]⟩
    refine st_offLd32 hcr3i (sep_s3 hsL.2.2.2.2.2) <| wp_join_state (ts := []) (α := L8)
      (fun _ => ()) (ResP1L F_cur h vs l0 pc R_p1 (sL.1.toNat + 1))
      (fun _ lmJ mJ hJ => head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hL (sL.1 + 1#32, lmJ) mJ
        (by dsimp only; rw [hbi.1]; exact Nat.sub_succ_lt_self psz.toNat sL.1.toNat hi_lt)
        ⟨hbi.1 ▸ Nat.succ_le_of_lt hi_lt, hJ.1, hJ.2.1, hbi.1 ▸ hJ.2.2.1, hbi.1 ▸ hJ.2.2.2.1,
          hJ.2.2.2.2⟩)
      fun _ hJ => st_jnz_ne_vv (fun hne_bv =>
        st_ld8_sext0 hbi.2.2.1 (sep_s2 hsL.2.2.2.2.2) (fun hv0 =>
          st_st8 hbi.2.2.2.1 hsL.2.2.2.2.2 fun m2 hm2 => head_wp_jump rfl rfl (by
            have hpm := p1_mark hsL.2.1 hsL.2.2.1 (lt_two_mv hbi.2.1 ctx.cv) hbi.2.2.1 hv0
              ((pLits_nb hpc_nb).symm ▸ hl_mem) (fun _ => bv_ne_nat hne_bv)
            exact hJ _ m2 ⟨hpm.1, hpm.2,
              step_j_lm (fun x b => x ≠ l0.toNat → vs.values[x]?.getD 0#8 = 0#8 → b = 1#8)
                hbi.2.2.2.1 hbi.2.2.2.2.2.2 (fun _ _ => rfl) hsL.2.2.2.1,
              step_j_lt (cov F_cur l0.toNat (sL.2.set lcur.toNat 1#8) vs.tmp_lits 0)
                (fun j hj => cov_m1 hbi.2.2.2.1 (hsL.2.2.2.2.1 j hj)) hbi.2.2.2.2.2.2
                (by unfold cov; rw [gD_ss hbi.2.2.2.1]; exact Or.inr (Or.inl rfl)), hm2⟩))
          (fun hvnz => head_wp_jump rfl rfl <| hJ sL.2 mL ⟨hsL.2.1, hsL.2.2.1,
            step_j_lt (fun x => x ≠ l0.toNat → vs.values[x]?.getD 0#8 = 0#8 →
              sL.2[x]?.getD 0#8 = 1#8) hsL.2.2.2.1 hbi.2.2.2.2.2.2
              (fun _ hv0 => absurd hv0 (sx32_ne0 hbi.2.2.1 hvnz)),
            step_j_lt (cov F_cur l0.toNat sL.2 vs.tmp_lits 0) hsL.2.2.2.2.1 hbi.2.2.2.2.2.2
              (Or.inr (Or.inr (Or.inr (vals_f_ne1 ctx.hvals hbi.2.1 hbi.2.2.1
                (hnsat _ hl_mem (bv_ne_nat hne_bv)) hvnz)))), hsL.2.2.2.2.2⟩))
        (fun heq_bv => head_wp_jump rfl rfl <| hJ sL.2 mL ⟨hsL.2.1, hsL.2.2.1,
          step_j_lt (fun x => x ≠ l0.toNat → vs.values[x]?.getD 0#8 = 0#8 → sL.2[x]?.getD 0#8 = 1#8)
            hsL.2.2.2.1 hbi.2.2.2.2.2.2 (fun hne _ => absurd (congrArg BitVec.toNat heq_bv) hne),
          step_j_lt (cov F_cur l0.toNat sL.2 vs.tmp_lits 0) hsL.2.2.2.2.1 hbi.2.2.2.2.2.2
            (Or.inl (congrArg BitVec.toNat heq_bv)), hsL.2.2.2.2.2⟩)
  · have hi_eq : sL.1.toNat = psz.toNat := eq_of_le_not_lt hsL.1 hnl
    refine hJ1 sL.2 mL hsL.2.1 hsL.2.2.1 (fun l hl hv0 => ?_) (fun l hl => ?_) hsL.2.2.2.2.2
    · have hl' := (pOth_nb hpc_nb).mp hl
      rw [arenaClauseLits_mem_iff (by rw [hsz_pc]; exact hbd)] at hl'
      obtain ⟨j, hj, rfl⟩ := hl'.1
      exact hsL.2.2.2.1 j (by rw [hi_eq, ← hsz_pc]; exact hj) hl'.2 hv0
    · rw [hC1_eq, arenaClauseLits_mem_iff (by rw [hsz_pc]; exact hbd)] at hl
      obtain ⟨j, hj, rfl⟩ := hl; exact hsL.2.2.2.2.1 j (by rw [hi_eq, ← hsz_pc]; exact hj)
private theorem p1_wp {Q : Post τ} (l0 pc : B32) (m : Mem 64) (J1 : Cont [])
    (ctx : ResCtx F_cur h vs) (hclr : LitMarksClear h.max_vars.toNat vs.lit_mark)
    (hpc_ok : PcOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena l0.toNat pc)
    (hpc_nsat : if (pc &&& 0x80000000#32) ≠ 0#32 then
        vs.values[(pc &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 ≠ 1#8
      else ∀ l ∈ arenaClauseLits vs.arena pc.toNat, l ≠ l0.toNat → vs.values[l]?.getD 0#8 ≠ 1#8)
    (hm0 : RH0 hp h vs R vs.lit_mark vs.tmp_lits m)
    (hJ1 : ∀ lm1 m1, P1Inv hp F_cur h vs R l0 pc lm1 m1 → J1 () m1) :
    wp Γ Q X (p1E h.values h.lit_mark h.arena l0 pc J1) m := by
  have hst0 : RLS h vs l0 pc 0 vs.lit_mark vs.tmp_lits := rls_init ctx.lm ctx.tmp hclr
  have h1ok0 : P1Ok h vs l0 pc vs.lit_mark := fun x hx h1 => by
    rw [hclr x hx] at h1; exact absurd h1 (by decide)
  unfold p1E
  refine st_jnz_and_ne0 (fun hpc_bin => ?_) (fun hpc_nb => ?_)
  · have hpc_bin : (pc &&& 0x80000000#32) ≠ 0#32 := hpc_bin
    have hbb := pc_bin_bd ctx.cv ctx.va ctx.lm hpc_ok hpc_bin
    have hnsat : vs.values[(pc &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 ≠ 1#8 := by
      rw [ite_eq_left hpc_bin] at hpc_nsat; exact hpc_nsat
    refine head_wp_and rfl rfl <|
      wp_join_state (ts := []) (α := L8) (fun _ => ()) (P1Inv hp F_cur h vs R l0 pc)
        (fun _ lm' m' hinv => head_wp_jump rfl rfl (hJ1 lm' m' hinv))
        fun _ hJb => st_ld8_sext0 hbb.2.2.1 (sep_s2 (rh_to_lvat hm0))
          (fun hv0 => st_st8 hbb.2.2.2 (rh_to_lvat hm0) fun m1 hm1 => head_wp_jump rfl rfl (by
            have hpm := p1_mark hst0 h1ok0 (lt_two_mv hbb.2.1 ctx.cv) hbb.2.2.1 hv0
              ((pLits_bin hpc_bin).symm ▸ List.mem_singleton.mpr rfl) (fun hn => absurd hn hpc_bin)
            refine hJb _ m1 ⟨hpm.1, hpm.2, fun x hx _ => ?_, fun x hx => ?_, rh_of_lvat hm1⟩
            · rw [pOth_bin hpc_bin] at hx; subst hx; rw [gD_ss hbb.2.2.2]
            · rw [hbb.1] at hx; rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inl rfl
              rw [List.mem_singleton.mp hx']; unfold cov; rw [gD_ss hbb.2.2.2]
              exact Or.inr (Or.inl rfl)))
          (fun hvnz => head_wp_jump rfl rfl <| hJb vs.lit_mark m ⟨hst0, h1ok0,
            fun x hx hv0 => (by
              rw [pOth_bin hpc_bin] at hx; subst hx
              exact absurd hv0 (sx32_ne0 hbb.2.2.1 hvnz)),
            fun x hx => (by
              rw [hbb.1] at hx; rcases List.mem_cons.mp hx with rfl | hx'
              · exact Or.inl rfl
              · rw [List.mem_singleton.mp hx']
                exact Or.inr (Or.inr (Or.inr (vals_f_ne1 ctx.hvals hbb.2.1 hbb.2.2.1 hnsat hvnz)))),
            hm0⟩)
  · have hpc_nb : (pc &&& 0x80000000#32) = 0#32 := hpc_nb
    have hnsat : ∀ l ∈ arenaClauseLits vs.arena pc.toNat, l ≠ l0.toNat →
        vs.values[l]?.getD 0#8 ≠ 1#8 := by
      rw [ite_eq_right (fun hn => hn hpc_nb)] at hpc_nsat; exact hpc_nsat
    exact p1_lg_wp l0 pc m J1 ctx hclr hpc_ok hpc_nb hnsat (rh_to_lvat hm0)
      fun lm1 m1 hst1 h1ok1 hpm1 hpc1 hm1_lva =>
        hJ1 lm1 m1 ⟨hst1, h1ok1, hpm1, hpc1, rh_of_lvat hm1_lva⟩
private noncomputable def p3RetE (hp lm_p tmp_p : B64) (rl3 : B32) (taut ul : Bool) : EC [i32] :=
  qLoop [i32] (fun Js p3 => qCmp32 CmpOp.ult (qV p3.fst) (qV rl3) fun p4 => qB (qV p4)
    (qLd32 tmp_p p3.fst fun ld => qSt8 lm_p ld 0
      (qOp32 (OpCode.add i32) p3.fst 1 fun p => qJ Js (qV p, ())))
    (qZ64 rl3 fun p => qL ⟨OpCode.add i64, (qV hp, qI 192, ())⟩ fun p5 =>
      Expr.store (qV p) (qV p5.fst) (qB (qV taut) (Expr.ret (qI 0, ()))
        (qGrp [i32] (fun p => Expr.ret (qV p.fst, ()))
          fun Js => qB (qV ul) (qJ Js (qI 2, ())) (qJ Js (qI 1, ())))))) (qI 0, ())
private noncomputable def p3C1E (ar_p lm_p : B64) (pc : B32) (Jc : Cont []) : EC τ :=
  qOp32 (OpCode.and i32) pc 2147483648 fun p => qCmp32 CmpOp.ne (qV p) (qI 0) fun p =>
  qB (qV p) (qOp32 (OpCode.and i32) pc 2147483647 fun p => qSt8 lm_p p 0 (qJ Jc ()))
    (qSz32 ar_p pc fun ld => qLoop [i32] (fun Js1 p => qCmp32 CmpOp.ult (qV p.fst) (qV ld)
      fun p2 => qB (qV p2) (qOffLd32 ar_p pc p.fst fun ld => qSt8 lm_p ld 0
        (qOp32 (OpCode.add i32) p.fst 1 fun p => qJ Js1 (qV p, ()))) (qJ Jc ())) (qI 0, ()))
private noncomputable def p3PcPushE (vals_p lm_p tmp_p : B64) (l0 ld rlL : B32)
    (Js : Cont [i32]) : EC τ :=
  qCmp32 CmpOp.ne (qV ld) (qV l0) fun p8 => qB (qV p8) (qLd8 vals_p ld
    fun ld1 => qCmp8 (OpCode.sext 8 32) CmpOp.eq ld1 0 fun p14 => qB (qV p14) (qLd8 lm_p ld
      fun ld2 => qCmp8 (OpCode.zext 8 32) CmpOp.eq ld2 1 fun p20 => qB (qV p20) (qSt8 lm_p ld 3
        (qSt32 tmp_p rlL ld (qOp32 (OpCode.add i32) rlL 1 fun q => qJ Js (qV q, ()))))
        (qJ Js (qV rlL, ()))) (qJ Js (qV rlL, ()))) (qJ Js (qV rlL, ()))
private noncomputable def p3PcE (vals_p ar_p lm_p tmp_p : B64) (l0 pc rl : B32)
    (JsOut : Cont [i32]) : EC τ := qSz32 ar_p pc fun ld => qLoop [i32, i32] (fun Js1 p =>
  qCmp32 CmpOp.ult (qV p.snd.fst) (qV ld) fun p1 => qB (qV p1) (qOffLd32 ar_p pc p.snd.fst
    fun ld => qGrp [i32] (fun p8 => qOp32 (OpCode.add i32) p.snd.fst 1 fun q => qJ Js1 (qV p8.fst,
      qV q, ())) fun Js => p3PcPushE vals_p lm_p tmp_p l0 ld p.fst Js)
    (qJ JsOut (qV p.fst, ()))) (qV rl, qI 0, ())
private noncomputable def p3ClnE (hp vals_p ar_p lm_p tmp_p : B64) (l0 pc rl : B32) (taut : Bool) :
    EC [i32] := qGrp [i32] (fun p => qGrp [.bool] (fun p1 => qGrp [] (fun _ =>
  p3RetE hp lm_p tmp_p p.fst taut p1.fst) fun Js => p3C1E ar_p lm_p pc Js) fun Js => qB (qV taut)
  (qJ Js (qI false, ())) (qCmp32 CmpOp.eq (qV p.fst) (qI 1) fun p => qB (qV p)
    (qL ⟨OpCode.sext 32 64, (qI 0, ())⟩ fun p => qL ⟨OpCode.mul i64, (qV p.fst, qI 4, ())⟩ fun p =>
      qL ⟨OpCode.add i64, (qV tmp_p, qV p.fst, ())⟩ fun p => Expr.load i32 (qV p.fst) fun ld =>
      qLd8 lm_p ld fun ld => qCmp8 (OpCode.zext 8 32) CmpOp.eq ld 3 fun b => qB (qV b)
        (qJ Js (qI true, ())) (qJ Js (qI false, ()))) (qJ Js (qI false, ())))) fun Js =>
  qB (qV taut) (qJ Js (qV rl, ())) (qGrp [i32] (fun p => qJ Js (qV p.fst, ())) fun Js =>
    qOp32 (OpCode.and i32) pc 2147483648 fun p => qCmp32 CmpOp.ne (qV p) (qI 0) fun p => qB (qV p)
      (qOp32 (OpCode.and i32) pc 2147483647 fun p => qGrp [i32] (fun p => qJ Js (qV p.fst, ()))
        fun Js => qLd8 vals_p p fun ld => qCmp8 (OpCode.sext 8 32) CmpOp.eq ld 0 fun b =>
        qB (qV b) (qLd8 lm_p p fun ld => qCmp8 (OpCode.zext 8 32) CmpOp.eq ld 1 fun b =>
          qB (qV b) (qSt8 lm_p p 3 (qSt32 tmp_p rl p (qOp32 (OpCode.add i32) rl 1 fun p =>
            qJ Js (qV p, ())))) (qJ Js (qV rl, ()))) (qJ Js (qV rl, ())))
      (p3PcE vals_p ar_p lm_p tmp_p l0 pc rl Js))
private theorem u8_ne1 {b : B8} (hn : ¬ BitVec.setWidth 32 b = 1#32) : b ≠ 1#8 :=
  fun hb => hn (by rw [hb]; rfl)
private theorem recC_lt {cv al lit : Nat} {ar : L32} {w : B32} (ha : ArenaClausesInv F_cur cv al ar)
    (hb : BveEntryOk F_cur cv al ar lit w) (hlit : lit < 2 * cv) :
    ∀ x ∈ recC ar lit w, x < 2 * cv := by
  unfold BveEntryOk at hb; unfold recC; by_cases hc : (w &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc] at hb ⊢; intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hlit
    rw [List.mem_singleton.mp hx']; exact hb.1
  · rw [ite_eq_right hc] at hb ⊢; exact ha.lits_lt w.toNat hb.1 hb.2
private theorem entails_no1 {mv cv al l0 : Nat} {ar : L32} {pc nc : B32} {lm : L8} {tmp : L32}
    {rl : Nat} (hcv : cv ≤ mv) (ha : ArenaClausesInv F_cur cv al ar) (hl0 : l0 < 2 * cv)
    (hpc : PcOk F_cur cv al ar l0 pc) (hnc : BveEntryOk F_cur cv al ar (l0 ^^^ 1) nc)
    (hc1 : ∀ x ∈ recC ar l0 pc, cov F_cur l0 lm tmp rl x)
    (hc2 : ∀ x ∈ recC ar (l0 ^^^ 1) nc, cov F_cur (l0 ^^^ 1) lm tmp rl x)
    (hno1 : ∀ x < 2 * mv, lm[x]?.getD 0#8 ≠ 1#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (tLits tmp rl)) := by
  have hlt1 := pcEnt_lt hpc hl0; have hlt2 := recC_lt ha hnc (elim_nat_xor1_lt_two_mul hl0)
  refine @resolve_lit _ l0 _ _ _ (pcEnt_ent hpc) (recC_ent ha hnc) (fun x hx => ?_) (fun x hx => ?_)
  · rcases hc1 x hx with h1 | h2 | h3 | h4; exact Or.inl h1
    exact absurd h2 (hno1 x (lt_two_mv (hlt1 x hx) hcv))
    exact Or.inr (Or.inl h3); exact Or.inr (Or.inr h4)
  · rcases hc2 x hx with h1 | h2 | h3 | h4; exact Or.inl h1
    exact absurd h2 (hno1 x (lt_two_mv (hlt2 x hx) hcv))
    exact Or.inr (Or.inl h3); exact Or.inr (Or.inr h4)
private noncomputable def resExitVs (vs : ArrVals) (lmK : L8) (g : GOut) (tmp3 : L32) : ArrVals :=
  { vs with lit_mark := lmK, flags := g.fl, arena := g.ar, work_stk1 := g.ws1,
            sim_sig := g.ss, scratch_buf := g.scr, tmp_lits := tmp3 }
private theorem p3_exit {Q : Post [i32]} (l0 pc nc rl3 r : B32) (g : GOut) (lmK : L8) (tmp3 : L32)
    (mF : Mem 64) (ctx : ResCtx F_cur h vs) (hg : GOk h vs nc g)
    (hlmK_l : lmK.length = 2 * h.max_vars.toNat) (htmp3_l : tmp3.length = h.max_vars.toNat)
    (hrl3_le : rl3.toNat ≤ h.cur_vars.toNat) (hclrK : LitMarksClear h.max_vars.toNat lmK)
    (hr : r = 0#32 ∨ r = 1#32 ∨ r = 2#32)
    (hnp : r = 1#32 → rl3.toNat = 1 → ¬pOth vs.arena l0.toNat pc (tmp3[0]?.getD 0#32).toNat)
    (hnz : r ≠ 0#32 → (∀ k < rl3.toNat, (tmp3[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      ((tmp3.take rl3.toNat).map fun x => x.toNat / 2).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause ((tmp3.take rl3.toNat).map BitVec.toNat)))
    (hmF : ResHeap hp h vs R g.ag g.ni g.nr (rl3.setWidth 64) lmK g.fl g.ar g.ws1 g.ss g.scr
      tmp3 mF) (hQ : ResPostQ hp F_cur h vs R l0 pc nc Q) : Q (r, ()) mF := by
  have htl_eq := bv32_z64_nat rl3
  exact hQ r g.ag g.ni g.nr (rl3.setWidth 64) (resExitVs vs lmK g tmp3) mF
    (arrLens_upd ctx.hlens hlmK_l (hg.fl_rel.1.trans ctx.fl) (hg.garb.1.trans ctx.ar) hg.ws1_l
      hg.ss_l (hg.scr_fr.1.trans ctx.scr) htmp3_l) rfl rfl rfl rfl rfl hclrK hg.fl_rel hg.garb
    hg.scr_fr hg.hlen (htl_eq ▸ hrl3_le) hr (fun hr1 htl1 => by
      have hn := hnp hr1 (by rw [← htl_eq, htl1]; rfl)
      by_cases hbin : (pc &&& 0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hbin]; exact fun heq => hn ((pOth_bin hbin).mpr heq)
      · rw [ite_eq_right hbin]; exact fun l hl hne heq =>
          hn (by unfold pOth; rw [ite_eq_right hbin]; exact ⟨heq ▸ hl, heq ▸ hne⟩))
    (htl_eq ▸ hnz) (rh_to_arrSet hmF)
private noncomputable def ResRetKInv (hp : B64) (h : FullHdr) (rl3 : B32) (g : GOut)
    (tmp3 : L32) (R_ret : M64) (s : B32 × L8) (mK : Mem 64) : Prop :=
  s.1.toNat ≤ rl3.toNat ∧ s.2.length = 2 * h.max_vars.toNat ∧
    (∀ x < 2 * h.max_vars.toNat, s.2[x]?.getD 0#8 ≠ 0#8 →
      ∃ j, s.1.toNat ≤ j ∧ j < rl3.toNat ∧ x = (tmp3[j]?.getD 0#32).toNat) ∧
    (Eq ((resHdr h g.ag g.ni g.nr h.tmp_len).At hp) ⋆ (array (t := i8) h.lit_mark s.2 ⋆
      (array (t := i32) h.tmp_lits tmp3 ⋆ R_ret))) mK
private theorem p3_ret_wp {Q : Post [i32]} (l0 pc nc rl3 : B32) (taut ul : Bool) (g : GOut)
    (lmC : L8) (tmp3 : L32) (mC : Mem 64) (ctx : ResCtx F_cur h vs) (hg : GOk h vs nc g)
    (htmp3_l : tmp3.length = h.max_vars.toNat) (hrl3_le : rl3.toNat ≤ h.cur_vars.toNat)
    (hlits3 : ∀ k < rl3.toNat, (tmp3[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hnd3 : ((tmp3.take rl3.toNat).map fun x => x.toNat / 2).Nodup)
    (hent3 : taut = false → (cnfOfClauses F_cur).EntailsClause (cnfClause (tLits tmp3 rl3.toNat)))
    (hno_pc1 : taut = false → rl3.toNat = 1 → ul = false →
      ¬pOth vs.arena l0.toNat pc (tmp3[0]?.getD 0#32).toNat)
    (hlmC_l : lmC.length = 2 * h.max_vars.toNat) (hmC : RH hp h vs R g lmC tmp3 mC)
    (hsuppC : ∀ x < 2 * h.max_vars.toNat, lmC[x]?.getD 0#8 ≠ 0#8 → x ∈ tLits tmp3 rl3.toNat)
    (hQ : ResPostQ hp F_cur h vs R l0 pc nc Q) :
    wp Γ Q X (p3RetE hp h.lit_mark h.tmp_lits rl3 taut ul) mC := by
  unfold p3RetE
  refine wp_while_state1 (t := i32) (α := B32 × L8) (fun s => s.1)
    (fun s => rl3.toNat - s.1.toNat)
    (ResRetKInv hp h rl3 g tmp3 (RHHltRest h vs R g.fl g.ar g.ws1 g.ss g.scr))
    (fun _ hK => head_wp_jump rfl rfl <| hK (0#32, lmC) mC ⟨Nat.zero_le _, hlmC_l,
      fun x hx hnz => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hsuppC x hx hnz)
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hy; rw [List.length_take] at hj
        refine ⟨j, Nat.zero_le _, Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _), ?_⟩
        rw [gD_eq (Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)), ← hget, List.getElem_take],
      rh_to_hlt hmC⟩) ?_
  intro _ sK mK hsK hK
  refine st_jnz_ult_vv (fun hk_lt => ?_) (fun hnl => ?_)
  · have hk_tmp : sK.1.toNat < tmp3.length :=
      htmp3_l.symm ▸ Nat.lt_of_lt_of_le hk_lt (Nat.le_trans hrl3_le ctx.cv)
    have hget_k := gD_eq hk_tmp 0#32
    have hlit_lm : (tmp3[sK.1.toNat]'hk_tmp).toNat < sK.2.length :=
      hsK.2.1.symm ▸ lt_two_mv (hget_k ▸ hlits3 sK.1.toNat hk_lt) ctx.cv
    refine st_ld32 hk_tmp (sep_s3 hsK.2.2.2) <| st_st8 hlit_lm (sep_s2 hsK.2.2.2) fun mK' hmK' =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl (by
        have hk1_n := bv1_add hk_lt rl3.isLt
        have hct := clr_tmp hsK.2.1 (congrArg BitVec.toNat hget_k).symm hsK.2.2.1
        exact hK (sK.1 + 1#32, sK.2.set (tmp3[sK.1.toNat]'hk_tmp).toNat 0#8) mK'
          (by dsimp only; rw [hk1_n]; exact Nat.sub_succ_lt_self rl3.toNat sK.1.toNat hk_lt)
          ⟨hk1_n ▸ Nat.succ_le_of_lt hk_lt, hct.1, fun x hx hnz =>
            let ⟨j, hj1, hj2, hxj⟩ := hct.2 x hx hnz; ⟨j, hk1_n ▸ hj1, hj2, hxj⟩, sep_s2 hmK'⟩)
  · have hk_eq := eq_of_le_not_lt hsK.1 hnl
    have hclrK : LitMarksClear h.max_vars.toNat sK.2 := fun x hx =>
      Classical.byContradiction fun hnz => by
        obtain ⟨j, hj1, hj2, _⟩ := hsK.2.2.1 x hx hnz; exact Nat.not_lt_of_le (hk_eq ▸ hj1) hj2
    refine head_wp_zext rfl (by decide) <|
      st_st_hdr (by decide) (FullHdr.slice_tmp_len (resHdr h g.ag g.ni g.nr h.tmp_len))
        (FullHdr.set_tmp_len_toBytes _ (rl3.setWidth 64)) hsK.2.2.2 fun mF hmF => ?_
    rw [hdr_tl] at hmF
    refine head_wp_jnz rfl
      (fun _ => head_wp_ret rfl (p3_exit l0 pc nc rl3 0#32 g sK.2 tmp3 mF ctx hg hsK.2.1 htmp3_l
        hrl3_le hclrK (Or.inl rfl) (fun hn => absurd hn (by decide))
        (fun hn => absurd hn (by decide)) (rh_of_hlt hmF) hQ))
      (fun hntaut => wp_join_group (ts := [i32])
        (fun r m' => (r.1 = 2#32 ∧ ul = true ∨ r.1 = 1#32 ∧ ul = false) ∧ m' = mF)
        (fun _ r _ hr => hr.2.symm ▸ head_wp_ret rfl (by
          rcases hr.1 with ⟨heq, _⟩ | ⟨heq, huf⟩ <;> rw [heq]
          · exact p3_exit l0 pc nc rl3 2#32 g sK.2 tmp3 mF ctx hg hsK.2.1 htmp3_l hrl3_le hclrK
              (Or.inr (Or.inr rfl)) (fun hn => absurd hn (by decide))
              (fun _ => ⟨hlits3, hnd3, hent3 hntaut⟩) (rh_of_hlt hmF) hQ
          · exact p3_exit l0 pc nc rl3 1#32 g sK.2 tmp3 mF ctx hg hsK.2.1 htmp3_l hrl3_le hclrK
              (Or.inr (Or.inl rfl)) (fun _ h1 => hno_pc1 hntaut h1 huf)
              (fun _ => ⟨hlits3, hnd3, hent3 hntaut⟩) (rh_of_hlt hmF) hQ))
        fun _ hJr => head_wp_jnz rfl
          (fun hul => head_wp_jump rfl rfl (hJr (2#32, ()) mF ⟨Or.inl ⟨rfl, hul⟩, rfl⟩))
          (fun hul => head_wp_jump rfl rfl (hJr (1#32, ()) mF ⟨Or.inr ⟨rfl, hul⟩, rfl⟩)))
private noncomputable def ResC1LpInv (h : FullHdr) (vs : ArrVals) (pc rl3 : B32) (g : GOut)
    (lm3 : L8) (tmp3 : L32) (psz : Nat) (R_c1 : M64) (s : B32 × L8) (mL : Mem 64) : Prop :=
  s.1.toNat ≤ psz ∧ s.2.length = 2 * h.max_vars.toNat ∧
    (∀ j < s.1.toNat, s.2[(g.ar[pc.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 = 0#8) ∧
    (∀ x < 2 * h.max_vars.toNat, s.2[x]?.getD 0#8 ≠ 0#8 →
      (lm3[x]?.getD 0#8 = 1#8 ∧ x ∈ pLits vs.arena pc) ∨ x ∈ tLits tmp3 rl3.toNat) ∧
    (array (t := i8) h.lit_mark s.2 ⋆ (array (t := i32) h.arena g.ar ⋆ R_c1)) mL
private theorem p3_c1_wp {Q : Post τ} {R_c1 : M64} (l0 pc nc rl3 : B32) (g : GOut) (lm3 : L8)
    (tmp3 : L32) (m3 : Mem 64) (Jc : Cont []) (ctx : ResCtx F_cur h vs) (hg : GOk h vs nc g)
    (hpc_ok : PcOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena l0.toNat pc)
    (hnc_ok : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (l0.toNat ^^^ 1) nc)
    (hst3 : RLS h vs l0 pc rl3.toNat lm3 tmp3)
    (hm3_la : (array (t := i8) h.lit_mark lm3 ⋆ (array (t := i32) h.arena g.ar ⋆ R_c1)) m3)
    (hCont : ∀ lmC mC, lmC.length = 2 * h.max_vars.toNat →
      (∀ x < 2 * h.max_vars.toNat, lmC[x]?.getD 0#8 ≠ 0#8 → x ∈ tLits tmp3 rl3.toNat) →
      (array (t := i8) h.lit_mark lmC ⋆ (array (t := i32) h.arena g.ar ⋆ R_c1)) mC → Jc () mC) :
    wp Γ Q X (p3C1E h.arena h.lit_mark pc Jc) m3 := by
  have hclr_base : ∀ x < 2 * h.max_vars.toNat, lm3[x]?.getD 0#8 ≠ 0#8 →
      (lm3[x]?.getD 0#8 = 1#8 ∧ x ∈ pLits vs.arena pc) ∨ x ∈ tLits tmp3 rl3.toNat :=
    fun x hx hnz => by
      rcases hst3.lm_supp x hx hnz with h1 | hm; exact Or.inl ⟨h1, hst3.lm_one_pc x hx h1⟩
      exact Or.inr hm
  unfold p3C1E
  refine st_jnz_and_ne0 (fun hpc_bin => ?_) (fun hpc_nb => ?_)
  · have hl_mv : (pc &&& 0x7FFFFFFF#32).toNat < lm3.length :=
      hst3.lm_len.symm ▸ lt_two_mv (pLits_lt hpc_ok _ (by rw [pLits_bin hpc_bin]; simp)) ctx.cv
    refine head_wp_and rfl rfl <| st_st8 hl_mv hm3_la fun mC hmC => head_wp_jump rfl rfl ?_
    have hcl := clr_lm (pcLits := pLits vs.arena pc) (rl := rl3.toNat)
      (l := (pc &&& 0x7FFFFFFF#32).toNat) hst3.lm_len hclr_base
    refine hCont _ mC hcl.1 (fun x hx hnz => ?_) hmC
    rcases hcl.2 x hx hnz with ⟨_, hmem⟩ | htmp
    · rw [pLits_bin hpc_bin, List.mem_singleton] at hmem
      rw [hmem, gD_ss hl_mv] at hnz; exact absurd rfl hnz
    · exact htmp
  · obtain ⟨hcr2_0, hpc2_ar2, hgb⟩ := pc_garb_bd ctx hpc_ok hnc_ok hg.garb hpc_nb
    let psz := g.ar[pc.toNat + 2]'hpc2_ar2
    refine st_sz32 hpc2_ar2 (sep_s2 hm3_la) <| wp_while_state1 (t := i32) (α := B32 × L8)
      (fun s => s.1) (fun s => psz.toNat - s.1.toNat)
      (ResC1LpInv h vs pc rl3 g lm3 tmp3 psz.toNat R_c1)
      (fun _ hL => head_wp_jump rfl rfl <| hL (0#32, lm3) m3
        ⟨Nat.zero_le _, hst3.lm_len, fun _ hj => absurd hj (Nat.not_lt_zero _), hclr_base, hm3_la⟩)
      ?_
    intro _ sL mL hsL hL
    refine st_jnz_ult_vv (fun hi_lt => ?_) (fun hnl => head_wp_jump rfl rfl ?_)
    · obtain ⟨hcr3i, hbi⟩ := lg_it_bdg (2 * h.max_vars.toNat) ctx.cv hgb.2.1 hcr2_0 hgb.2.2.2.2.1
        (hgb.2.2.2.1.trans hgb.2.2.1.symm) hpc2_ar2 hgb.2.2.2.2.2.1 hgb.2.2.2.2.2.2.2 hi_lt rfl
      have hlm_idx : (g.ar[pc.toNat + sL.1.toNat + 3]'hcr3i).toNat < sL.2.length :=
        hsL.2.1.symm ▸ hbi.2.2.1
      refine st_offLd32 hcr3i (sep_s2 hsL.2.2.2.2) <| st_st8 hlm_idx hsL.2.2.2.2 fun mL' hmL' =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl (by
          have hcl := clr_lm hsL.2.1 hsL.2.2.2.1
            (l := (g.ar[pc.toNat + sL.1.toNat + 3]'hcr3i).toNat)
          refine hL (sL.1 + 1#32, sL.2.set (g.ar[pc.toNat + sL.1.toNat + 3]'hcr3i).toNat 0#8) mL'
            (by dsimp only; rw [hbi.1]; exact Nat.sub_succ_lt_self psz.toNat sL.1.toNat hi_lt)
            ⟨hbi.1 ▸ Nat.succ_le_of_lt hi_lt, hcl.1, ?_, hcl.2, hmL'⟩
          dsimp only; rw [hbi.1]
          exact step_j_lm (fun _ b => b = 0#8) hlm_idx hbi.2.2.2 rfl hsL.2.2.1)
    · have hi_eq := eq_of_le_not_lt hsL.1 hnl
      refine hCont sL.2 mL hsL.2.1 (fun x hx hnz => ?_) hsL.2.2.2.2
      rcases hsL.2.2.2.1 x hx hnz with ⟨_, hmem⟩ | htmp
      · rw [pLits_nb hpc_nb, arenaClauseLits_mem_iff
          (by rw [hgb.2.2.2.2.2.2.1]; exact hgb.2.2.2.2.1)] at hmem
        obtain ⟨j, hj, rfl⟩ := hmem
        have h3 := hgb.2.2.2.2.2.2.2 j (by rw [← hgb.2.2.2.2.2.2.1]; exact hj)
        have hclr_j := hsL.2.2.1 j
          (by rw [hi_eq, hgb.2.2.2.2.2.1, ← hgb.2.2.2.2.2.2.1]; exact hj)
        rw [h3] at hclr_j; exact absurd hclr_j hnz
      · exact htmp
private theorem pc_push {l0 pc nc rl lit : B32} {lm : L8} {tmp : L32}
    (hst : RLS h vs l0 pc rl.toNat lm tmp) (h1ok : P1Ok h vs l0 pc lm)
    (hpc_c : PCov F_cur vs l0 pc rl.toNat lm tmp) (hnc_c : NCov F_cur vs l0 nc rl.toNat lm tmp)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmx : h.max_vars.toNat < 2 ^ 29)
    (hl_lt : lit.toNat < 2 * h.cur_vars.toNat) (hpc_nd : ((pLits vs.arena pc).map (· / 2)).Nodup)
    (hl_lm : lit.toNat < lm.length) (h1 : BitVec.setWidth 32 (lm[lit.toNat]'hl_lm) = 1#32) :
    let lm' := lm.set lit.toNat 3#8; let tmp' := tmp.set rl.toNat lit
    rl.toNat < tmp.length ∧ (rl + 1#32).toNat = rl.toNat + 1 ∧
    RLS h vs l0 pc (rl + 1#32).toNat lm' tmp' ∧ P1Ok h vs l0 pc lm' ∧
    PCov F_cur vs l0 pc (rl + 1#32).toNat lm' tmp' ∧
    NCov F_cur vs l0 nc (rl + 1#32).toNat lm' tmp' := by
  have hmk1 := lm_o hl_lm h1; obtain ⟨hrl_lt, hst3, hpush3⟩ := rls_ppc hst hcv hl_lt hpc_nd hmk1
  have hrl1 := bv1_add hrl_lt (Nat.lt_of_le_of_lt hcv (Nat.lt_trans hmx (by decide)))
  refine ⟨hst.tmp_len.symm ▸ Nat.lt_of_lt_of_le hrl_lt hcv, hrl1, hrl1 ▸ hst3,
    lm1_set h1ok (by decide) hl_lm,
    fun x hx => hrl1 ▸ cov_ppc (hpc_c x hx) hpush3, fun x hx => hrl1 ▸ cov_ppc (hnc_c x hx) hpush3⟩
private noncomputable def ResP3L (F_cur : LLN) (h : FullHdr) (vs : ArrVals) (l0 pc nc : B32)
    (g : GOut) (R_p3 : M64) (n : Nat) (rlL : B32) (lmL : L8) (tmpL : L32) (mL : Mem 64) : Prop :=
  RLS h vs l0 pc rlL.toNat lmL tmpL ∧ P1Ok h vs l0 pc lmL ∧ PCov F_cur vs l0 pc rlL.toNat lmL tmpL ∧
  NCov F_cur vs l0 nc rlL.toNat lmL tmpL ∧
  (∀ j < n, lmL[(g.ar[pc.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8) ∧
  (array (t := i8) h.lit_mark lmL ⋆ (array (t := i8) h.values vs.values ⋆
    (array (t := i32) h.arena g.ar ⋆ (array (t := i32) h.tmp_lits tmpL ⋆ R_p3)))) mL
private theorem p3_pc_push_wp {Q : Post τ} {R_p3p : M64} {l0 pc nc lit rlL : B32} {lmL : L8}
    {tmpL : L32} {mL : Mem 64} {Js : Cont [i32]} {iNat : Nat} (ctx : ResCtx F_cur h vs) (arP : L32)
    (hpc_nb : (pc &&& 0x80000000#32) = 0#32) (hpc_nd : ((pLits vs.arena pc).map (· / 2)).Nodup)
    (hl_lt : lit.toNat < 2 * h.cur_vars.toNat) (hl_get : arP[pc.toNat + 3 + iNat]?.getD 0#32 = lit)
    (hstL : RLS h vs l0 pc rlL.toNat lmL tmpL) (h1okL : P1Ok h vs l0 pc lmL)
    (hpcL : PCov F_cur vs l0 pc rlL.toNat lmL tmpL) (hncL : NCov F_cur vs l0 nc rlL.toNat lmL tmpL)
    (hno1L : ∀ j < iNat, lmL[(arP[pc.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8)
    (hmL : (array (t := i8) h.lit_mark lmL ⋆ (array (t := i8) h.values vs.values ⋆
      (array (t := i32) h.tmp_lits tmpL ⋆ R_p3p))) mL)
    (hJ : ∀ rlJ lmJ tmpJ mJ, RLS h vs l0 pc rlJ.toNat lmJ tmpJ → P1Ok h vs l0 pc lmJ →
      PCov F_cur vs l0 pc rlJ.toNat lmJ tmpJ → NCov F_cur vs l0 nc rlJ.toNat lmJ tmpJ →
      (∀ j < iNat + 1, lmJ[(arP[pc.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8) →
      (array (t := i8) h.lit_mark lmJ ⋆ (array (t := i8) h.values vs.values ⋆
        (array (t := i32) h.tmp_lits tmpJ ⋆ R_p3p))) mJ → Js (rlJ, ()) mJ) :
    wp Γ Q X (p3PcPushE h.values h.lit_mark h.tmp_lits l0 lit rlL Js) mL := by
  have hl_mv := lt_two_mv hl_lt ctx.cv
  have hl_va : lit.toNat < vs.values.length := ctx.va.symm ▸ hl_mv
  have hl_lm : lit.toNat < lmL.length := hstL.lm_len.symm ▸ hl_mv
  unfold p3PcPushE
  refine st_jnz_ne_vv (fun _ =>
    st_ld8_sext0 hl_va (sep_s2 hmL) (fun _ =>
      st_ld8_zext_eq hl_lm rfl hmL (fun hmk1 => by
        have hp := pc_push hstL h1okL hpcL hncL ctx.cv ctx.mx hl_lt hpc_nd hl_lm hmk1
        exact st_st8 hl_lm hmL fun _ hm2 => st_st32_arg rfl rfl hp.1 (sep_s3 hm2) fun m3 hm3 =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJ (rlL + 1#32) _ _ m3 hp.2.2.1 hp.2.2.2.1
            hp.2.2.2.2.1 hp.2.2.2.2.2
            (step_j_lm (fun _ b => b ≠ 1#8) hl_lm hl_get (by decide) hno1L) (sep_u3 hm3))
        (fun hne1 => head_wp_jump rfl rfl <| hJ rlL lmL tmpL mL hstL h1okL hpcL hncL
          (step_j_lt (fun l => lmL[l]?.getD 0#8 ≠ 1#8) hno1L hl_get
            (by rw [gD_eq hl_lm]; exact u8_ne1 hne1)) hmL))
      (fun hvnz => head_wp_jump rfl rfl <| hJ rlL lmL tmpL mL hstL h1okL hpcL hncL
        (step_j_lt (fun l => lmL[l]?.getD 0#8 ≠ 1#8) hno1L hl_get
          (fun h1 => sx32_ne0 hl_va hvnz (h1okL _ hl_mv h1).1)) hmL))
    (fun heq => head_wp_jump rfl rfl <| hJ rlL lmL tmpL mL hstL h1okL hpcL hncL
      (step_j_lt (fun l => lmL[l]?.getD 0#8 ≠ 1#8) hno1L hl_get
        (fun h1 => (h1okL _ hl_mv h1).2 hpc_nb (congrArg BitVec.toNat heq))) hmL)
private theorem p3_pc_wp {Q : Post τ} {R_p3 : M64} (l0 pc nc rl : B32) (g : GOut) (lm2 : L8)
    (tmp2 : L32) (m2 : Mem 64) (Js : Cont [i32]) (ctx : ResCtx F_cur h vs) (hg : GOk h vs nc g)
    (hl0 : l0.toNat < 2 * h.cur_vars.toNat)
    (hpc_ok : PcOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena l0.toNat pc)
    (hnc_ok : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (l0.toNat ^^^ 1) nc)
    (hpc_nb : (pc &&& 0x80000000#32) = 0#32) (hst2 : RLS h vs l0 pc rl.toNat lm2 tmp2)
    (h1ok2 : P1Ok h vs l0 pc lm2) (hpc_c : PCov F_cur vs l0 pc rl.toNat lm2 tmp2)
    (hnc_c : NCov F_cur vs l0 nc rl.toNat lm2 tmp2)
    (hm2_lvat : (array (t := i8) h.lit_mark lm2 ⋆ (array (t := i8) h.values vs.values ⋆
      (array (t := i32) h.arena g.ar ⋆ (array (t := i32) h.tmp_lits tmp2 ⋆ R_p3)))) m2)
    (hJb : ∀ rl3 lm3 tmp3 m3, RLS h vs l0 pc rl3.toNat lm3 tmp3 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause (tLits tmp3 rl3.toNat)) →
      (array (t := i8) h.lit_mark lm3 ⋆ (array (t := i8) h.values vs.values ⋆
        (array (t := i32) h.arena g.ar ⋆ (array (t := i32) h.tmp_lits tmp3 ⋆ R_p3)))) m3 →
      Js (rl3, ()) m3) :
    wp Γ Q X (p3PcE h.values h.arena h.lit_mark h.tmp_lits l0 pc rl Js) m2 := by
  have hpc_nd := pLits_nd hpc_ok
  obtain ⟨hcr2_0, hpc2_ar2, hgb⟩ := pc_garb_bd ctx hpc_ok hnc_ok hg.garb hpc_nb
  let psz := g.ar[pc.toNat + 2]'hpc2_ar2
  unfold p3PcE
  refine st_sz32 hpc2_ar2 (sep_s3 hm2_lvat) <| wp_while_state (α := B32 × B32 × L8 × L32)
    (fun s => (s.1, s.2.1, ())) (fun s => psz.toNat - s.2.1.toNat)
    (fun s mL => s.2.1.toNat ≤ psz.toNat ∧
      ResP3L F_cur h vs l0 pc nc g R_p3 s.2.1.toNat s.1 s.2.2.1 s.2.2.2 mL)
    (fun _ hL => head_wp_jump rfl rfl <| hL (rl, 0#32, lm2, tmp2) m2
      ⟨Nat.zero_le _, hst2, h1ok2, hpc_c, hnc_c, fun _ hj => absurd hj (Nat.not_lt_zero _),
        hm2_lvat⟩) ?_
  intro _ sL mL hsL hL
  refine st_jnz_ult_vv (fun hi_lt => ?_) (fun hnl => head_wp_jump rfl rfl ?_)
  · obtain ⟨hcr3i, hbi⟩ := lg_it_bdg (2 * h.max_vars.toNat) ctx.cv hgb.2.1 hcr2_0 hgb.2.2.2.2.1
      (hgb.2.2.2.1.trans hgb.2.2.1.symm) hpc2_ar2 hgb.2.2.2.2.2.1 hgb.2.2.2.2.2.2.2 hi_lt rfl
    refine st_offLd32 hcr3i (sep_s3 hsL.2.2.2.2.2.2) <|
      wp_join_state1 (t := i32) (α := B32 × L8 × L32) (fun s => s.1)
        (fun s mJ => ResP3L F_cur h vs l0 pc nc g R_p3 (sL.2.1.toNat + 1) s.1 s.2.1 s.2.2 mJ)
        (fun _ sJ mJ hJ => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hL (sJ.1, sL.2.1 + 1#32, sJ.2.1, sJ.2.2) mJ
            (by dsimp only; rw [hbi.1]; exact Nat.sub_succ_lt_self psz.toNat sL.2.1.toNat hi_lt)
            ⟨hbi.1 ▸ Nat.succ_le_of_lt hi_lt, hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2.1,
              hbi.1 ▸ hJ.2.2.2.2.1, hJ.2.2.2.2.2⟩)
        fun _ hJ => p3_pc_push_wp (R_p3p := array (t := i32) h.arena g.ar ⋆ R_p3)
          ctx g.ar hpc_nb hpc_nd hbi.2.1 hbi.2.2.2 hsL.2.1 hsL.2.2.1 hsL.2.2.2.1 hsL.2.2.2.2.1
          hsL.2.2.2.2.2.1 (sep_mono_r (fun _ => sep_mono_r (fun _ => sep_s2)) hsL.2.2.2.2.2.2)
          fun rlJ lmJ tmpJ mJ h1' h2' h3' h4' h5' hmJ_p => hJ (rlJ, lmJ, tmpJ) mJ
            ⟨h1', h2', h3', h4', h5', sep_mono_r (fun _ => sep_mono_r (fun _ => sep_s2)) hmJ_p⟩
  · have hi_eq := eq_of_le_not_lt hsL.1 hnl
    have hno1 : ∀ x < 2 * h.max_vars.toNat, sL.2.2.1[x]?.getD 0#8 ≠ 1#8 := fun x hx h1 => by
      have hmem := hsL.2.1.lm_one_pc x hx h1
      rw [pLits_nb hpc_nb, arenaClauseLits_mem_iff
        (by rw [hgb.2.2.2.2.2.2.1]; exact hgb.2.2.2.2.1)] at hmem
      obtain ⟨j, hj, rfl⟩ := hmem
      have h3 := hgb.2.2.2.2.2.2.2 j (by rw [← hgb.2.2.2.2.2.2.1]; exact hj)
      have hno := hsL.2.2.2.2.2.1 j
        (by rw [hi_eq, hgb.2.2.2.2.2.1, ← hgb.2.2.2.2.2.2.1]; exact hj)
      rw [h3] at hno; exact hno h1
    exact hJb sL.1 sL.2.2.1 sL.2.2.2 mL hsL.2.1
      (entails_no1 ctx.cv ctx.ha hl0 hpc_ok hnc_ok hsL.2.2.2.1 hsL.2.2.2.2.1 hno1) hsL.2.2.2.2.2.2
private theorem bin_no1 {mv : Nat} {ar : L32} {pc : B32} {lm : L8}
    (h1pc : ∀ x < 2 * mv, lm[x]?.getD 0#8 = 1#8 → x ∈ pLits ar pc)
    (hbin : (pc &&& 0x80000000#32) ≠ 0#32)
    (hne1 : lm[(pc &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 ≠ 1#8) :
    ∀ x < 2 * mv, lm[x]?.getD 0#8 ≠ 1#8 := fun x hx h1 => by
  have hpc_m := h1pc x hx h1
  rw [pLits_bin hbin, List.mem_singleton] at hpc_m; exact hne1 (hpc_m ▸ h1)
private abbrev ResP3St : Type := B32 × L8 × L32
private noncomputable def ResP3Inv (hp : B64) (F_cur : LLN) (h : FullHdr) (vs : ArrVals)
    (R : M64) (l0 pc : B32) (taut : Bool) (g : GOut) (s : ResP3St) (m3 : Mem 64) : Prop :=
  RLS h vs l0 pc s.1.toNat s.2.1 s.2.2 ∧
    (taut = false → (cnfOfClauses F_cur).EntailsClause (cnfClause (tLits s.2.2 s.1.toNat))) ∧
    RH hp h vs R g s.2.1 s.2.2 m3
private noncomputable def ResC1Inv (hp : B64) (h : FullHdr) (vs : ArrVals) (R : M64) (rl3 : B32)
    (g : GOut) (tmp3 : L32) (lmC : L8) (mC : Mem 64) : Prop :=
  lmC.length = 2 * h.max_vars.toNat ∧
    (∀ x < 2 * h.max_vars.toNat, lmC[x]?.getD 0#8 ≠ 0#8 → x ∈ tLits tmp3 rl3.toNat) ∧
    RH hp h vs R g lmC tmp3 mC
private theorem p3_cln_wp {Q : Post [i32]} (l0 pc nc rl : B32) (taut : Bool) (g : GOut) (lm2 : L8)
    (tmp2 : L32) (m2 : Mem 64) (ctx : ResCtx F_cur h vs) (hg : GOk h vs nc g)
    (hl0 : l0.toNat < 2 * h.cur_vars.toNat)
    (hpc_ok : PcOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena l0.toNat pc)
    (hnc_ok : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (l0.toNat ^^^ 1) nc)
    (hst2 : RLS h vs l0 pc rl.toNat lm2 tmp2) (h1ok2 : P1Ok h vs l0 pc lm2) (hcov2 : taut = false →
      PCov F_cur vs l0 pc rl.toNat lm2 tmp2 ∧ NCov F_cur vs l0 nc rl.toNat lm2 tmp2)
    (hm2 : RH hp h vs R g lm2 tmp2 m2) (hQ : ResPostQ hp F_cur h vs R l0 pc nc Q) :
    wp Γ Q X (p3ClnE hp h.values h.arena h.lit_mark h.tmp_lits l0 pc rl taut) m2 := by
  have hpc_nd := pLits_nd hpc_ok; unfold p3ClnE
  refine wp_join_state1 (t := i32) (α := ResP3St) (fun s => s.1)
    (ResP3Inv hp F_cur h vs R l0 pc taut g) ?_ ?_
  · intro _ s3 m3 h3
    refine wp_join_state1 (t := .bool) (α := Bool) (fun s => s)
      (fun ul m' => (taut = false → s3.1 = 1#32 → ul = false →
        s3.2.1[(s3.2.2[0]?.getD 0#32).toNat]?.getD 0#8 ≠ 3#8) ∧ m' = m3) ?_ ?_
    · intro _ ul m' hul
      have hno_pc1 : taut = false → s3.1.toNat = 1 → ul = false →
          ¬pOth vs.arena l0.toNat pc (s3.2.2[0]?.getD 0#32).toNat := fun ht h1 huf hpo => by
        have h0_tmp : 0 < s3.2.2.length := h3.1.tmp_len.symm ▸ Nat.lt_of_lt_of_le
          (h1 ▸ (by decide : 0 < 1)) (Nat.le_trans h3.1.n_le ctx.cv)
        have hmem : (s3.2.2[0]?.getD 0#32).toNat ∈ tLits s3.2.2 s3.1.toNat := by
          unfold tLits; refine List.mem_map.mpr
            ⟨s3.2.2[0]'h0_tmp, ?_, congrArg BitVec.toNat (gD_eq h0_tmp 0#32).symm⟩
          rw [List.mem_iff_getElem]
          exact ⟨0, by rw [List.length_take]; exact Nat.lt_min.mpr ⟨h1 ▸ (by decide), h0_tmp⟩,
            List.getElem_take⟩
        exact hul.1 ht (BitVec.eq_of_toNat_eq h1) huf (h3.1.tmp_pc3 _ hmem hpo)
      refine wp_join_state (ts := []) (α := L8) (fun _ => ()) (ResC1Inv hp h vs R s3.1 g s3.2.2)
        (fun _ lmC mC hC => p3_ret_wp l0 pc nc s3.1 taut ul g lmC s3.2.2 mC ctx hg h3.1.tmp_len
          h3.1.n_le h3.1.lits_lt h3.1.vars_nodup h3.2.1 hno_pc1 hC.1 hC.2.2 hC.2.1 hQ)
        fun _ hJc1 => p3_c1_wp l0 pc nc s3.1 g s3.2.1 s3.2.2 _ _ ctx hg hpc_ok hnc_ok h3.1
          (hul.2.symm ▸ sep_mono_r (fun _ => sep_s2) (rh_to_lvat h3.2.2)) fun lmC mC h1 h2 h3' =>
            hJc1 lmC mC ⟨h1, h2, rh_of_lvat (sep_mono_r (fun _ => sep_s2) h3')⟩
    intro _ hJul
    refine head_wp_jnz rfl (fun ht => head_wp_jump rfl rfl <| hJul false m3
        ⟨fun hf => absurd (ht.symm.trans hf) (by decide), rfl⟩)
      (fun _ => st_jnz_eq_vi (fun hrl1 => ?_) (fun hne1 => head_wp_jump rfl rfl <|
        hJul false m3 ⟨fun _ h1 => absurd h1 hne1, rfl⟩))
    have hrl1 : s3.1 = 1#32 := hrl1
    have h0_lt : 0 < s3.1.toNat := hrl1 ▸ (by decide : 0 < (1#32 : B32).toNat)
    have h0_tmp : 0 < s3.2.2.length :=
      h3.1.tmp_len.symm ▸ Nat.lt_of_lt_of_le h0_lt (Nat.le_trans h3.1.n_le ctx.cv)
    have h0_lm : (s3.2.2[0]'h0_tmp).toNat < s3.2.1.length :=
      h3.1.lm_len.symm ▸ lt_two_mv ((gD_eq h0_tmp 0#32) ▸ h3.1.lits_lt 0 h0_lt) ctx.cv
    refine st_ld32_0 h0_tmp (sep_s3 (rh_to_hlt h3.2.2)) <|
      st_ld8_zext_eq h0_lm rfl (sep_s2 (rh_to_hlt h3.2.2))
        (fun _ => head_wp_jump rfl rfl <| hJul true m3 ⟨fun _ _ hf => absurd hf (by decide), rfl⟩)
        (fun hne3 => head_wp_jump rfl rfl <| hJul false m3
          ⟨fun _ _ _ => by rw [gD_eq h0_tmp, gD_eq h0_lm]; exact u8_ne3 hne3, rfl⟩)
  intro _ hJp3
  refine head_wp_jnz rfl (fun ht => head_wp_jump rfl rfl <| hJp3 (rl, lm2, tmp2) m2
      ⟨hst2, fun hf => absurd (ht.symm.trans hf) (by decide), hm2⟩) fun hntaut => ?_
  have hc2 := hcov2 hntaut
  refine wp_join_state1 (t := i32) (α := ResP3St) (fun s => s.1)
    (ResP3Inv hp F_cur h vs R l0 pc taut g)
    (fun _ st m' hinv => head_wp_jump rfl rfl (hJp3 st m' hinv))
    fun _ hJb => st_jnz_and_ne0 (fun hpc_bin => ?_) (fun hpc_nb =>
      p3_pc_wp l0 pc nc rl g lm2 tmp2 m2 _ ctx hg hl0 hpc_ok hnc_ok hpc_nb hst2 h1ok2 hc2.1 hc2.2
        (rh_to_lvat hm2) fun rl3 lm3 tmp3 m3 h1 h2 h3 =>
          hJb (rl3, lm3, tmp3) m3 ⟨h1, fun _ => h2, rh_of_lvat h3⟩)
  have hbb := pc_bin_bd ctx.cv ctx.va hst2.lm_len hpc_ok hpc_bin
  have hl_mv := lt_two_mv hbb.2.1 ctx.cv
  refine head_wp_and rfl rfl <|
    wp_join_state1 (t := i32) (α := ResP3St) (fun s => s.1) (ResP3Inv hp F_cur h vs R l0 pc taut g)
      (fun _ st m' hinv => head_wp_jump rfl rfl (hJb st m' hinv))
      fun _ hJb2 => st_ld8_sext0 hbb.2.2.1 (sep_s2 (rh_to_lvat hm2)) (fun _ =>
        st_ld8_zext_eq hbb.2.2.2 rfl (rh_to_lvat hm2) (fun hmk1 => by
          have hp := pc_push hst2 h1ok2 hc2.1 hc2.2 ctx.cv ctx.mx hbb.2.1 hpc_nd hbb.2.2.2 hmk1
          exact st_st8 hbb.2.2.2 (rh_to_lvat hm2) fun _ hm2a => st_st32_arg rfl rfl hp.1
            (sep_s4 hm2a) fun m3 hm3 => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            hJb2 (rl + 1#32, _, _) m3 ⟨hp.2.2.1, fun _ =>
              entails_no1 ctx.cv ctx.ha hl0 hpc_ok hnc_ok hp.2.2.2.2.1 hp.2.2.2.2.2
                (fun x hx h1 => by
                  have hpc_m := hp.2.2.1.lm_one_pc x hx h1
                  rw [pLits_bin hpc_bin, List.mem_singleton] at hpc_m
                  rw [hpc_m, gD_ss hbb.2.2.2] at h1; exact absurd h1 (by decide)),
              rh_of_lvat (sep_u4 hm3)⟩)
          (fun hne1 => head_wp_jump rfl rfl <| hJb2 (rl, lm2, tmp2) m2 ⟨hst2, fun _ =>
            entails_no1 ctx.cv ctx.ha hl0 hpc_ok hnc_ok hc2.1 hc2.2
              (bin_no1 hst2.lm_one_pc hpc_bin (by rw [gD_eq hbb.2.2.2]; exact u8_ne1 hne1)), hm2⟩))
        (fun hvnz => head_wp_jump rfl rfl <| hJb2 (rl, lm2, tmp2) m2 ⟨hst2, fun _ =>
          entails_no1 ctx.cv ctx.ha hl0 hpc_ok hnc_ok hc2.1 hc2.2
            (bin_no1 hst2.lm_one_pc hpc_bin fun h1 =>
              sx32_ne0 hbb.2.2.1 hvnz (h1ok2 _ hl_mv h1).1), hm2⟩)

/-! ## 4. Phase 2 (`p2_lg_wp`, `p2_bin_wp`) and Top-Level WP Theorem -/
private noncomputable def p2LgPushE (lm_p tmp_p : B64) (ld9 : B8) (ld8 rlL iL : B32)
    (Js : Cont [i32, .bool, i32]) (Js2 : Cont [i32, .bool]) : EC τ :=
  qGrp [i32, .bool] (fun p => qJ Js2 (qV p.fst, qV p.snd.fst, ())) fun Js3 =>
  qCmp8 (OpCode.sext 8 32) CmpOp.eq ld9 0 fun b => qB (qV b)
    (qLd8 lm_p ld8 fun ld => qCmp8 (OpCode.zext 8 32) CmpOp.eq ld 0 fun b => qB (qV b)
      (qOp32 (OpCode.xor i32) ld8 1 fun p => qLd8 lm_p p fun ld => qCmp8 (OpCode.zext 8 32)
        CmpOp.ne ld 0 fun b => qB (qV b) (qJ Js (qV rlL, qI true, qV iL, ()))
        (qSt8 lm_p ld8 2 (qSt32 tmp_p rlL ld8 (qOp32 (OpCode.add i32) rlL 1 fun p =>
          qJ Js3 (qV p, qI false, ()))))) (qJ Js3 (qV rlL, qI false, ())))
    (qJ Js3 (qV rlL, qI false, ()))
private noncomputable def p2LgCoreE (vals_p ar_p lm_p tmp_p : B64)
    (l1 nc : B32) (J2 : Cont [i32, .bool]) (kNg : B32 → B32 → B32 → Cont [] → EC τ) : EC τ :=
  qSz32 ar_p nc fun ld7 =>
  qGrp [i32, .bool, i32] (fun p => qJ J2 (qV p.fst, qV p.snd.fst, ())) fun Js => qLoop [i32, i32]
    (fun Js1 p9 => qCmp32 CmpOp.ult (qV p9.snd.fst) (qV ld7) fun p10 => qB (qV p10)
      (qOffLd32 ar_p nc p9.snd.fst fun ld8 => qGrp [i32, .bool] (fun p => qOp32 (OpCode.add i32)
        p9.snd.fst 1 fun p17 => qJ Js1 (qV p.fst, qV p17, ())) fun Js2 => qCmp32 CmpOp.ne (qV ld8)
        (qV l1) fun p17 => qB (qV p17) (qLd8 vals_p ld8 fun ld9 => qCmp8 (OpCode.sext 8 32)
          CmpOp.sgt ld9 0 fun b23 => qB (qV b23) (qLd32 ar_p nc fun ld10 => qGrp [] (fun _ =>
            qJ Js (qV p9.fst, qI true, qV p9.snd.fst, ())) fun Js => kNg ld7 ld8 ld10 Js)
          (p2LgPushE lm_p tmp_p ld9 ld8 p9.fst p9.snd.fst Js Js2))
        (qJ Js2 (qV p9.fst, qI false, ())))
      (qJ Js (qV p9.fst, qI false, qV p9.snd.fst, ()))) (qI 0, qI 0, ())
private abbrev P2St : Type := B32 × Bool × GOut × L8 × L32
private def P2Inv (hp : B64) (F_cur : LLN) (h : FullHdr) (vs : ArrVals) (R : M64)
    (l0 pc nc : B32) (s : P2St) (m : Mem 64) : Prop :=
  RLS h vs l0 pc s.1.toNat s.2.2.2.1 s.2.2.2.2 ∧ P1Ok h vs l0 pc s.2.2.2.1 ∧ GOk h vs nc s.2.2.1 ∧
    (s.2.1 = false → PCov F_cur vs l0 pc s.1.toNat s.2.2.2.1 s.2.2.2.2 ∧
      NCov F_cur vs l0 nc s.1.toNat s.2.2.2.1 s.2.2.2.2) ∧
    RH hp h vs R s.2.2.1 s.2.2.2.1 s.2.2.2.2 m
private noncomputable def P2LMem (h : FullHdr) (vs : ArrVals) (lm : L8) (tmp : L32) (R_p2 : M64) :
    M64 := array (t := i8) h.lit_mark lm ⋆ (array (t := i8) h.values vs.values ⋆
  (array (t := i32) h.arena vs.arena ⋆ (array (t := i32) h.tmp_lits tmp ⋆ R_p2)))
private def P2SInv (F_cur : LLN) (h : FullHdr) (vs : ArrVals) (R_p2 : M64) (l0 pc nc : B32)
    (n : Nat) (s : B32 × L8 × L32) (m : Mem 64) : Prop :=
  RLS h vs l0 pc s.1.toNat s.2.1 s.2.2 ∧ P1Ok h vs l0 pc s.2.1 ∧
  PMrk vs.values vs.arena l0.toNat pc s.2.1 ∧ PCov F_cur vs l0 pc s.1.toNat s.2.1 s.2.2 ∧
  (∀ j < n, cov F_cur (l0.toNat ^^^ 1) s.2.1 s.2.2 s.1.toNat
    (vs.arena[nc.toNat + 3 + j]?.getD 0#32).toNat) ∧ P2LMem h vs s.2.1 s.2.2 R_p2 m
private def P2LpInv (F_cur : LLN) (h : FullHdr) (vs : ArrVals) (R_p2 : M64) (l0 pc nc nsz : B32)
    (s : B32 × B32 × L8 × L32) (m : Mem 64) : Prop :=
  s.2.1.toNat ≤ nsz.toNat ∧ P2SInv F_cur h vs R_p2 l0 pc nc s.2.1.toNat (s.1, s.2.2) m
private theorem nc_push {l0 pc rl lit : B32} {lm : L8} {tmp : L32}
    (hst : RLS h vs l0 pc rl.toNat lm tmp) (h1ok : P1Ok h vs l0 pc lm)
    (hpm : PMrk vs.values vs.arena l0.toNat pc lm) (hpc : PCov F_cur vs l0 pc rl.toNat lm tmp)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmx : h.max_vars.toNat < 2 ^ 29)
    (hl_lt : lit.toNat < 2 * h.cur_vars.toNat) (hl_va : lit.toNat < vs.values.length)
    (hl_lm : lit.toNat < lm.length) (hln_n : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1)
    (hln_lm : (lit ^^^ 1#32).toNat < lm.length)
    (h0 : BitVec.setWidth 32 (lm[lit.toNat]'hl_lm) = 0#32)
    (h1 : BitVec.setWidth 32 (lm[(lit ^^^ 1#32).toNat]'hln_lm) = 0#32)
    (hv : (vs.values[lit.toNat]'hl_va).signExtend 32 = 0#32) :
    let lm' := lm.set lit.toNat 2#8; let tmp' := tmp.set rl.toNat lit
    rl.toNat < tmp.length ∧ (rl + 1#32).toNat = rl.toNat + 1 ∧
    RLS h vs l0 pc (rl + 1#32).toNat lm' tmp' ∧ P1Ok h vs l0 pc lm' ∧
    PMrk vs.values vs.arena l0.toNat pc lm' ∧ PCov F_cur vs l0 pc (rl + 1#32).toNat lm' tmp' ∧
    (∀ {piv x}, cov F_cur piv lm tmp rl.toNat x → cov F_cur piv lm' tmp' (rl + 1#32).toNat x) ∧
    lit.toNat ∈ tLits tmp' (rl + 1#32).toNat := by
  have hmk0 := lm_z hl_lm h0
  have hmk1 : lm[lit.toNat ^^^ 1]?.getD 0#8 = 0#8 := hln_n ▸ lm_z hln_lm h1
  have hv0 : vs.values[lit.toNat]?.getD 0#8 = 0#8 := by rw [gD_eq hl_va]; exact sx32_z hv
  obtain ⟨hn_lt, hst', hpush⟩ := rls_pnc hst hcv hl_lt hmk0 hmk1 (npc_mk0 hpm hmk0 hv0)
  have hrl1 := bv1_add hn_lt (Nat.lt_of_le_of_lt hcv (Nat.lt_trans hmx (by decide)))
  have hmono : ∀ {piv x}, cov F_cur piv lm tmp rl.toNat x →
      cov F_cur piv (lm.set lit.toNat 2#8) (tmp.set rl.toNat lit) (rl + 1#32).toNat x := by
    intro piv x hx; rw [hrl1]
    exact cov_pnc hx hmk0 fun y hy => by rw [hpush]; exact List.mem_append.mpr (Or.inl hy)
  refine ⟨hst.tmp_len.symm ▸ Nat.lt_of_lt_of_le hn_lt hcv, hrl1, hrl1 ▸ hst',
    lm1_set h1ok (by decide) hl_lm, pm_set_nc hpm hmk0, fun x hx => hmono (hpc x hx), hmono, ?_⟩
  rw [hrl1, hpush]; exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
private theorem bin_ncov {l0 nc : B32} {rl : Nat} {lm : L8} {tmp : L32}
    (hC2 : recC vs.arena (l0.toNat ^^^ 1) nc = [l0.toNat ^^^ 1, (nc &&& 0x7FFFFFFF#32).toNat])
    (hcov : cov F_cur (l0.toNat ^^^ 1) lm tmp rl (nc &&& 0x7FFFFFFF#32).toNat) :
    NCov F_cur vs l0 nc rl lm tmp := fun x hx => by
  rw [hC2] at hx; rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inl rfl
  rw [List.mem_singleton.mp hx']; exact hcov
private noncomputable def P2PushSInv (F_cur : LLN) (h : FullHdr) (vs : ArrVals) (R_lt : M64)
    (l0 pc nc : B32) (n : Nat) (s : B32 × L8 × L32) (mJ : Mem 64) : Prop :=
  RLS h vs l0 pc s.1.toNat s.2.1 s.2.2 ∧ P1Ok h vs l0 pc s.2.1 ∧
    PMrk vs.values vs.arena l0.toNat pc s.2.1 ∧ PCov F_cur vs l0 pc s.1.toNat s.2.1 s.2.2 ∧
    (∀ j < n, cov F_cur (l0.toNat ^^^ 1) s.2.1 s.2.2 s.1.toNat
      (vs.arena[nc.toNat + 3 + j]?.getD 0#32).toNat) ∧
    (array (t := i8) h.lit_mark s.2.1 ⋆ (array (t := i32) h.tmp_lits s.2.2 ⋆ R_lt)) mJ
private theorem p2_lg_push_wp {Q : Post τ} {R_lt : M64} {l0 pc nc nl rlL iL : B32} {lmL : L8}
    {tmpL : L32} {mL : Mem 64} {Js : Cont [i32, .bool, i32]} {Js2 : Cont [i32, .bool]}
    (ctx : ResCtx F_cur h vs) (hl_lt : nl.toNat < 2 * h.cur_vars.toNat)
    (hl_va : nl.toNat < vs.values.length) (hl_lm : nl.toNat < lmL.length)
    (hln_n : (nl ^^^ 1#32).toNat = nl.toNat ^^^ 1) (hln_lm : (nl ^^^ 1#32).toNat < lmL.length)
    (hl_get : vs.arena[nc.toNat + 3 + iL.toNat]?.getD 0#32 = nl)
    (hnsgt : BitVec.slt 0#32 (BitVec.signExtend 32 (vs.values[nl.toNat]'hl_va)) = false)
    (hstL : RLS h vs l0 pc rlL.toNat lmL tmpL) (h1okL : P1Ok h vs l0 pc lmL)
    (hpmL : PMrk vs.values vs.arena l0.toNat pc lmL)
    (hpcL : PCov F_cur vs l0 pc rlL.toNat lmL tmpL)
    (hncL : ∀ j < iL.toNat, cov F_cur (l0.toNat ^^^ 1) lmL tmpL rlL.toNat
      (vs.arena[nc.toNat + 3 + j]?.getD 0#32).toNat)
    (hm_lt : (array (t := i8) h.lit_mark lmL ⋆ (array (t := i32) h.tmp_lits tmpL ⋆ R_lt)) mL)
    (hTaut : Js (rlL, true, iL, ()) mL)
    (hJ : ∀ s mJ, P2PushSInv F_cur h vs R_lt l0 pc nc (iL.toNat + 1) s mJ →
      Js2 (s.1, false, ()) mJ) :
    wp Γ Q X (p2LgPushE h.lit_mark h.tmp_lits (vs.values[nl.toNat]'hl_va) nl rlL iL Js Js2) mL := by
  unfold p2LgPushE
  refine wp_join_state (ts := [i32, .bool]) (α := B32 × L8 × L32) (fun s => (s.1, false, ()))
    (P2PushSInv F_cur h vs R_lt l0 pc nc (iL.toNat + 1))
    (fun _ st m' hinv => head_wp_jump rfl rfl (hJ st m' hinv))
    fun _ hJi => st_jnz_sext8_eq0 (fun hv0 =>
      st_ld8_zext_eq hl_lm rfl hm_lt (fun hmk0 =>
        st_ld8_xor1_ne0 hln_lm hm_lt (fun _ => head_wp_jump rfl rfl hTaut) fun hmk1 => by
          have hp := nc_push hstL h1okL hpmL hpcL ctx.cv ctx.mx hl_lt hl_va hl_lm hln_n hln_lm
            hmk0 hmk1 hv0
          refine st_st8 hl_lm hm_lt fun _ hm1 => st_st32_arg rfl rfl hp.1 (sep_s2 hm1)
            fun m2 hm2 => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            hJi (rlL + 1#32, _, _) m2 ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
              fun j hj => ?_, sep_s2 hm2⟩
          by_cases hji : j < iL.toNat
          · exact hp.2.2.2.2.2.2.1 (hncL j hji)
          · have hjeq := eq_of_le_not_lt (Nat.le_of_lt_succ hj) hji
            subst hjeq; rw [hl_get]; exact Or.inr (Or.inr (Or.inl hp.2.2.2.2.2.2.2)))
        (fun hnz0 => head_wp_jump rfl rfl <| hJi (rlL, lmL, tmpL) mL ⟨hstL, h1okL, hpmL, hpcL,
          step_j_lt _ hncL hl_get (nc_nz_cov hstL (lt_two_mv hl_lt ctx.cv)
            (by rw [gD_eq hl_lm]; exact u8_ne0 hnz0) _), hm_lt⟩))
      (fun hvnz => head_wp_jump rfl rfl <| hJi (rlL, lmL, tmpL) mL ⟨hstL, h1okL, hpmL, hpcL,
        step_j_lt _ hncL hl_get (Or.inr (Or.inr (Or.inr (vals_f_ent ctx.hvals hl_lt hl_va
          hnsgt hvnz)))), hm_lt⟩)
private theorem p2_lg_wp {Q : Post τ} (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) (l0 pc nc hidx : B32) (lm1 : L8)
    (m1 : Mem 64) (J2 : Cont [i32, .bool]) (ctx : ResCtx F_cur h vs)
    (hhidx : hidx.toNat = bveHeapIdx h)
    (hnc_ok : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (l0.toNat ^^^ 1) nc)
    (hnc_nb : (nc &&& 0x80000000#32) = 0#32)
    (hhlen : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hst1 : RLS h vs l0 pc 0 lm1 vs.tmp_lits) (h1ok1 : P1Ok h vs l0 pc lm1)
    (hpm1 : PMrk vs.values vs.arena l0.toNat pc lm1)
    (hpc_cov1 : PCov F_cur vs l0 pc 0 lm1 vs.tmp_lits) (hm1 : RH0 hp h vs R lm1 vs.tmp_lits m1)
    (hJ2 : ∀ st m2, P2Inv hp F_cur h vs R l0 pc nc st m2 → J2 (st.1, st.2.1, ()) m2) :
    wp Γ Q X (p2LgCoreE h.values h.arena h.lit_mark h.tmp_lits (l0 ^^^ 1#32) nc J2
      (ngE hp h.values h.flags h.arena h.scratch_buf h.cur_vars nc hidx)) m1 := by
  have hg0 := g0_ok h vs ctx.ws1 ctx.ss hhlen nc
  obtain ⟨hC2_eq, hnc1, hnc2, hcr2_lt, hbd⟩ := lg_ent_bd (ctx.ar.symm ▸ ctx.al) ctx.ha hnc_ok hnc_nb
  let nsz := vs.arena[nc.toNat + 2]'hcr2_lt
  have hnc_ar : nc.toNat < vs.arena.length :=
    Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) hcr2_lt
  have hsz_nc : arenaClauseSize vs.arena nc.toNat = nsz.toNat := by
    unfold arenaClauseSize; rw [gD_eq hcr2_lt]
  let Rp2 := RHRest hp h vs R h.arena_garbage h.num_irred h.num_redundant h.tmp_len vs.flags
    vs.work_stk1 vs.sim_sig vs.scratch_buf
  unfold p2LgCoreE
  refine st_sz32 hcr2_lt (sep_s3 (rh_to_lvat hm1)) <|
    wp_join_group (ts := [i32, .bool, i32])
      (fun s m => ∃ g lm tmp, P2Inv hp F_cur h vs R l0 pc nc (s.1, s.2.1, g, lm, tmp) m)
      (fun _ s m2 h2 => head_wp_jump rfl rfl (by
        obtain ⟨g, lm, tmp, hinv2⟩ := h2; exact hJ2 (s.1, s.2.1, g, lm, tmp) m2 hinv2))
      fun _ hB =>
    wp_while_state (α := B32 × B32 × L8 × L32) (fun s => (s.1, s.2.1, ()))
      (fun s => nsz.toNat - s.2.1.toNat) (P2LpInv F_cur h vs Rp2 l0 pc nc nsz)
      (fun _ hL => head_wp_jump rfl rfl <| hL (0#32, 0#32, lm1, vs.tmp_lits) m1
        ⟨Nat.zero_le _, hst1, h1ok1, hpm1, hpc_cov1, fun _ hj => absurd hj (Nat.not_lt_zero _),
          rh_to_lvat hm1⟩) ?_
  intro _ sL mL hsL hL
  refine st_jnz_ult_vv (fun hi_lt => ?_) (fun hnl => head_wp_jump rfl rfl <|
    hB (sL.1, false, sL.2.1, ()) mL ⟨g0 h vs, sL.2.2.1, sL.2.2.2, hsL.2.1, hsL.2.2.1, hg0,
      fun _ => ⟨hsL.2.2.2.2.1, fun l hl => by
        rw [hC2_eq, arenaClauseLits_mem_iff (by rw [hsz_nc]; exact hbd)] at hl
        obtain ⟨j, hj, rfl⟩ := hl
        exact hsL.2.2.2.2.2.1 j (by rw [eq_of_le_not_lt hsL.1 hnl, ← hsz_nc]; exact hj)⟩,
      rh_of_lvat hsL.2.2.2.2.2.2⟩)
  obtain ⟨hcr3i, hbi⟩ :=
    lg_it_bd ctx.cv ctx.va hsL.2.1.lm_len (ctx.ha.lits_lt _ hnc1 hnc2) hcr2_lt hbd hi_lt
  refine st_offLd32 hcr3i (sep_s3 hsL.2.2.2.2.2.2) <|
    wp_join_state (ts := [i32, .bool]) (α := B32 × L8 × L32) (fun s => (s.1, false, ()))
      (P2SInv F_cur h vs Rp2 l0 pc nc (sL.2.1.toNat + 1))
      (fun _ sJ mJ hJ => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hL (sJ.1, sL.2.1 + 1#32, sJ.2.1, sJ.2.2) mJ
          (by dsimp only; rw [hbi.1]; exact Nat.sub_succ_lt_self nsz.toNat sL.2.1.toNat hi_lt)
          ⟨hbi.1 ▸ Nat.succ_le_of_lt hi_lt, hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2.1,
            hbi.1 ▸ hJ.2.2.2.2.1, hJ.2.2.2.2.2⟩)
      fun _ hJ => st_jnz_ne_vv (fun _ =>
        st_ld8 hbi.2.2.1 (sep_s2 hsL.2.2.2.2.2.2) <| st_jnz_sext8_sgt0
          (fun _ => st_ld32 hnc_ar (sep_s3 hsL.2.2.2.2.2.2) <|
            wp_join_group (ts := [])
              (fun _ m' => ∃ g lm tmp, P2Inv hp F_cur h vs R l0 pc nc (sL.1, true, g, lm, tmp) m')
              (fun _ _ m' hinv' => head_wp_jump rfl rfl (hB (sL.1, true, sL.2.1, ()) m' hinv'))
              fun Jg hJg => ng_wp hDec hHPush nc hidx _ sL.2.2.1 sL.2.2.2 mL Jg ctx hcr2_lt hhidx
                hnc_nb hnc_ar hbd hhlen (rh_of_lvat hsL.2.2.2.2.2.2) fun st m' hst' =>
                  hJg () m' ⟨st, sL.2.2.1, sL.2.2.2, hsL.2.1, hsL.2.2.1, hst'.1,
                    fun hf => Bool.noConfusion hf, hst'.2⟩)
          (fun hnsgt => p2_lg_push_wp
            (R_lt := array (t := i8) h.values vs.values ⋆ (array (t := i32) h.arena vs.arena ⋆ Rp2))
            ctx hbi.2.1 hbi.2.2.1 hbi.2.2.2.1 hbi.2.2.2.2.1 hbi.2.2.2.2.2.1 hbi.2.2.2.2.2.2 hnsgt
            hsL.2.1 hsL.2.2.1 hsL.2.2.2.1 hsL.2.2.2.2.1 hsL.2.2.2.2.2.1
            (sep_mono_r (fun _ => sep_s3) hsL.2.2.2.2.2.2)
            (hB (sL.1, true, sL.2.1, ()) mL ⟨g0 h vs, sL.2.2.1, sL.2.2.2, hsL.2.1, hsL.2.2.1, hg0,
              fun hf => Bool.noConfusion hf, rh_of_lvat hsL.2.2.2.2.2.2⟩)
            fun sJ mJ hJ' => hJ sJ mJ ⟨hJ'.1, hJ'.2.1, hJ'.2.2.1, hJ'.2.2.2.1, hJ'.2.2.2.2.1,
              sep_mono_r (fun _ => sep_u3) hJ'.2.2.2.2.2⟩))
        (fun hl_eq1 => head_wp_jump rfl rfl <| hJ (sL.1, sL.2.2.1, sL.2.2.2) mL ⟨hsL.2.1, hsL.2.2.1,
          hsL.2.2.2.1, hsL.2.2.2.2.1, step_j_lt _ hsL.2.2.2.2.2.1 hbi.2.2.2.2.2.2
            (by rw [hl_eq1, bv_xor1]; exact Or.inl rfl), hsL.2.2.2.2.2.2⟩)
private noncomputable def p2BinE (vals_p lm_p tmp_p : B64) (nc : B32) (J2 : Cont [i32, .bool]) :
    EC τ :=
  qOp32 (OpCode.and i32) nc 2147483647 fun l => qLd8 vals_p l fun vl =>
  qGrp [i32, .bool] (fun p => qJ J2 (qV p.fst, qV p.snd.fst, ())) fun Jb =>
  qCmp8 (OpCode.sext 8 32) CmpOp.sgt vl 0 fun c1 =>
  qB (qV c1) (qJ Jb (qI 0, qI true, ()))
    (qGrp [i32, .bool] (fun p => qJ Jb (qV p.fst, qV p.snd.fst, ())) fun Jc =>
      qCmp8 (OpCode.sext 8 32) CmpOp.eq vl 0 fun c2 =>
      qB (qV c2) (qLd8 lm_p l fun ld => qCmp8 (OpCode.zext 8 32) CmpOp.eq ld 0 fun c3 =>
        qB (qV c3) (qGrp [i32, .bool] (fun p => qJ Jc (qV p.fst, qV p.snd.fst, ())) fun Jd =>
          qOp32 (OpCode.xor i32) l 1 fun l1 => qLd8 lm_p l1 fun ld1 =>
          qCmp8 (OpCode.zext 8 32) CmpOp.ne ld1 0 fun c4 =>
          qB (qV c4) (qJ Jd (qI 0, qI true, ()))
            (qSt8 lm_p l 2 (qL ⟨OpCode.zext 32 64, (qI 0, ())⟩ fun p1 =>
              qL ⟨OpCode.mul i64, (qV p1.fst, qI 4, ())⟩ fun p2 =>
              qL ⟨OpCode.add i64, (qV tmp_p, qV p2.fst, ())⟩ fun p3 =>
              Expr.store (qV l) (qV p3.fst)
                (qL ⟨OpCode.add i32, (qI 0, qI 1, ())⟩ fun r1 =>
                  qJ Jd (qV r1.fst, qI false, ())))))
          (qJ Jc (qI 0, qI false, ())))
        (qJ Jc (qI 0, qI false, ())))
private theorem p2_bin_wp {Q : Post τ} (l0 pc nc : B32) (lm1 : L8) (m1 : Mem 64)
    (J2 : Cont [i32, .bool]) (ctx : ResCtx F_cur h vs)
    (hnc_ok : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (l0.toNat ^^^ 1) nc)
    (hnc_bin : (nc &&& 0x80000000#32) ≠ 0#32)
    (hhlen : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hst1 : RLS h vs l0 pc 0 lm1 vs.tmp_lits) (h1ok1 : P1Ok h vs l0 pc lm1)
    (hpm1 : PMrk vs.values vs.arena l0.toNat pc lm1)
    (hpc_cov1 : PCov F_cur vs l0 pc 0 lm1 vs.tmp_lits) (hm1 : RH0 hp h vs R lm1 vs.tmp_lits m1)
    (hJ2 : ∀ st m2, P2Inv hp F_cur h vs R l0 pc nc st m2 → J2 (st.1, st.2.1, ()) m2) :
    wp Γ Q X (p2BinE h.values h.lit_mark h.tmp_lits nc J2) m1 := by
  have hg0 := g0_ok h vs ctx.ws1 ctx.ss hhlen nc
  have hbb := bin_ent_bd ctx.cv ctx.va hst1.lm_len hnc_ok hnc_bin; unfold p2BinE
  refine head_wp_and rfl rfl <| st_ld8 hbb.2.2.1 (sep_s2 (rh_to_lvat hm1)) <|
    wp_join_state (ts := [i32, .bool]) (α := P2St) (fun s => (s.1, s.2.1, ()))
      (P2Inv hp F_cur h vs R l0 pc nc)
      (fun _ st m' hinv => head_wp_jump rfl rfl (hJ2 st m' hinv))
      fun _ hJ2b => st_jnz_sext8_sgt0 (fun _ => head_wp_jump rfl rfl <|
        hJ2b (0#32, true, g0 h vs, lm1, vs.tmp_lits) m1
          ⟨hst1, h1ok1, hg0, fun hf => Bool.noConfusion hf, hm1⟩) fun hnsgt =>
    wp_join_state (ts := [i32, .bool]) (α := P2St) (fun s => (s.1, s.2.1, ()))
      (P2Inv hp F_cur h vs R l0 pc nc)
      (fun _ st m' hinv => head_wp_jump rfl rfl (hJ2b st m' hinv))
      fun _ hJ2c => st_jnz_sext8_eq0 (fun hv0 =>
        st_ld8_zext_eq hbb.2.2.2.1 rfl (rh_to_lvat hm1) (fun hmk0 =>
          wp_join_state (ts := [i32, .bool]) (α := P2St) (fun s => (s.1, s.2.1, ()))
            (P2Inv hp F_cur h vs R l0 pc nc)
            (fun _ st m' hinv => head_wp_jump rfl rfl (hJ2c st m' hinv))
            fun _ hJ2d => st_ld8_xor1_ne0 hbb.2.2.2.2.2 (rh_to_lvat hm1)
              (fun _ => head_wp_jump rfl rfl <| hJ2d (0#32, true, g0 h vs, lm1, vs.tmp_lits) m1
                ⟨hst1, h1ok1, hg0, fun hf => Bool.noConfusion hf, hm1⟩) fun hmk1 => by
                have hp := nc_push (rl := 0#32) hst1 h1ok1 hpm1 hpc_cov1 ctx.cv ctx.mx hbb.2.1
                  hbb.2.2.1 hbb.2.2.2.1 hbb.2.2.2.2.1 hbb.2.2.2.2.2 hmk0 hmk1 hv0
                exact st_st8 hbb.2.2.2.1 (rh_to_lvat hm1) fun _ hm1a => st_st32_arg (vi := 0#32)
                  rfl rfl hp.1 (sep_s4 hm1a) fun m2 hm2 => head_wp_add rfl rfl <|
                  head_wp_jump rfl rfl <| hJ2d (1#32, false, g0 h vs, _, _) m2 ⟨hp.2.2.1,
                    hp.2.2.2.1, hg0, fun _ => ⟨hp.2.2.2.2.2.1, bin_ncov hbb.1
                      (Or.inr (Or.inr (Or.inl hp.2.2.2.2.2.2.2)))⟩, rh_of_lvat (sep_u4 hm2)⟩)
          (fun hnz0 => head_wp_jump rfl rfl <| hJ2c (0#32, false, g0 h vs, lm1, vs.tmp_lits) m1
            ⟨hst1, h1ok1, hg0, fun _ => ⟨hpc_cov1, bin_ncov hbb.1 (nc_nz_cov hst1
              (lt_two_mv hbb.2.1 ctx.cv) (by rw [gD_eq hbb.2.2.2.1]; exact u8_ne0 hnz0) _)⟩, hm1⟩))
        (fun hvnz => head_wp_jump rfl rfl <| hJ2c (0#32, false, g0 h vs, lm1, vs.tmp_lits) m1
          ⟨hst1, h1ok1, hg0, fun _ => ⟨hpc_cov1, bin_ncov hbb.1
            (Or.inr (Or.inr (Or.inr (vals_f_ent ctx.hvals hbb.2.1 hbb.2.2.1 hnsgt hvnz))))⟩, hm1⟩)
end
private noncomputable def resMainE (hp : B64) (l0 pc nc : B32) : EC [i32] :=
  qLdH hp 112 fun ar => qLdH hp 808 fun lm => qLdH hp 136 fun tmp => qLdH hp 64 fun vals =>
  qLdH hp 800 fun fl => qLdH hp 920 fun scr => qLdH hp 776 fun cv =>
  qGrp [i32] (fun hidx => qOp32 (.xor i32) l0 1 fun l1 =>
    qGrp [] (fun _ => qGrp [i32, .bool] (fun p2 => p3ClnE hp vals ar lm tmp l0 pc p2.fst p2.snd.fst)
      fun J2 => qOp32 (.and i32) nc 2147483648 fun c => qCmp32 .ne (qV c) (qI 0) fun b =>
        qB (qV b) (p2BinE vals lm tmp nc J2)
          (p2LgCoreE vals ar lm tmp l1 nc J2 (ngE hp vals fl ar scr cv nc hidx.fst)))
      fun J1 => p1E vals lm ar l0 pc J1) fun Jh =>
  qLdH hp 928 fun sc => qL ⟨OpCode.cmp .uge i64 .bool rfl, (qV sc, qI 16384, ())⟩ fun c =>
  qB (qV c.fst) (qJ Jh (qI 4133, ())) (qJ Jh (qI 1059, ()))
private theorem res_func_wp_congr {Γ : Env} {a : Tup Val [i64, i32, i32, i32]} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {e : EC [i32]}
    (he : kissat_generate_resolvent_pair_lit_body Val Cont a = e) (h : wp Γ Q X e m) :
    Func.wp Γ kissat_generate_resolvent_pair_lit_body a m Q X := by
  dsimp only [Func.wp]; exact he.symm ▸ h
public theorem kissat_generate_resolvent_pair_lit_wp (Γ : Env)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) : ∀ a m Q X,
    generateResolventPairLitSpec a m Q X →
    Func.wp Γ kissat_generate_resolvent_pair_lit_body a m Q X := by
  rintro ⟨hp, l0, pc, nc, ⟨⟩⟩ m Q X ⟨h, F_cur, vs, R, hb, h1060, hscap_lt, hlens, ha, _,
    hnd, hvals, hclr, hwl, hl0, hpc_ok, hnc_ok, hpc_nsat, hhlen, hm, hQ⟩
  let ctx : ResCtx F_cur h vs := ⟨hb, h1060, hscap_lt, hlens, ha, hnd, hvals, hwl⟩
  have hm_hdr : (Eq (h.At hp) ⋆ (ArrSet h bveResolvePairArrs vs ⋆ R)) m := sep_ar hm
  refine res_func_wp_congr (e := resMainE hp l0 pc nc) rfl ?_; unfold resMainE
  refine st_ld_hdr (by decide) (FullHdr.slice_arena h) hm_hdr <|
    st_ld_hdr (by decide) (FullHdr.slice_lit_mark h) hm_hdr <|
    st_ld_hdr (by decide) (FullHdr.slice_tmp_lits h) hm_hdr <|
    st_ld_hdr (by decide) (FullHdr.slice_values h) hm_hdr <|
    st_ld_hdr (by decide) (FullHdr.slice_flags h) hm_hdr <|
    st_ld_hdr (by decide) (FullHdr.slice_scratch_buf h) hm_hdr <|
    st_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hm_hdr <|
    wp_join_state1 (t := i32) (α := B32) (fun s => s)
      (fun hidx m' => hidx.toNat = bveHeapIdx h ∧ m' = m)
      (fun _ hidx m' hh => head_wp_xor rfl rfl <| wp_join_state (ts := []) (α := L8) (fun _ => ())
        (P1Inv hp F_cur h vs R l0 pc)
        (fun _ lm1 m1 h1 => wp_join_state (ts := [i32, .bool]) (α := P2St)
          (fun s => (s.1, s.2.1, ())) (P2Inv hp F_cur h vs R l0 pc nc)
          (fun _ st m2 h2 => p3_cln_wp l0 pc nc st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 m2 ctx
            h2.2.2.1 hl0 hpc_ok hnc_ok h2.1 h2.2.1 h2.2.2.2.1 h2.2.2.2.2 hQ)
          fun _ hJ2 => st_jnz_and_ne0
            (fun hb => p2_bin_wp l0 pc nc lm1 m1 _ ctx hnc_ok hb hhlen h1.1 h1.2.1 h1.2.2.1
              h1.2.2.2.1 h1.2.2.2.2 hJ2)
            (fun hn => p2_lg_wp hDec hHPush l0 pc nc hidx lm1 m1 _ ctx hh.1 hnc_ok hn hhlen h1.1
              h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2 hJ2))
        fun _ hJ1 => p1_wp l0 pc m' _ ctx hclr hpc_ok hpc_nsat (hh.2.symm ▸ rh_of_arrSet hm) hJ1)
      (fun _ hJh => st_ld_hdr (by decide) (FullHdr.slice_scratch_cap h) hm_hdr <|
        head_wp_cmp_uge (va := h.scratch_cap) (vb := 16384#64) rfl rfl <| head_wp_jnz rfl
          (fun ht => head_wp_jump rfl rfl <| hJh 4133#32 m
            ⟨by unfold bveHeapIdx; rw [ite_eq_left (show 16384 ≤ h.scratch_cap.toNat from
              of_decide_eq_true ht)]; rfl, rfl⟩)
          (fun hf => head_wp_jump rfl rfl <| hJh 1059#32 m
            ⟨by unfold bveHeapIdx; rw [ite_eq_right (show ¬16384 ≤ h.scratch_cap.toNat from
              of_decide_eq_false hf)]; rfl, rfl⟩))
end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
