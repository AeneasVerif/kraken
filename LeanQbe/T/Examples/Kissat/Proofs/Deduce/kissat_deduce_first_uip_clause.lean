/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.DeduceStepHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Deduce
public import LeanQbe.T.Examples.Kissat.Src.Deduce
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-! WP Soundness Proof for `kissat_deduce_first_uip_clause` against `deduceFirstUipSpec`. -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Src.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`/`BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem ded_ofNat64_sw32 (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, Common.bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem ded_addr_u8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) := by
  congr 1; rw [show i8.bytes = 1 from rfl, Nat.one_mul, ded_ofNat64_sw32]

private theorem ded_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  congr 1; rw [← Common.bv64_mul4_eq, Common.bv32_setWidth64_toNat]; rfl

private theorem ded_addr_u64 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (base + ·) (Common.bv64_mul4_eq idx).symm

private theorem ded_addr_sext0 (base : BitVec 64) :
    base + BitVec.signExtend 64 0#32 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * 0) := rfl

private theorem ded_ne_ff_of_lt {x cv mv : Nat} (hx : x < cv) (hcv : cv ≤ mv)
    (hmv : mv < 2 * dimacsBound) : x ≠ (0xFFFFFFFF#32 : BitVec 32).toNat :=
  Nat.ne_of_lt (Nat.lt_trans (Nat.lt_of_lt_of_le hx hcv) (Nat.lt_trans hmv (by decide)))

private theorem ded_succ_eq_of_sub1 {a b : Nat} (ha : 0 < a) (hb : b = a - 1) : a = b + 1 :=
  hb ▸ (Nat.sub_add_cancel ha).symm

private theorem ded_bv64_zero_add_ite_lt {x : BitVec 64} {p : Prop} [Decidable p]
    (h : x = 0#64 + if p then 1#64 else 0#64) : x.toNat + 1 < 2 ^ 64 := by
  rw [h]; by_cases hp : p
  · rw [ite_eq_left hp]; decide
  · rw [ite_eq_right hp]; decide

section SepKit
variable {A B C D E F G H I J : Mem 64 → Prop} {m : Mem 64}

private theorem sep_f1 (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := sep_comm_l A B C ▸ h
private theorem sep_u1 (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ (B ⋆ C)) m := (sep_comm_l A B C).symm ▸ h
private theorem sep_f2 (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ (B ⋆ D))) m := by
  rwa [sep_comm_l B C, sep_comm_l A C] at h
private theorem sep_f3 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ E)))) m := by
  rwa [sep_comm_l C D, sep_comm_l B D, sep_comm_l A D] at h
private theorem sep_f4 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m) :
    (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ F))))) m := by
  rwa [sep_comm_l D E, sep_comm_l C E, sep_comm_l B E, sep_comm_l A E] at h

private theorem sep_tmp_pack :
    A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ H)))))) = A ⋆ (G ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ H)))))) := by
  rw [sep_comm_l F G, sep_comm_l E G, sep_comm_l D G, sep_comm_l C G, sep_comm_l B G]

private theorem sep_lparr_pack :
    A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ G))))) = A ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (B ⋆ G))))) := by
  rw [sep_comm_l B C, sep_comm_l B D, sep_comm_l B E, sep_comm_l B F]

end SepKit

private def dedOp64 (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk c (a, b, ())) fun p => k p.1
private def dedCmp64 (c : CmpOp) (a b : Arg Val i64) (k : Val .bool → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.cmp c i64 .bool rfl) (a, b, ())) fun p => k p.1
private def dedCmp32 (c : CmpOp) (a b : Arg Val i32) (k : Val .bool → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.cmp c i32 .bool rfl) (a, b, ())) fun p => k p.1
private def dedAddLoad (t : Ty) (p : Val i64) (off : BitVec 64)
    (k : Val t → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  dedOp64 (.add i64) (.var p) (.imm off) fun a => .load (t := t) (.var a) k
private def dedAddStore (t : Ty) (v : Arg Val t) (p : Val i64) (off : BitVec 64)
    (nx : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  dedOp64 (.add i64) (.var p) (.imm off) fun a => .store (t := t) v (.var a) nx
private def dedTrunc32 (x : Val i64) (k : Val i32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.trunc 64 32) (.var x, ())) fun p => k p.1
private def dedZext64 (x : Val i32) (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var x, ())) fun p => k p.1
private def dedArr32Load (base idx : Val i64) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  dedOp64 (.mul i64) (.var idx) (.imm 4#64) fun o =>
    dedOp64 (.add i64) (.var base) (.var o) fun a => .load (t := i32) (.var a) k
private def dedReset (hp : Val i64) (r : BitVec 64) : Expr Val Cont [i64] :=
  .call (as := [i64]) (bs := []) "kissat_reset_analyzed" (.var hp, ()) fun _ => .ret (.imm r, ())

section StepKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {R : Mem 64 → Prop}
variable {e₁ e₂ : Expr Val Cont [i64]}

private theorem ded_ld_hdr {h : FullHdr} {hp val : BitVec 64} {off : Nat}
    {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (dedAddLoad i64 hp (BitVec.ofNat 64 off) k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem ded_st_hdr {h h' : FullHdr} {hp v0 : BitVec 64} {off : Nat}
    {v : Arg Val i64} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (dedAddStore i64 v hp (BitVec.ofNat 64 off) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem ded_ld32_64 {p idx : BitVec 64} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (dedArr32Load p idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ded_addr_u64 p idx) hlt hm hk

private theorem ded_ld32_32 {p : BitVec 64} {xs : List (BitVec 32)} {idx : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (dedZext64 idx fun p1 => dedArr32Load p p1 k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ded_addr_u32 p idx) hlt hm hk

private theorem ded_ld8 {p : BitVec 64} {xs : List (BitVec 8)} {idx : BitVec 32}
    {k : Val i8 → Expr Val Cont [i64]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i8) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (dedZext64 idx fun p1 => dedOp64 (.add i64) (.var p) (.var p1) fun pa =>
      .load (t := i8) (.var pa) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (ded_addr_u8 p idx) hlt hm hk

private theorem ded_jnz64_eq {a b : Arg Val i64} (hT : a.val = b.val → wp Γ Q X e₁ m)
    (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (dedCmp64 .eq a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem ded_jnz32_eq {a b : Arg Val i32} (hT : a.val = b.val → wp Γ Q X e₁ m)
    (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (dedCmp32 .eq a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem ded_jnz32_ne {a b : Arg Val i32} (hT : a.val ≠ b.val → wp Γ Q X e₁ m)
    (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (dedCmp32 .ne a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem ded_jnz64_ult {a b : Arg Val i64} (hT : a.val < b.val → wp Γ Q X e₁ m)
    (hF : ¬ a.val < b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (dedCmp64 .ult a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (BitVec.lt_def.mpr (of_decide_eq_true ht)))
    (fun hf => hF fun h => of_decide_eq_false hf (BitVec.lt_def.mp h))

private theorem ded_jnz64_ule {a b : Arg Val i64} (hT : a.val ≤ b.val → wp Γ Q X e₁ m)
    (hF : ¬ a.val ≤ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (dedCmp64 .ule a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (BitVec.le_def.mpr (of_decide_eq_true ht)))
    (fun hf => hF fun h => of_decide_eq_false hf (BitVec.le_def.mp h))

private theorem ded_jnz64_ugt {a b : Arg Val i64} (hT : b.val < a.val → wp Γ Q X e₁ m)
    (hF : ¬ b.val < a.val → wp Γ Q X e₂ m) :
    wp Γ Q X (dedCmp64 .ugt a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (BitVec.lt_def.mpr (of_decide_eq_true ht)))
    (fun hf => hF fun h => of_decide_eq_false hf (BitVec.lt_def.mp h))

private theorem ded_jnz64_uge {a b : Arg Val i64} (hT : b.val ≤ a.val → wp Γ Q X e₁ m)
    (hF : a.val < b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (dedCmp64 .uge a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (BitVec.le_def.mpr (of_decide_eq_true ht)))
    (fun hf => hF (BitVec.lt_def.mpr (Nat.lt_of_not_ge (of_decide_eq_false hf))))

end StepKit

/-! ## 1. Focus Packing, Pure Invariant Predicates & Seed/Exit Helpers -/

private def DedInitConfl (h0 h : FullHdr) (vs0 vs : ArrVals) : Prop :=
  h.confl_type = h0.confl_type ∧ h.confl_ref = h0.confl_ref ∧
  arenaClauseRefs h vs.arena = arenaClauseRefs h0 vs0.arena ∧
  (h0.confl_type = 2#64 → arenaClauseGarb vs.arena h0.confl_ref.toNat = false)

private def DedSeedPost (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
    (hp : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64)) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (seed_ok : Bool) (m' : Mem 64) : Prop :=
  ∃ (hb : FullHdr) (extb : List (BitVec 64)) (vsb : ArrVals),
    M6Geom hp extb ∧ M6ExtW2aRel ext0 extb ∧ DeduceLengthsOk hb vsb ∧
    DeduceCutCoreInvW F0 F_cur cut hb vsb ∧ AnaMarksCov hb vsb.mark vsb.work_stk1 ∧
    DedStaticEq h0 hb vs0 vsb ∧ DedInitConfl h0 hb vs0 vsb ∧
    (seed_ok = true → DedStateInv F0 F_cur cut hb.trail_end.toNat hp h0 hb ext0 extb vs0 vsb) ∧
    (DedFocusMem hp h0 hb extb vsb ⋆ R) m'

private def DedBrkInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64)) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (uip : BitVec 32) (m' : Mem 64) : Prop :=
  ∃ (cut_cur : Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals),
    M6Geom hp ext ∧ M6ExtW2aRel ext0 ext ∧ DeduceLengthsOk h vs ∧
    DeduceCutCoreInvW F0 F_cur cut_cur h vs ∧ AnaMarksCov h vs.mark vs.work_stk1 ∧
    DedStaticEq h0 h vs0 vs ∧ 1 ≤ h.tmp_len.toNat ∧ h.tmp_len.toNat ≤ h.cur_vars.toNat ∧
    DedLowerInv h vs ∧
    (uip = 0xFFFFFFFF#32 ∨
      ((vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat ∧
        uip.toNat < 2 * h.cur_vars.toNat ∧ vs.values[uip.toNat]?.getD 0#8 = 0xFF#8 ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause (uip.toNat :: dedLowerLits vs.tmp_lits h.tmp_len.toNat)))) ∧
    (DedFocusMem hp h0 h ext vs ⋆ R) m'

private def DedLpInv (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
    (hp : BitVec 64) (h0 hb : FullHdr) (ext0 : List (BitVec 64)) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (tc idx resolved : BitVec 64) (m' : Mem 64) : Prop :=
  ∃ (cut_cur : Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals),
    h.tmp_cnt = tc ∧ cut_cur ≤ cut ∧
    DedStateInv F0 F_cur cut_cur idx.toNat hp h0 h ext0 ext vs0 vs ∧
    idx.toNat ≤ h.trail_end.toNat ∧ resolved.toNat + idx.toNat ≤ h.trail_end.toNat ∧
    (resolved = 0#64 → h.res_sz = hb.res_sz) ∧ (resolved = 0#64 → DedInitConfl h0 h vs0 vs) ∧
    (DedFocusMem hp h0 h ext vs ⋆ R) m'

private theorem ded_clear_ret0_wp {Γ : Env} (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {hp : Val i64} {h0 h : FullHdr}
    {ext0 ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (hm6 : M6Geom hp ext) (hext : M6ExtW2aRel ext0 ext) (hlen : DeduceLengthsOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hcov : AnaMarksCov h vs.mark vs.work_stk1)
    (hstat : DedStaticEq h0 h vs0 vs) (hm : (DedFocusMem hp h0 h ext vs ⋆ R) m) :
    wp Γ Q X (dedReset hp 0#64) m := by
  refine wp_call_of_spec _ _ (ded_clear_call_wp hClr hlen.toResetAna hstat.hdr.cfg hm
    fun mrk' m' hmrk _ _ hzero hm' => ?_)
  exact head_wp_ret rfl <| ded_post_ret0 hQ hm6 hext (ded_lengthsOk_clear hlen hmrk)
    (ded_cutCoreInvW_congr hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun v hv => hzero hcov v hv) (dedStaticEq_mrk hstat ⟨rfl, rfl⟩) hm'

private def DedHdrTail (hp : BitVec 64) (h_ptr : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆ (array (t := i8) h_ptr.mark vs.mark ⋆
    (array (t := i32) h_ptr.level vs.level ⋆ (array (t := i32) h_ptr.reason vs.reason ⋆
      (array (t := i32) h_ptr.trail vs.trail ⋆ (array (t := i32) h_ptr.tmp_lits vs.tmp_lits ⋆
        (array (t := i32) h_ptr.arena vs.arena ⋆ (ArrSet h_ptr dedRestArrs vs ⋆ R)))))))

private noncomputable def dedInitAna (h0 : FullHdr) : FullHdr :=
  anaLitHdr h0 0#64 0#64 1#64 0#64 0#64

private theorem dedFocus_to_hdr {hp h_ptr h ext vs R m}
    (hm : (DedFocusMem hp h_ptr h ext vs ⋆ R) m) :
    (Eq (h.toBytes.At hp) ⋆ DedHdrTail hp h_ptr ext vs R) m := by
  dsimp only [DedFocusMem, DedHdrTail] at hm ⊢; simp only [sep_assoc] at hm ⊢; exact hm

private theorem dedFocus_of_hdr {hp h_ptr h ext vs R m}
    (hm : (Eq (h.toBytes.At hp) ⋆ DedHdrTail hp h_ptr ext vs R) m) :
    (DedFocusMem hp h_ptr h ext vs ⋆ R) m := by
  dsimp only [DedFocusMem, DedHdrTail] at hm ⊢; simp only [sep_assoc] at hm ⊢; exact hm

private def DedTmpTail (hp : BitVec 64) (h_ptr : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆ (array (t := i8) h_ptr.mark vs.mark ⋆
    (array (t := i32) h_ptr.level vs.level ⋆ (array (t := i32) h_ptr.reason vs.reason ⋆
      (array (t := i32) h_ptr.trail vs.trail ⋆
        (array (t := i32) h_ptr.arena vs.arena ⋆ (ArrSet h_ptr dedRestArrs vs ⋆ R))))))

private theorem dedFocus_to_tmp {hp h_ptr h ext vs R m}
    (hm : (DedFocusMem hp h_ptr h ext vs ⋆ R) m) :
    (Eq (h.toBytes.At hp) ⋆ (array (t := i32) h_ptr.tmp_lits vs.tmp_lits ⋆
      DedTmpTail hp h_ptr ext vs R)) m := by
  have hm1 := dedFocus_to_hdr hm; dsimp only [DedHdrTail] at hm1
  unfold DedTmpTail; exact sep_tmp_pack ▸ hm1

private theorem dedFocus_of_tmp {hp h_ptr h ext vs R m}
    (hm : (Eq (h.toBytes.At hp) ⋆ (array (t := i32) h_ptr.tmp_lits vs.tmp_lits ⋆
      DedTmpTail hp h_ptr ext vs R)) m) : (DedFocusMem hp h_ptr h ext vs ⋆ R) m := by
  apply dedFocus_of_hdr; dsimp only [DedHdrTail]
  unfold DedTmpTail at hm; exact sep_tmp_pack.symm ▸ hm

private def DedLpArrTail (hp : BitVec 64) (h_ptr : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆ (array (t := i32) h_ptr.tmp_lits vs.tmp_lits ⋆
    (array (t := i32) h_ptr.arena vs.arena ⋆ (ArrSet h_ptr dedRestArrs vs ⋆ R)))

private theorem dedFocus_to_lparr {hp h_ptr h ext vs R m}
    (hm : (DedFocusMem hp h_ptr h ext vs ⋆ R) m) :
    (Eq (h.toBytes.At hp) ⋆ (array (t := i8) h_ptr.mark vs.mark ⋆
      (array (t := i32) h_ptr.level vs.level ⋆ (array (t := i32) h_ptr.reason vs.reason ⋆
        (array (t := i32) h_ptr.trail vs.trail ⋆ DedLpArrTail hp h_ptr ext vs R))))) m := by
  have hm1 := dedFocus_to_hdr hm; dsimp only [DedHdrTail] at hm1
  unfold DedLpArrTail; exact sep_lparr_pack ▸ hm1

private theorem dedFocus_of_lparr {hp h_ptr h ext vs R m}
    (hm : (Eq (h.toBytes.At hp) ⋆ (array (t := i8) h_ptr.mark vs.mark ⋆
      (array (t := i32) h_ptr.level vs.level ⋆ (array (t := i32) h_ptr.reason vs.reason ⋆
        (array (t := i32) h_ptr.trail vs.trail ⋆ DedLpArrTail hp h_ptr ext vs R))))) m) :
    (DedFocusMem hp h_ptr h ext vs ⋆ R) m := by
  apply dedFocus_of_hdr; dsimp only [DedHdrTail]
  unfold DedLpArrTail at hm; exact sep_lparr_pack.symm ▸ hm

private theorem ded_lengthsOk_anaLit_of_anaLitOk {h : FullHdr} {vs : ArrVals}
    (hlen : DeduceLengthsOk h vs) (mcl tc tl ant res : BitVec 64) (mrk' : List (BitVec 8))
    (tmp' ws1' : List (BitVec 32)) (hok : AnaLitOk (anaLitHdr h mcl tc tl ant res)
      { vs with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' })
    (htl_cv : tl.toNat ≤ h.cur_vars.toNat) : DeduceLengthsOk (anaLitHdr h mcl tc tl ant res)
      { vs with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' } :=
  ded_lengthsOk_anaLit hlen (Nat.le_trans htl_cv hlen.cur_vars_le)
    hok.min_clr_len_le hok.mark_len hok.tmp_lits_len hok.work_stk1_len

private theorem dedStaticEq_of_anaLit {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hs : DedStaticEq h0 h vs0 vs) (mcl tc tl ant res : BitVec 64) (mrk' : List (BitVec 8))
    (tmp' ws1' : List (BitVec 32)) : DedStaticEq h0 (anaLitHdr h mcl tc tl ant res) vs0
      { vs with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' } :=
  hs.trans ⟨deduceHdrFrame_of_anaLitHdr _ _ _ _ _ _, rfl, rfl, rfl,
    fun a hna => by cases a <;> first | rfl | exact absurd hna (by decide), rfl, rfl⟩

private theorem ded_analyzeRsnOk {h : FullHdr} {vs : ArrVals} (hlen : DeduceLengthsOk h vs)
    (htl : h.tmp_len.toNat ≤ h.cur_vars.toNat) : AnalyzeRsnOk h vs :=
  ⟨hlen.max_vars_lt, hlen.arena_cap_lt, hlen.cur_vars_le, hlen.arena_len_le, hlen.trail_end_le,
    htl, hlen.min_clr_len_le, hlen.arena_len_arr, hlen.level_len, hlen.frame_trail_len,
    hlen.min_clr_len_arr, hlen.mark_len, hlen.tmp_lits_len, hlen.work_stk1_len⟩

private theorem ded_seed_bin_wp {Γ : Env} (hLit : Γ.Has "kissat_analyze_literal" analyzeLiteralSpec)
    {F0 F_cur cut} {hp : BitVec 64} {h0 : FullHdr} {ext0} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m : Mem 64} (hm6 : M6Geom hp ext0)
    (hlena : DeduceLengthsOk (dedInitAna h0) vs0)
    (hwa : DeduceCutCoreInvW F0 F_cur cut (dedInitAna h0) vs0)
    (hlp0 : SparseWatchLargePairs0 h0 vs0)
    (hcov_a : AnaMarksCov (dedInitAna h0) vs0.mark vs0.work_stk1)
    (hstat_a : DedStaticEq h0 (dedInitAna h0) vs0 vs0)
    (hconfl_a : DeduceConflictOkCut F_cur cut (dedInitAna h0) vs0)
    (htc_a_eq : (0#64 : BitVec 64).toNat =
      (dedCurTrailIdxs (dedInitAna h0) vs0 h0.trail_end.toNat).length)
    (hlow_a : DedLowerInv (dedInitAna h0) vs0) (hmcov_a : DedMarksCov (dedInitAna h0) vs0)
    (hcm_a : DedCurMarksBelow (dedInitAna h0) vs0 h0.trail_end.toNat cut)
    (hana_a : AnaLitOk (dedInitAna h0) vs0) (hct0 : h0.confl_type = 1#64)
    (hm : (DedFocusMem hp h0 (dedInitAna h0) ext0 vs0 ⋆ R) m)
    {J1 : Cont [.bool]} (hJ1 : ∀ (xs : Tup Val [.bool]) (m' : Mem 64),
      DedSeedPost F0 F_cur cut hp h0 ext0 vs0 R xs.1 m' → J1 xs m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_analyze_literal"
        (.var hp, .var (h0.confl_lit0.setWidth 32), .imm 0xFFFFFFFF#32, ()) fun p =>
        .jnz (.var p.1) (dedAddLoad i64 hp 544#64 fun ld2 => dedTrunc32 ld2 fun p3 =>
          .call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_analyze_literal"
            (.var hp, .var p3, .imm 0xFFFFFFFF#32, ()) fun p4 =>
            .jnz (.var p4.1) (.jump J1 (.imm true, ())) (.jump J1 (.imm false, ())))
          (.jump J1 (.imm false, ()))) m := by
  let ha := dedInitAna h0; have hct1 : ha.confl_type = 1#64 := hct0
  obtain ⟨_, hl0_lt, hl1_lt, hl0_f, hl1_f, hent_bin⟩ := hconfl_a.1.resolve_right (fun h => by
    have hct2 : ha.confl_type = 2#64 := h.1; rw [hct1] at hct2; exact absurd hct2 (by decide))
  have hl0_32 : (h0.confl_lit0.setWidth 32).toNat = ha.confl_lit0.toNat :=
    ded_lit32_toNat (Nat.lt_of_lt_of_le hl0_lt (Nat.mul_le_mul_left 2 hlena.cur_vars_le))
      hlena.max_vars_lt
  have hl1_32 : (h0.confl_lit1.setWidth 32).toNat = ha.confl_lit1.toNat :=
    ded_lit32_toNat (Nat.lt_of_lt_of_le hl1_lt (Nat.mul_le_mul_left 2 hlena.cur_vars_le))
      hlena.max_vars_lt
  have hc_tail := hconfl_a.2; rw [ite_eq_left hct1] at hc_tail
  have hres_a : ha.res_sz = BitVec.ofNat 64 ((ha.tmp_len.toNat - 1) + ha.tmp_cnt.toNat) := rfl
  have htc_a_lt : ha.tmp_cnt.toNat + 1 < 2 ^ 64 := by change 0 + 1 < 2 ^ 64; decide
  refine wp_call_of_spec _ _ (ded_lit_call_wp hLit (lit := h0.confl_lit0.setWidth 32)
    (skip_var := 0xFFFFFFFF#32) hana_a hcov_a htc_a_lt hstat_a.hdr.cfg hm
    fun ok1 mrk1 tmp1 ws1 tc1 tl1 mcl1 ant1 res1 m1 hana1 hcov1 htl1_ge htl1_le htl1_cv _ _
      hres1 htc1 hmp1 htp1 hnm1 hnt1 hok1 hm1 => ?_)
  dsimp only [Arg.val] at hm1
  let hb1 := anaLitHdr ha mcl1 tc1 tl1 ant1 res1
  let vsb1 := { vs0 with mark := mrk1, tmp_lits := tmp1, work_stk1 := ws1 }
  have hlen1 := ded_lengthsOk_anaLit_of_anaLitOk hlena mcl1 tc1 tl1 ant1 res1 mrk1 tmp1 ws1 hana1
    htl1_cv
  have hw1 := ded_cutCoreInvW_anaLit hwa mcl1 tc1 tl1 ant1 res1 mrk1 tmp1 ws1
  have hstat1 := dedStaticEq_of_anaLit hstat_a mcl1 tc1 tl1 ant1 res1 mrk1 tmp1 ws1
  refine wp_jnz_bool ok1 rfl (fun hok1_t => ?_) (fun _ => head_wp_jump rfl rfl <|
    hJ1 (false, ()) m1 ⟨hb1, ext0, vsb1, hm6, M6ExtW2aRel.refl ext0, hlen1, hw1, hcov1, hstat1,
      ⟨rfl, rfl, rfl, fun h => absurd (hct0.symm.trans h) (by decide)⟩,
      fun h => Bool.noConfusion h, hm1⟩)
  obtain ⟨_, _, _, _, htl1_1, htl1_cv', htc1_eq, hlow1, hmcov1, hcm1, _, hl0_res, hres1',
      hm6_1, hext1⟩ :=
    ded_seed_lit_step hm6 (M6ExtW2aRel.refl ext0) hlena hwa hstat_a
      (Nat.le_refl 1) htc_a_eq hlow_a hmcov_a hcm_a hres_a (by rw [hl0_32]; exact hl0_lt)
      (by rw [hl0_32]; exact hl0_f) (fun h => by
        rw [hl0_32] at h; obtain ⟨m, hm, heq⟩ := hc_tail.1 h
        exact ⟨m, hm, by rw [hl0_32]; exact heq⟩)
      hb1 vsb1 rfl rfl hana1 hcov1 htl1_ge htl1_le htl1_cv hmp1 htp1 hnm1 hnt1 hres1 htc1
      ⟨(hok1 hok1_t).1, (hok1 hok1_t).2
        (ded_ne_ff_of_lt (hok1 hok1_t).1 hlena.cur_vars_le hlena.max_vars_lt)⟩
  have htc1_lt : hb1.tmp_cnt.toNat + 1 < 2 ^ 64 := ded_bv64_zero_add_ite_lt htc1
  refine ded_ld_hdr (by decide) (FullHdr.slice_confl_lit1 hb1) (dedFocus_to_hdr hm1) <|
    head_wp_trunc rfl (by decide) <| wp_call_of_spec _ _
      (ded_lit_call_wp hLit (lit := h0.confl_lit1.setWidth 32) (skip_var := 0xFFFFFFFF#32)
        hana1 hcov1 htc1_lt hstat1.hdr.cfg hm1
        fun ok2 mrk2 tmp2 ws2 tc2 tl2 mcl2 ant2 res2 m2 hana2 hcov2 htl2_ge htl2_le htl2_cv _ _
          hres2 htc2 hmp2 htp2 hnm2 hnt2 hok2 hm2 => ?_)
  dsimp only [Arg.val] at hm2
  let hb2 := anaLitHdr hb1 mcl2 tc2 tl2 ant2 res2
  let vsb2 := { vsb1 with mark := mrk2, tmp_lits := tmp2, work_stk1 := ws2 }
  have hlen2 := ded_lengthsOk_anaLit_of_anaLitOk hlen1 mcl2 tc2 tl2 ant2 res2 mrk2 tmp2 ws2 hana2
    htl2_cv
  have hw2 := ded_cutCoreInvW_anaLit hw1 mcl2 tc2 tl2 ant2 res2 mrk2 tmp2 ws2
  have hstat2 := dedStaticEq_of_anaLit hstat1 mcl2 tc2 tl2 ant2 res2 mrk2 tmp2 ws2
  refine wp_jnz_bool ok2 rfl (fun hok2_t => ?_) (fun _ => head_wp_jump rfl rfl <|
    hJ1 (false, ()) m2 ⟨hb2, ext0, vsb2, hm6_1, hext1, hlen2, hw2, hcov2, hstat2,
      ⟨rfl, rfl, rfl, fun h => absurd (hct0.symm.trans h) (by decide)⟩,
      fun h => Bool.noConfusion h, hm2⟩)
  obtain ⟨_, _, _, _, htl2_1, htl2_cv', htc2_eq, hlow2, hmcov2, hcm2, _, hl1_res, hres2',
      hm6_2, hext2⟩ := ded_seed_lit_step hm6_1 hext1 hlen1 hw1 hstat1 htl1_1 htc1_eq hlow1
    hmcov1 hcm1 hres1' (by rw [hl1_32, hstat1.cur_vars]; exact hl1_lt)
    (by rw [hl1_32, hstat1.values]; exact hl1_f)
    (fun h => by rw [hl1_32, hstat1.level, hstat1.cur_level] at h
                 obtain ⟨m, hm, heq⟩ := hc_tail.2 h
                 exact ⟨m, hm, by rw [hl1_32, hstat1.trail]; exact heq⟩)
    hb2 vsb2 rfl rfl hana2 hcov2 htl2_ge htl2_le htl2_cv hmp2 htp2 hnm2 hnt2 hres2 htc2
    ⟨(hok2 hok2_t).1, (hok2 hok2_t).2
      (ded_ne_ff_of_lt (hok2 hok2_t).1 hlen1.cur_vars_le hlen1.max_vars_lt)⟩
  have htl2_l : tl2.toNat ≤ tmp2.length := by
    rw [hana2.tmp_lits_len, anaLitHdr_max_vars]
    exact Nat.le_trans htl2_cv hlen1.cur_vars_le
  have hl0_mono : h0.confl_lit0.toNat ∈ dedActiveResolvent hb1 vsb1 hb1.trail_end.toNat →
      h0.confl_lit0.toNat ∈ dedActiveResolvent hb2 vsb2 hb2.trail_end.toNat := fun h => by
    have h1 := dedMem_activeResolvent_mono (mcl' := mcl2) (tc' := tc2) (ant' := ant2)
      (res' := res2) hlen1 hw1 htl2_l htl2_ge htp2 hmp2 h
    have hvs2' : vsb2 = { { vsb1 with mark := mrk2, tmp_lits := tmp2 } with
        work_stk1 := ws2 } := arrVals_mrk_tmp_ws1 vsb1 mrk2 tmp2 ws2
    rw [hvs2', dedActiveResolvent_with_ws1, anaLitHdr_trail_end hb1]; exact h1
  have hlp_b2 : SparseWatchLargePairs0 hb2 vsb2 :=
    SparseWatchLargePairs0.congr rfl rfl rfl rfl rfl rfl hlp0
  have hst := ded_seed_bin_sem (h0 := h0) (ha := hb1) (hb := hb2) (vsa := vsb1) (vsb := vsb2)
    hent_bin (by rw [hl0_32] at hl0_res; exact hl0_res)
    (by rw [hl1_32] at hl1_res; exact hl1_res) hl0_mono hm6_2 hext2 hlen2 hw2 hlp_b2 hcov2
    hstat2 htl2_1 htl2_cv' htc2_eq hlow2 hmcov2 hcm2 hres2'
  exact head_wp_jump rfl rfl <| hJ1 (true, ()) m2 ⟨hb2, ext0, vsb2, hm6_2, hext2, hlen2, hw2, hcov2,
    hstat2, ⟨rfl, rfl, rfl, fun h => absurd (hct0.symm.trans h) (by decide)⟩, fun _ => hst, hm2⟩

private def dedEarlyExitExpr (hp : Val i64) (seed_ok : Val .bool) : Expr Val Cont [i64] :=
  .call (as := [i64]) (bs := []) "kissat_reset_analyzed" (.var hp, ()) fun _ =>
    .jnz (.var seed_ok)
      (dedAddLoad i64 hp 192#64 fun ld => dedCmp64 .eq (.var ld) (.imm 1#64) fun p2 =>
        .jnz (.var p2) (.ret (.imm 20#64, ())) (.ret (.imm 0#64, ()))) (.ret (.imm 0#64, ()))

private theorem ded_early_exit_wp {Γ : Env} (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 hb : FullHdr} {ext0 extb} {vs0 vsb : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q) (hm6 : M6Geom hp extb)
    (hext : M6ExtW2aRel ext0 extb) (hlen : DeduceLengthsOk hb vsb)
    (hw : DeduceCutCoreInvW F0 F_cur cut hb vsb) (hcov : AnaMarksCov hb vsb.mark vsb.work_stk1)
    (hstat : DedStaticEq h0 hb vs0 vsb) (seed_ok : Bool)
    (hst_b : seed_ok = true →
      DedStateInv F0 F_cur cut hb.trail_end.toNat hp h0 hb ext0 extb vs0 vsb)
    (hdisj : seed_ok = false ∨ hb.tmp_cnt = 0#64) (hm : (DedFocusMem hp h0 hb extb vsb ⋆ R) m) :
    wp Γ Q X (dedEarlyExitExpr hp seed_ok) m := by
  refine wp_call_of_spec _ _ (ded_clear_call_wp hClr hlen.toResetAna hstat.hdr.cfg hm
    fun mrk' m' hmrk _ _ hzero hm' => ?_)
  dsimp only [Arg.val] at hm'
  let h' := hb.set_min_clr_len 0#64; let vs' := { vsb with mark := mrk' }
  have hmrk0 : MrkZero h' mrk' := fun v hv => hzero hcov v hv
  have hlen' := ded_lengthsOk_clear hlen hmrk
  have hw' : DeduceCutCoreInvW F0 F_cur cut h' vs' :=
    ded_cutCoreInvW_congr hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hstat' : DedStaticEq h0 h' vs0 vs' := dedStaticEq_mrk hstat ⟨rfl, rfl⟩
  refine wp_jnz_bool seed_ok rfl (fun hs_t => ?_) (fun _ => head_wp_ret rfl <|
    ded_post_ret0 hQ hm6 hext hlen' hw' hmrk0 hstat' hm')
  refine ded_ld_hdr (by decide) (FullHdr.slice_tmp_len h') (dedFocus_to_hdr hm') <|
    ded_jnz64_eq (fun htl_1 => head_wp_ret rfl <| ded_post_ret20 hQ hm6 hext hlen' hw' hmrk0 hstat'
      (ded_unsat_of_seed0 (hst_b hs_t) (hdisj.resolve_left (by rw [hs_t]; decide)) htl_1) hm')
      (fun _ => head_wp_ret rfl <| ded_post_ret0 hQ hm6 hext hlen' hw' hmrk0 hstat' hm')

private def dedHafterExpr (hp tmp_lits_p : Val i64) (uip_v : Val i32) : Expr Val Cont [i64] :=
  dedCmp32 .eq (.var uip_v) (.imm 0xFFFFFFFF#32) fun p => .jnz (.var p) (dedReset hp 0#64)
    (.let_ (Op.mk (.sext 32 64) (.imm 0#32, ())) fun p1 =>
      dedOp64 (.mul i64) (.var p1.1) (.imm 4#64) fun p2 =>
        dedOp64 (.add i64) (.var tmp_lits_p) (.var p2) fun p3 =>
          .store (t := i32) (.var uip_v) (.var p3)
            (dedAddLoad i64 hp 272#64 fun ld => dedAddStore i64 (.var ld) hp 1144#64
              (dedReset hp 1#64)))

private theorem ded_hafter_wp {Γ : Env} (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : Val i64} {h0 hb : FullHdr}
    {ext0 : List (BitVec 64)} {vs0 : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {uip : BitVec 32} (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (hb_tmp : hb.tmp_lits = h0.tmp_lits)
    (hbrk : DedBrkInv F0 F_cur hp h0 ext0 vs0 R uip m) :
    wp Γ Q X (dedHafterExpr hp hb.tmp_lits uip) m := by
  rcases hbrk with ⟨cut_cur, h, ext, vs, hm6, hext, hlen, hw, hcov, hstat, htl_ge, htl_cv, hlow,
    huip, hm⟩
  refine ded_jnz32_eq (fun _ => ded_clear_ret0_wp hClr hQ hm6 hext hlen hw hcov hstat hm)
    fun hne => ?_
  have htmp_pos : 0 < vs.tmp_lits.length := by
    rw [hlen.tmp_lits_len]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : 0 < 1) htl_ge)
      (Nat.le_trans htl_cv hlen.cur_vars_le)
  have htmp_mem := dedFocus_to_tmp hm; rw [← hb_tmp] at htmp_mem
  refine head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (ded_addr_sext0 hb.tmp_lits) htmp_pos (sep_f1 htmp_mem)
      fun m1 hm1 => ?_
  have hm1' := sep_u1 hm1
  refine ded_ld_hdr (by decide) (FullHdr.slice_min_clr_len h) hm1' <|
    ded_st_hdr (by decide) (FullHdr.slice_res_sz h) (FullHdr.set_res_sz_toBytes h h.min_clr_len)
      hm1' fun m_st hm_st => ?_
  obtain ⟨hlv, hlt, hf, hent⟩ := huip.resolve_left hne
  let h1 := h.set_res_sz h.min_clr_len
  let vs1 := { vs with tmp_lits := vs.tmp_lits.set 0 uip }
  have hm1_f : (DedFocusMem hp h0 h1 ext vs1 ⋆ R) m_st := dedFocus_of_tmp (by
    have htail : DedTmpTail hp h0 ext vs R = DedTmpTail hp h0 ext vs1 R := rfl
    rw [hb_tmp, htail] at hm_st; exact hm_st)
  have hlen1 : DeduceLengthsOk h1 vs1 :=
    { ded_lengthsOk_with_res hlen h.min_clr_len with
      tmp_lits_len := by rw [List.length_set]; exact hlen.tmp_lits_len }
  have hstat1 : DedStaticEq h0 h1 vs0 vs1 := hstat.trans ⟨⟨rfl, rfl⟩, rfl, rfl, rfl,
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide), rfl, rfl⟩
  refine wp_call_of_spec _ _ (ded_clear_call_wp hClr hlen1.toResetAna hstat1.hdr.cfg hm1_f
    fun mrk' m' hmrk _ _ hzero hm' => ?_)
  exact head_wp_ret rfl <| ded_post_ret1 hQ hm6 hext (ded_lengthsOk_clear hlen1 hmrk)
    (ded_cutCoreInvW_congr hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun v hv => hzero hcov v hv) (dedStaticEq_mrk hstat1 ⟨rfl, rfl⟩)
    htl_ge htl_cv hlow rfl rfl rfl rfl rfl rfl hlv hlt hf hent hm'

private def dedOtfsSubsumeRet2Expr (hp resolved_v init_res_sz old_ct old_cr : Val i64)
    (new_confl_arg : Arg Val i32) (to_bin : Bool) : Expr Val Cont [i64] :=
  .group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
    dedAddLoad i64 hp 272#64 fun ld => dedAddStore i64 (.var ld) hp 1144#64 (dedReset hp 2#64))
    Blocks.nil) fun Js =>
    dedCmp64 .eq (.var resolved_v) (.imm 1#64) fun p => .jnz (.var p)
      (dedAddLoad i64 hp 1144#64 fun ld => dedCmp64 .ult (.var ld) (.var init_res_sz) fun p2 =>
        .jnz (.var p2)
          (.call (as := [i64, i32, i64, i64, .bool]) (bs := []) "kissat_on_the_fly_subsume"
            (.var hp, new_confl_arg, .var old_ct, .var old_cr, .imm to_bin, ())
            fun _ => .jump Js.1 PUnit.unit) (.jump Js.1 PUnit.unit)) (.jump Js.1 PUnit.unit)

private def dedOtfsBinTrueExpr (hp : Val i64) (_rsn : Val i32)
    (resolved_v init_res_sz old_ct old_cr : Val i64) : Expr Val Cont [i64] :=
  dedOtfsSubsumeRet2Expr hp resolved_v init_res_sz old_ct old_cr (.imm 0#32) true

private def dedOtfsLargeTrueExpr (hp : Val i64) (rsn : Val i32)
    (resolved_v init_res_sz old_ct old_cr : Val i64) : Expr Val Cont [i64] :=
  dedAddStore i64 (.imm 2#64) hp 528#64
    (dedZext64 rsn fun r64 => dedAddStore i64 (.var r64) hp 176#64
      (dedOtfsSubsumeRet2Expr hp resolved_v init_res_sz old_ct old_cr (.var rsn) false))

private theorem ded_otfs_subsume_ret2_wp {Γ : Env}
    (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 F_cur cut_u} {hp : Val i64} {h0 h_otfs : FullHdr} {ext0 ext_otfs} {vs0 vs_otfs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {resolved_v init_res_sz old_ct old_cr : BitVec 64} {new_confl_arg : Arg Val i32}
    {new_confl : BitVec 32} {to_bin : Bool} (hnc : new_confl_arg.val = new_confl)
    (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q) (hm6 : M6Geom hp ext_otfs)
    (hext : M6ExtW2aRel ext0 ext_otfs) (hlen : DeduceLengthsOk h_otfs vs_otfs)
    (hw : DeduceCutCoreInvW F0 F_cur cut_u h_otfs vs_otfs)
    (hlp : SparseWatchLargePairs0 h_otfs vs_otfs)
    (hcov : AnaMarksCov h_otfs vs_otfs.mark vs_otfs.work_stk1)
    (hstat : DedStaticEq h0 h_otfs vs0 vs_otfs)
    (hconfl : DeduceConflictOkCut F_cur cut_u h_otfs vs_otfs)
    (hng_old : resolved_v = 1#64 → h_otfs.res_sz < init_res_sz → old_ct = 2#64 →
      old_cr ≠ 0xFFFFFFFF#64 → arenaClauseGarb vs_otfs.arena old_cr.toNat = false)
    (hsub_pre : resolved_v = 1#64 → h_otfs.res_sz < init_res_sz → old_ct = 2#64 →
      old_cr ≠ 0xFFFFFFFF#64 → old_cr.toNat ∈ arenaClauseRefs h_otfs vs_otfs.arena ∧
      (to_bin = false → new_confl.toNat ∈ arenaClauseRefs h_otfs vs_otfs.arena) ∧
      ∀ idx < h_otfs.trail_end.toNat, let v := (vs_otfs.trail[idx]?.getD 0#32).toNat / 2
        let rsn := vs_otfs.reason[v]?.getD 0xFFFFFFFF#32
        (idx < cut_u ∨ (vs_otfs.level[v]?.getD 0#32).toNat < h_otfs.cur_level.toNat) →
        rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ old_cr.toNat)
    (hconfl_pres : resolved_v = 1#64 → h_otfs.res_sz < init_res_sz →
      ∀ (arena' : List (BitVec 32)) (ag' ni' nr' : BitVec 64),
        let h' := otfsSubsumeHdr h_otfs ag' nr' ni'; let vs' := { vs_otfs with arena := arena' }
        arenaClauseRefs h' arena' = arenaClauseRefs h_otfs vs_otfs.arena →
        (∀ r ∈ arenaClauseRefs h_otfs vs_otfs.arena, arenaClauseLits arena' r =
          arenaClauseLits vs_otfs.arena r ∧ ((old_ct = 2#64 → r ≠ old_cr.toNat) →
            arenaClauseGarb arena' r = arenaClauseGarb vs_otfs.arena r)) →
        DeduceConflictOkCut F_cur cut_u h' vs')
    (hm : (DedFocusMem hp h0 h_otfs ext_otfs vs_otfs ⋆ R) m) :
    wp Γ Q X (dedOtfsSubsumeRet2Expr hp resolved_v init_res_sz old_ct old_cr
      new_confl_arg to_bin) m := by
  refine wp_join0 (fun m' => ∃ (h_s : FullHdr) (vs_s : ArrVals),
      DeduceLengthsOk h_s vs_s ∧ DeduceCutCoreInvW F0 F_cur cut_u h_s vs_s ∧
      SparseWatchLargePairs0 h_s vs_s ∧ AnaMarksCov h_s vs_s.mark vs_s.work_stk1 ∧
      DedStaticEq h0 h_s vs0 vs_s ∧ DeduceConflictOkCut F_cur cut_u h_s vs_s ∧
      (DedFocusMem hp h0 h_s ext_otfs vs_s ⋆ R) m') ?_ ?_
  · intro _ m' ⟨h_s, vs_s, hlen_s, hw_s, hlp_s, hcov_s, hstat_s, hconfl_s, hm_s⟩
    rw [Blocks.get_here]
    have hm_s_hdr := dedFocus_to_hdr hm_s
    refine ded_ld_hdr (by decide) (FullHdr.slice_min_clr_len h_s) hm_s_hdr <|
      ded_st_hdr (by decide) (FullHdr.slice_res_sz h_s)
        (FullHdr.set_res_sz_toBytes h_s h_s.min_clr_len) hm_s_hdr fun m_res hm_res => ?_
    let h1 := h_s.set_res_sz h_s.min_clr_len
    have hm1 : (DedFocusMem hp h0 h1 ext_otfs vs_s ⋆ R) m_res := dedFocus_of_hdr hm_res
    have hlen1 := ded_lengthsOk_with_res hlen_s h_s.min_clr_len
    have hstat1 : DedStaticEq h0 h1 vs0 vs_s :=
      hstat_s.trans ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
    refine wp_call_of_spec _ _ (ded_clear_call_wp hClr hlen1.toResetAna hstat1.hdr.cfg hm1
      fun mrk' m'' hmrk _ _ hzero hm'' => ?_)
    exact head_wp_ret rfl <| ded_post_ret2 hQ hm6 hext (ded_lengthsOk_clear hlen1 hmrk)
      (ded_cutCoreInvW_congr hw_s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (SparseWatchLargePairs0.congr rfl rfl rfl rfl rfl rfl hlp_s)
      (ded_conflOk_congr hconfl_s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl fun _ => ⟨rfl, rfl⟩)
      (fun v hv => hzero hcov_s v hv) (dedStaticEq_mrk hstat1 ⟨rfl, rfl⟩) hm''
  · intro _ hJs
    refine ded_jnz64_eq (fun hr1 => ?_) fun _ =>
      head_wp_jump rfl rfl (hJs m ⟨h_otfs, vs_otfs, hlen, hw, hlp, hcov, hstat, hconfl, hm⟩)
    refine ded_ld_hdr (by decide) (FullHdr.slice_res_sz h_otfs) (dedFocus_to_hdr hm) <|
      ded_jnz64_ult (fun hlt => ?_) fun _ =>
        head_wp_jump rfl rfl (hJs m ⟨h_otfs, vs_otfs, hlen, hw, hlp, hcov, hstat, hconfl, hm⟩)
    refine wp_call_of_spec _ _ (ded_otfs_subsume_call_wp hSub (old_ctype := old_ct)
      (old_cref := old_cr) (new_confl := new_confl_arg.val) (to_bin := to_bin)
      hlen.toOtfsSubsume hw hlp (hng_old hr1 hlt) (by rw [hnc]; exact hsub_pre hr1 hlt)
      hstat.hdr.cfg hm
      fun arena' ag' ni' nr' m' hok' hw' hlp' hrefs' hprops' hm' => ?_)
    let h' := otfsSubsumeHdr h_otfs ag' nr' ni'
    let vs' := { vs_otfs with arena := arena' }
    have hstat' : DedStaticEq h0 h' vs0 vs' := hstat.trans ⟨⟨rfl, rfl⟩, rfl, rfl, rfl,
      fun (a : ArrayFieldTag) ha => by
        cases a <;> first | rfl | exact absurd (by decide : _ ∈ deduceArrs) ha, hrefs', rfl⟩
    exact head_wp_jump rfl rfl <| hJs m' ⟨h', vs',
      { hlen with arena_len_arr := hok'.arena_len_arr }, hw', hlp', hcov, hstat',
      hconfl_pres hr1 hlt arena' ag' ni' nr' hrefs' hprops', hm'⟩

private theorem dedStaticEq_of_anaRsn {h0 h1 h2 : FullHdr} {vs0 vs1 : ArrVals}
    {mrk' : List (BitVec 8)} {tmp' mclr' ar' ws' : List (BitVec 32)}
    (hs : DedStaticEq h0 h1 vs0 vs1) (hfrm : DeduceHdrFrame h1 h2)
    (hrefs : arenaClauseRefs h2 ar' = arenaClauseRefs h1 vs1.arena) :
    DedStaticEq h0 h2 vs0 { vs1 with mark := mrk', tmp_lits := tmp', min_clr := mclr',
                                     arena := ar', work_stk1 := ws' } :=
  hs.trans ⟨hfrm, rfl, rfl, rfl,
    fun a ha => by cases a <;> first | rfl | exact absurd (by decide : _ ∈ deduceArrs) ha,
    hrefs, rfl⟩

private theorem ded_uip_brk_inv {F0 : CNF Nat} {F_cur : List (List Nat)} {cut_cur : Nat}
    {hp : BitVec 64} {h0 h : FullHdr} {ext0 ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {idx idx' : BitVec 64} {p_bv : BitVec 32} {m : Mem 64}
    (hs : DedStateInv F0 F_cur cut_cur idx.toNat hp h0 h ext0 ext vs0 vs)
    (hidx_pos : 0 < idx.toNat) (hidx'_toNat : idx'.toNat = idx.toNat - 1)
    (hidx'_te : idx'.toNat < h.trail_end.toNat)
    (hp_nat : (vs.trail[idx'.toNat]?.getD 0#32).toNat = p_bv.toNat)
    (hm_p : vs.mark[p_bv.toNat / 2]?.getD 0#8 ≠ 0#8)
    (hl_p : (vs.level[p_bv.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (htc0 : h.tmp_cnt - 1#64 = 0#64)
    (hm : (DedFocusMem hp h0 (h.set_tmp_cnt (h.tmp_cnt - 1#64)) ext vs ⋆ R) m) :
    DedBrkInv F0 F_cur hp h0 ext0 vs0 R (p_bv ^^^ 1#32) m := by
  let h_brk := h.set_tmp_cnt (h.tmp_cnt - 1#64)
  have hst_eq : idx.toNat = idx'.toNat + 1 := ded_succ_eq_of_sub1 hidx_pos hidx'_toNat
  have hct0_idx : (dedCurTrailIdxs h vs idx'.toNat).length = 0 := by
    have h1 := hs.tc_eq
    rw [hst_eq, dedCurTrailIdxs_succ_true (by rw [hp_nat]; exact hm_p)
      (by rw [hp_nat]; exact hl_p), List.length_append, List.length_singleton] at h1
    have hpos : 0 < h.tmp_cnt.toNat := h1 ▸ Nat.succ_pos _
    have h2 : (h.tmp_cnt - 1#64).toNat = h.tmp_cnt.toNat - 1 := Common.bv64_sub1_toNat hpos
    rw [htc0, h1, Nat.add_sub_cancel] at h2; exact h2.symm
  have hent_st : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (dedActiveResolvent h vs (idx'.toNat + 1))) := by
    have h1 := hs.ent; rwa [hst_eq] at h1
  have huip_ent := dedUip_entails hct0_idx (by rw [hp_nat]; exact hm_p)
    (by rw [hp_nat]; exact hl_p) hp_nat hent_st
  have huip_lt : (p_bv ^^^ 1#32).toNat < 2 * h_brk.cur_vars.toNat := by
    have hlt := hs.hw.trail_lits_lt idx'.toNat hidx'_te; rw [hp_nat] at hlt
    exact Common.bv32_xor1_lt hlt
  have huip_f : vs.values[(p_bv ^^^ 1#32).toNat]?.getD 0#8 = 0xFF#8 := by
    refine (hs.hw.vals_neg_iff _ huip_lt).mpr ?_
    rw [bv32_xor1_toNat, nat_xor1_xor1, ← hp_nat]
    exact hs.hw.trail_vals_true idx'.toNat hidx'_te
  exact ⟨cut_cur, h_brk, ext, vs, hs.m6, hs.ext_rel, { hs.len with },
    ded_cutCoreInvW_congr hs.hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hs.cov, hs.stat.trans ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩,
    hs.tl_ge, hs.tl_cv, hs.low,
    Or.inr ⟨by rw [bv32_xor1_toNat, nat_xor1_div2]; exact hl_p, huip_lt, huip_f, huip_ent⟩, hm⟩

private theorem ded_otfs_old_cr_ctx {F0 : CNF Nat} {F_cur : List (List Nat)} {cut st_cut : Nat}
    {h0 h3 h_c : FullHdr} {vs0 vs2 vs_c : ArrVals} {idx' resolved_old : BitVec 64}
    {p_bv rsn : BitVec 32}
    (hw0 : DeduceCutCoreInvW F0 F_cur cut h0 vs0) (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0)
    (hst_cut : st_cut ≤ cut) (hidx'_cut : idx'.toNat < st_cut)
    (hres_add1 : (resolved_old + 1#64).toNat = resolved_old.toNat + 1)
    (hr1 : resolved_old + 1#64 = 1#64) (hct2 : h3.confl_type = 2#64)
    (hinit : resolved_old = 0#64 → DedInitConfl h0 h3 vs0 vs2)
    (hstat3 : DedStaticEq h0 h3 vs0 vs2) (hstat_c : DedStaticEq h0 h_c vs0 vs_c)
    (hp_get3 : (vs2.trail[idx'.toNat]?.getD 0#32).toNat = p_bv.toNat)
    (hrsn_get3 : vs2.reason[p_bv.toNat / 2]?.getD 0xFFFFFFFF#32 = rsn)
    (huip_lt : p_bv.toNat < 2 * h3.cur_vars.toNat) (hnb : (rsn &&& pwBinFlag) = 0#32)
    (hreas_eq : vs_c.reason = vs2.reason) (htrl_eq : vs_c.trail = vs2.trail) :
    h3.confl_ref.toNat ∈ arenaClauseRefs h0 vs0.arena ∧ rsn.toNat ≠ h3.confl_ref.toNat ∧
    (∀ idx < h_c.trail_end.toNat,
      let v := (vs_c.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vs_c.reason[v]?.getD 0xFFFFFFFF#32
      (idx < idx'.toNat ∨ (vs_c.level[v]?.getD 0#32).toNat < h_c.cur_level.toNat) →
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ h3.confl_ref.toNat) ∧
    arenaClauseRefs h3 vs2.arena = arenaClauseRefs h0 vs0.arena ∧
    arenaClauseGarb vs2.arena h3.confl_ref.toNat = false := by
  have hr0 : resolved_old = 0#64 := BitVec.eq_of_toNat_eq (by
    have h1 := congrArg BitVec.toNat hr1; rw [hres_add1] at h1
    exact Nat.add_right_cancel (m := 1) h1)
  obtain ⟨hct0, hcr0, hrefs0, hng0⟩ := hinit hr0
  have hna := ded_otfs_old_cr_nonactive hw0 hconfl0 (Nat.lt_of_lt_of_le hidx'_cut hst_cut) hstat_c
    (by rwa [← hct0])
  have hrsn_ne : rsn ≠ 0xFFFFFFFF#32 := fun h => absurd (h ▸ hnb) (by decide)
  have hrsn_u : vs_c.reason[(vs_c.trail[idx'.toNat]?.getD 0#32).toNat / 2]?.getD
      0xFFFFFFFF#32 = rsn := by rw [hreas_eq, htrl_eq, hp_get3, hrsn_get3]
  have htr_lt : (vs_c.trail[idx'.toNat]?.getD 0#32).toNat < 2 * h_c.cur_vars.toNat := by
    rw [htrl_eq, hp_get3, hstat_c.cur_vars, ← hstat3.cur_vars]; exact huip_lt
  rw [hcr0]
  exact ⟨hna.1, hna.2.1 rsn htr_lt hrsn_u hrsn_ne hnb, hna.2.2, hrefs0, hng0 (hct0.symm.trans hct2)⟩

/-! ## 2. OTFS & Loop-Step WP Helpers -/

private theorem ded_otfs_branch_wp {Γ : Env}
    (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec)
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 hb h2 h3 : FullHdr} {ext0 ext2} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m3 : Mem 64} {idx' : BitVec 64}
    {p_bv rsn : BitVec 32} {resolved_old init_res_sz : BitVec 64} {st_cut : Nat} {Jo : Cont []}
    (hw0 : DeduceCutInvW F0 F_cur cut hp h0 ext0 vs0) (hcur_pos : 0 < h0.cur_level.toNat)
    (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0) (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (hJo : ∀ m'', DedLpInv F0 F_cur cut hp h0 hb ext0 vs0 R h2.tmp_cnt idx' (resolved_old + 1#64)
      m'' → Jo PUnit.unit m'')
    (hst_cut : st_cut ≤ cut) (hidx'_cut : idx'.toNat < st_cut)
    (hidx'_te : idx'.toNat < h3.trail_end.toNat) (h2_tc : h3.tmp_cnt = h2.tmp_cnt)
    (hres_add1 : (resolved_old + 1#64).toNat = resolved_old.toNat + 1)
    (hres_nz1 : resolved_old + 1#64 ≠ 0#64)
    (hres_bd3 : (resolved_old + 1#64).toNat + idx'.toNat ≤ h3.trail_end.toNat)
    (hs3 : DedStateInv F0 F_cur st_cut idx'.toNat hp h0 h3 ext0 ext2 vs0 vs2)
    (hp_get3 : (vs2.trail[idx'.toNat]?.getD 0#32).toNat = p_bv.toNat)
    (hrsn_get3 : vs2.reason[p_bv.toNat / 2]?.getD 0xFFFFFFFF#32 = rsn)
    (hlvl_get3 : (vs2.level[p_bv.toNat / 2]?.getD 0#32).toNat = h3.cur_level.toNat)
    (hnb : (rsn &&& pwBinFlag) = 0#32) (hcref : rsn.toNat ∈ arenaClauseRefs h3 vs2.arena)
    (hng : arenaClauseGarb vs2.arena rsn.toNat = false)
    (hmrk_rsn : ∀ l ∈ arenaClauseLits vs2.arena rsn.toNat, l / 2 ≠ p_bv.toNat / 2 →
      0 < (vs2.level[l / 2]?.getD 0#32).toNat → vs2.mark[l / 2]?.getD 0#8 ≠ 0#8)
    (hant_eq : h3.ant_sz.toNat = ((arenaClauseLits vs2.arena rsn.toNat).filter fun l =>
      decide (0 < (vs2.level[l / 2]?.getD 0#32).toNat)).length) (hlt_ant : h3.res_sz < h3.ant_sz)
    (hinit : resolved_old = 0#64 → DedInitConfl h0 h3 vs0 vs2)
    (hm3 : (DedFocusMem hp h0 h3 ext2 vs2 ⋆ R) m3) :
    wp Γ Q X (dedCmp64 .eq (.var h3.ant_sz) (.imm 3#64) fun p10 => .jnz (.var p10)
      (.call (as := [i64, i32, i32]) (bs := [.bool])
        "kissat_binary_on_the_fly_strengthen" (.var hp, .var rsn, .var p_bv, ()) fun p11 =>
        .jnz (.var p11.1) (dedOtfsBinTrueExpr hp rsn (resolved_old + 1#64) init_res_sz
          h3.confl_type h3.confl_ref) (.jump Jo PUnit.unit))
      (.call (as := [i64, i32, i32]) (bs := [.bool])
        "kissat_large_on_the_fly_strengthen" (.var hp, .var rsn, .var p_bv, ()) fun p11 =>
        .jnz (.var p11.1) (dedOtfsLargeTrueExpr hp rsn (resolved_old + 1#64) init_res_sz
          h3.confl_type h3.confl_ref) (.jump Jo PUnit.unit))) m3 := by
  have huip_lt : p_bv.toNat < 2 * h3.cur_vars.toNat := by
    have h1 := hs3.hw.trail_lits_lt idx'.toNat hidx'_te; rwa [hp_get3] at h1
  have hmk_post : ∀ (h_x : FullHdr) (fl ar wv ws wso gu) (m_x : Mem 64),
      let vs_x : ArrVals :=
        { vs2 with flags := fl, arena := ar, watch_vec := wv, watch_stk := ws, wsort := wso,
                   glue_used := gu }
      DeduceHdrFrame h3 h_x → h_x.tmp_cnt = h3.tmp_cnt → h_x.tmp_len = h3.tmp_len →
      h_x.min_clr_len = h3.min_clr_len → h_x.res_sz = h3.res_sz →
      DeduceLengthsOk h_x vs_x → DeduceCutCoreInvW F0 F_cur idx'.toNat h_x vs_x →
      SparseWatchLargePairs0 h_x vs_x →
      arenaClauseRefs h_x ar = arenaClauseRefs h3 vs2.arena →
      gu[23]? = vs2.glue_used[23]? →
      (DedFocusMem hp h0 h_x ext2 vs_x ⋆ R) m_x →
      DedStaticEq h0 h_x vs0 vs_x ∧ AnaMarksCov h_x vs_x.mark vs_x.work_stk1 ∧
      wp Γ Q X (.jump Jo PUnit.unit) m_x := by
    intro h_x fl ar wv ws wso gu m_x vs_x hfrm htc htl hmcl hrsz hlen_x hw_x hlp_x hrefs_x hgu hm_x
    have harr : ∀ a ∉ deduceArrs, vs_x.get a = vs2.get a := fun a hna => by
      cases a <;> first | rfl | exact absurd (by decide : _ ∈ deduceArrs) hna
    have hstat_x : DedStaticEq h0 h_x vs0 vs_x :=
      hs3.stat.trans ⟨hfrm, rfl, rfl, rfl, harr, hrefs_x, hgu⟩
    have hmv_x : h_x.max_vars = h3.max_vars :=
      (congrArg FullHdrCfg.max_vars hstat_x.hdr.cfg).trans
        (congrArg FullHdrCfg.max_vars hs3.stat.hdr.cfg).symm
    have hcov_x : AnaMarksCov h_x vs_x.mark vs_x.work_stk1 := by
      have hc := hs3.cov; unfold AnaMarksCov at hc ⊢
      rw [hmcl, hstat_x.cur_vars, ← hs3.stat.cur_vars, hmv_x]; exact hc
    have hs_fail := dedStateInv_otfs_fail hs3 hlen_x hw_x hlp_x hfrm rfl rfl rfl rfl rfl rfl
      htc htl hmcl hrsz harr hrefs_x hgu
    exact ⟨hstat_x, hcov_x, head_wp_jump rfl rfl <| hJo m_x ⟨idx'.toNat, h_x, ext2, vs_x,
      by rw [htc, h2_tc], Nat.le_of_lt (Nat.lt_of_lt_of_le hidx'_cut hst_cut), hs_fail,
      by rw [hstat_x.trail_end, ← hs3.stat.trail_end]; exact Nat.le_of_lt hidx'_te,
      by rw [hstat_x.trail_end, ← hs3.stat.trail_end]; exact hres_bd3,
      fun h => absurd h hres_nz1, fun h => absurd h hres_nz1, hm_x⟩⟩
  refine ded_jnz64_eq (fun hant3 => ?_) (fun _ => ?_)
  · have hent_b := otfs_entails_bin_of_res_lt_ant hs3 hcur_pos hidx'_te hidx'_cut hp_get3 hrsn_get3
      hlvl_get3 hnb hcref hng hmrk_rsn hant_eq hant3 hlt_ant
    refine wp_call_of_spec _ _ (ded_otfs_bin_call_wp hBin hs3.len.toOtfsBin hs3.hw hcref hng huip_lt
      hidx'_cut hp_get3 hrsn_get3 hlvl_get3 hent_b hs3.stat.hdr.cfg hm3
      fun ok_b h_b fl_b ar_b wv_b ws_b wso_b gu_b m_b hpres_b hok_b hw_b hrefs_b hgu_b23
        hlp_b hng_oth_b hconfl_b hm_b => ?_)
    dsimp only [Arg.val] at hm_b
    let vs_b : ArrVals :=
      { vs2 with flags := fl_b, arena := ar_b, watch_vec := wv_b, watch_stk := ws_b, wsort := wso_b,
                 glue_used := gu_b }
    have hlen_b := ded_lengthsOk_otfsBin hs3.len hpres_b hok_b
    obtain ⟨hstat_b, hcov_b, hfail_b⟩ := hmk_post h_b fl_b ar_b wv_b ws_b wso_b gu_b m_b
      hpres_b.toDeduceHdrFrame hpres_b.tmp_cnt hpres_b.tmp_len hpres_b.min_clr_len hpres_b.res_sz
      hlen_b hw_b (hlp_b hs3.lp) hrefs_b hgu_b23 hm_b
    refine wp_jnz_bool ok_b rfl (fun ok_t => ?_) (fun _ => hfail_b)
    have hconfl_b' : DeduceConflictOkCut F_cur idx'.toNat h_b vs_b :=
      ded_conflOk_congr (hconfl_b ok_t).2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun h => by rw [(hconfl_b ok_t).1] at h; cases h)
    refine ded_otfs_subsume_ret2_wp hClr hSub (h_otfs := h_b) (new_confl := 0#32) rfl hQ
      hs3.m6 hs3.ext_rel hlen_b hw_b (hlp_b hs3.lp) hcov_b hstat_b hconfl_b'
      (fun hr1 _ hold2 _ => by
        obtain ⟨hmem0, hne, _, hrefs0, hng0⟩ := ded_otfs_old_cr_ctx hw0.core hconfl0 hst_cut
          hidx'_cut hres_add1 hr1 hold2 hinit hs3.stat hstat_b hp_get3 hrsn_get3 huip_lt hnb rfl rfl
        exact (hng_oth_b h3.confl_ref.toNat (hrefs0.symm ▸ hmem0) (Ne.symm hne)).trans hng0)
      (fun hr1 _ hold2 _ => by
        obtain ⟨_, _, hna2, hrefs0, _⟩ := ded_otfs_old_cr_ctx hw0.core hconfl0 hst_cut hidx'_cut
          hres_add1 hr1 hold2 hinit hs3.stat hstat_b hp_get3 hrsn_get3 huip_lt hnb rfl rfl
        exact ⟨by rwa [hrefs_b, hrefs0], fun h => Bool.noConfusion h, hna2⟩)
      (fun _ _ ar' ag' ni'' nr'' hrefs' _ => ded_conflOk_congr (hconfl_b ok_t).2 rfl rfl rfl
        rfl rfl rfl rfl rfl rfl hrefs' (fun h => by rw [(hconfl_b ok_t).1] at h; cases h)) hm_b
  · have hent_l := otfs_entails_large_of_res_lt_ant hs3 hcur_pos hidx'_te hidx'_cut hp_get3
      hrsn_get3 hlvl_get3 hnb hcref hng hmrk_rsn hant_eq hlt_ant
    refine wp_call_of_spec _ _ (ded_otfs_large_call_wp hLarge hs3.len.toOtfsLarge hs3.hw hs3.lp
      hcref hng huip_lt hidx'_cut hp_get3 hrsn_get3 hlvl_get3 hent_l hs3.stat.hdr.cfg hm3
      fun ok_l h_l fl_l ar_l wv_l ws_l wso_l gu_l m_l hpres_l hok_l hw_l hrefs_l hgu_l23
        hlp_l hng_oth_l hlits_l hm_l => ?_)
    dsimp only [Arg.val] at hm_l
    let vs_l : ArrVals :=
      { vs2 with flags := fl_l, arena := ar_l, watch_vec := wv_l, watch_stk := ws_l, wsort := wso_l,
                 glue_used := gu_l }
    have hlen_l := ded_lengthsOk_otfsLarge hs3.len hpres_l hok_l
    obtain ⟨hstat_l, hcov_l, hfail_l⟩ := hmk_post h_l fl_l ar_l wv_l ws_l wso_l gu_l m_l
      hpres_l.toDeduceHdrFrame hpres_l.tmp_cnt hpres_l.tmp_len hpres_l.min_clr_len hpres_l.res_sz
      hlen_l hw_l hlp_l hrefs_l hgu_l23 hm_l
    refine wp_jnz_bool ok_l rfl (fun ok_t => ?_) (fun _ => hfail_l)
    let h_l2 := h_l.set_confl_type 2#64; let h_lg := h_l2.set_confl_ref (rsn.setWidth 64)
    refine ded_st_hdr (by decide) (FullHdr.slice_confl_type h_l)
      (FullHdr.set_confl_type_toBytes h_l 2#64) (dedFocus_to_hdr hm_l) fun m_l2 hm_l2 =>
      head_wp_zext rfl (by decide) <| ded_st_hdr (by decide) (FullHdr.slice_confl_ref h_l2)
        (FullHdr.set_confl_ref_toBytes h_l2 (rsn.setWidth 64)) hm_l2 fun m_lg hm_lg => ?_
    have hm_lg' : (DedFocusMem hp h0 h_lg ext2 vs_l ⋆ R) m_lg := dedFocus_of_hdr hm_lg
    have hw_lg : DeduceCutCoreInvW F0 F_cur idx'.toNat h_lg vs_l :=
      deduceCutCoreInvW_with_hdr hw_l rfl rfl rfl rfl rfl rfl rfl
    have hstat_lg : DedStaticEq h0 h_lg vs0 vs_l :=
      hstat_l.trans ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
    dsimp only [Arg.val] at hlits_l; obtain ⟨hcref_l, hng_l, hvals_l⟩ := hlits_l ok_t
    have hconfl_lg := ded_conflOk_large_init (F_cur := F_cur) (h := h_lg) (vs := vs_l)
      hcref_l hng_l rfl rfl hvals_l
    have hlp_lg : SparseWatchLargePairs0 h_lg vs_l :=
      SparseWatchLargePairs0.congr rfl rfl rfl rfl rfl rfl hlp_l
    refine ded_otfs_subsume_ret2_wp hClr hSub (h_otfs := h_lg) (new_confl := rsn) rfl hQ hs3.m6
      hs3.ext_rel { hlen_l with } hw_lg hlp_lg hcov_l hstat_lg hconfl_lg
      (fun hr1 _ hold2 _ => by
        obtain ⟨hmem0, hne, _, hrefs0, hng0⟩ := ded_otfs_old_cr_ctx hw0.core hconfl0 hst_cut
          hidx'_cut hres_add1 hr1 hold2 hinit hs3.stat hstat_lg hp_get3 hrsn_get3 huip_lt hnb
          rfl rfl
        exact (hng_oth_l h3.confl_ref.toNat (hrefs0.symm ▸ hmem0) (Ne.symm hne)).trans hng0)
      (fun hr1 _ hold2 _ => by
        obtain ⟨_, _, hna2, hrefs0, _⟩ := ded_otfs_old_cr_ctx hw0.core hconfl0 hst_cut hidx'_cut
          hres_add1 hr1 hold2 hinit hs3.stat hstat_lg hp_get3 hrsn_get3 huip_lt hnb rfl rfl
        have har_lg : arenaClauseRefs h_lg vs_l.arena = arenaClauseRefs h_l vs_l.arena := rfl
        exact ⟨by rwa [har_lg, hrefs_l, hrefs0], fun _ => hcref_l, hna2⟩)
      (fun hr1 _ ar' ag' ni' nr' hrefs' hprops' => by
        have hmem_lits := hprops' rsn.toNat hcref_l
        have hcr_nat : h_lg.confl_ref.toNat = rsn.toNat := bv32_setWidth64_toNat rsn
        refine ded_conflOk_congr hconfl_lg rfl rfl rfl rfl rfl rfl rfl rfl rfl hrefs' fun _ =>
          ⟨by rw [hcr_nat]; refine hmem_lits.2 fun hold2 heq => ?_
              exact (ded_otfs_old_cr_ctx hw0.core hconfl0 hst_cut hidx'_cut hres_add1 hr1 hold2
                hinit hs3.stat hstat_lg hp_get3 hrsn_get3 huip_lt hnb rfl rfl).2.1 heq,
           by rw [hcr_nat]; exact hmem_lits.1⟩) hm_lg'

private def dedRsnAfterExpr (hp : Val i64) (p_bv rsn : Val i32)
    (res_next init_res_sz : Val i64) (Js : Cont [i64, i32, i64]) : Expr Val Cont [i64] :=
  dedAddLoad i64 hp 184#64 fun ld => dedAddLoad i64 hp 1144#64 fun ld1 =>
    .group (fun _ => Blocks.cons (fun (p2 : Tup Val [i64]) =>
      dedAddLoad i64 hp 1136#64 fun ld2 =>
        .group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
          .jump Js (.var ld, .imm 0xFFFFFFFF#32, .var res_next, ())) Blocks.nil) fun Jsi =>
          dedCmp64 .uge (.var ld2) (.imm 3#64) fun p4 => .jnz (.var p4)
            (dedCmp64 .ult (.var p2.1) (.var ld2) fun p5 => .jnz (.var p5)
              (.let_ (Op.mk (.and i32) (.var rsn, .imm 0x80000000#32, ())) fun p6 =>
                dedCmp32 .eq (.var p6.1) (.imm 0#32) fun p7 => .jnz (.var p7)
                  (dedAddLoad i64 hp 528#64 fun oct => dedAddLoad i64 hp 176#64 fun ocr =>
                    .group (fun _ => Blocks.cons (fun (_ : Tup Val []) => .jump Jsi.1 PUnit.unit)
                      Blocks.nil) fun Jo =>
                      dedCmp64 .eq (.var ld2) (.imm 3#64) fun p10 => .jnz (.var p10)
                        (.call (as := [i64, i32, i32]) (bs := [.bool])
                          "kissat_binary_on_the_fly_strengthen" (.var hp, .var rsn, .var p_bv, ())
                          fun p11 => .jnz (.var p11.1)
                            (dedOtfsBinTrueExpr hp rsn res_next init_res_sz oct ocr)
                            (.jump Jo.1 PUnit.unit))
                        (.call (as := [i64, i32, i32]) (bs := [.bool])
                          "kissat_large_on_the_fly_strengthen" (.var hp, .var rsn, .var p_bv, ())
                          fun p11 => .jnz (.var p11.1)
                            (dedOtfsLargeTrueExpr hp rsn res_next init_res_sz oct ocr)
                            (.jump Jo.1 PUnit.unit)))
                  (.jump Jsi.1 PUnit.unit)) (.jump Jsi.1 PUnit.unit))
            (.jump Jsi.1 PUnit.unit)) Blocks.nil) fun Js1 =>
      dedCmp64 .ugt (.var ld1) (.imm 0#64) fun p2 => .jnz (.var p2)
        (dedOp64 (.sub i64) (.var ld1) (.imm 1#64) fun p3 =>
          dedAddStore i64 (.var p3) hp 1144#64 (.jump Js1.1 (.var p3, ())))
        (.jump Js1.1 (.var ld1, ()))

private theorem ded_rsn_after_wp {Γ : Env} (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec)
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 hb h2 : FullHdr} {ext0 ext2} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m2 : Mem 64} {idx' : BitVec 64}
    {p_bv rsn : BitVec 32} {resolved_old init_res_sz : BitVec 64} {Js : Cont [i64, i32, i64]}
    (hw0 : DeduceCutInvW F0 F_cur cut hp h0 ext0 vs0) (hcur_pos : 0 < h0.cur_level.toNat)
    (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0) (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (hJs : ∀ (xs : Tup Val [i64, i32, i64]) (m : Mem 64),
      DedLpInv F0 F_cur cut hp h0 hb ext0 vs0 R xs.1 idx' xs.2.2.1 m → Js xs m)
    (st_cut : Nat) (hst_cut : st_cut ≤ cut) (hidx'_cut : idx'.toNat < st_cut)
    (hidx'_te : idx'.toNat < h2.trail_end.toNat) (hpos_res : 0#64 < h2.res_sz)
    (hs3 : DedStateInv F0 F_cur st_cut idx'.toNat hp h0
      (h2.set_res_sz (h2.res_sz - 1#64)) ext0 ext2 vs0 vs2)
    (hp_get3 : (vs2.trail[idx'.toNat]?.getD 0#32).toNat = p_bv.toNat)
    (hrsn_get3 : vs2.reason[p_bv.toNat / 2]?.getD 0xFFFFFFFF#32 = rsn)
    (hlvl_get3 : (vs2.level[p_bv.toNat / 2]?.getD 0#32).toNat = h2.cur_level.toNat)
    (hrsn_ar : (rsn &&& pwBinFlag) = 0#32 →
      rsn.toNat ∈ arenaClauseRefs (h2.set_res_sz (h2.res_sz - 1#64)) vs2.arena ∧
      arenaClauseGarb vs2.arena rsn.toNat = false ∧
      (h2.set_res_sz (h2.res_sz - 1#64)).ant_sz.toNat =
        ((arenaClauseLits vs2.arena rsn.toNat).filter fun l =>
          decide (0 < (vs2.level[l / 2]?.getD 0#32).toNat)).length)
    (hall_mrk3 : (rsn &&& pwBinFlag) = 0#32 →
      ∀ l ∈ arenaClauseLits vs2.arena rsn.toNat, l / 2 ≠ p_bv.toNat / 2 →
        0 < (vs2.level[l / 2]?.getD 0#32).toNat → vs2.mark[l / 2]?.getD 0#8 ≠ 0#8)
    (hres_bd0 : resolved_old.toNat + (idx'.toNat + 1) ≤ h2.trail_end.toNat)
    (hinit : resolved_old = 0#64 → DedInitConfl h0 (h2.set_res_sz (h2.res_sz - 1#64)) vs0 vs2)
    (hm2 : (DedFocusMem hp h0 h2 ext2 vs2 ⋆ R) m2) :
    wp Γ Q X (dedRsnAfterExpr hp p_bv rsn (resolved_old + 1#64) init_res_sz Js) m2 := by
  let h3 := h2.set_res_sz (h2.res_sz - 1#64)
  have hres_bd3_nat : resolved_old.toNat + 1 + idx'.toNat ≤ h3.trail_end.toNat := by
    have h1 : resolved_old.toNat + (1 + idx'.toNat) ≤ h2.trail_end.toNat :=
      Nat.add_comm idx'.toNat 1 ▸ hres_bd0
    rw [Nat.add_assoc]; exact h1
  have hres_add1 : (resolved_old + 1#64).toNat = resolved_old.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ idx'.toNat)
      (Nat.le_trans hres_bd3_nat (Nat.le_trans hs3.len.trail_end_le hs3.len.cur_vars_le)))
      (Nat.lt_trans hs3.len.max_vars_lt (by decide)))
  have hres_nz1 : resolved_old + 1#64 ≠ 0#64 := fun h => by
    have h1 := congrArg BitVec.toNat h; rw [hres_add1] at h1
    exact Nat.succ_ne_zero _ h1
  have hres_bd3 : (resolved_old + 1#64).toNat + idx'.toNat ≤ h3.trail_end.toNat :=
    hres_add1.symm ▸ hres_bd3_nat
  have hm2_hdr := dedFocus_to_hdr hm2
  refine ded_ld_hdr (by decide) (FullHdr.slice_tmp_cnt h2) hm2_hdr <|
    ded_ld_hdr (by decide) (FullHdr.slice_res_sz h2) hm2_hdr <|
    wp_join_group (ts := [i64])
      (fun p m' => p.1 = h3.res_sz ∧ (DedFocusMem hp h0 h3 ext2 vs2 ⋆ R) m')
      ?_ fun _ hJ1 => ded_jnz64_ugt
        (fun _ => head_wp_sub rfl rfl <| ded_st_hdr (by decide) (FullHdr.slice_res_sz h2)
          (FullHdr.set_res_sz_toBytes h2 (h2.res_sz - 1#64)) hm2_hdr fun m3 hm3 =>
          head_wp_jump rfl rfl (hJ1 _ m3 ⟨rfl, dedFocus_of_hdr hm3⟩))
        (fun hle => absurd hpos_res hle)
  intro _ xs m3 ⟨hrsz_eq, hm3⟩; rw [Blocks.get_here]
  have hm3_hdr := dedFocus_to_hdr hm3
  have hst3 : DedLpInv F0 F_cur cut hp h0 hb ext0 vs0 R h2.tmp_cnt idx' (resolved_old + 1#64) m3 :=
    ⟨st_cut, h3, ext2, vs2, rfl, hst_cut, hs3, Nat.le_of_lt hidx'_te, hres_bd3,
      fun h => absurd h hres_nz1, fun h => absurd h hres_nz1, hm3⟩
  refine ded_ld_hdr (by decide) (FullHdr.slice_ant_sz h3) hm3_hdr <|
    wp_join0 (DedLpInv F0 F_cur cut hp h0 hb ext0 vs0 R h2.tmp_cnt idx' (resolved_old + 1#64))
      (fun _ m'' h_ => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs _ m'' h_))
      fun _ hJc => ded_jnz64_uge (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJc m3 hst3))
  refine ded_jnz64_ult (fun hlt_ant0 => ?_) (fun _ => head_wp_jump rfl rfl (hJc m3 hst3))
  have hlt_ant : h3.res_sz < h3.ant_sz := hrsz_eq ▸ hlt_ant0
  refine head_wp_and rfl rfl <| ded_jnz32_eq (fun hnb' => ?_)
    (fun _ => head_wp_jump rfl rfl (hJc m3 hst3))
  obtain ⟨hcref, hng, hant_eq⟩ := hrsn_ar hnb'
  refine ded_ld_hdr (by decide) (FullHdr.slice_confl_type h3) hm3_hdr <|
    ded_ld_hdr (by decide) (FullHdr.slice_confl_ref h3) hm3_hdr <|
    wp_join0 (DedLpInv F0 F_cur cut hp h0 hb ext0 vs0 R h2.tmp_cnt idx' (resolved_old + 1#64))
      (fun _ m'' h_ => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJc m'' h_))
      fun _ hJo => ded_otfs_branch_wp (h2 := h2) (h3 := h3) hClr hLarge hBin hSub hw0 hcur_pos
        hconfl0 hQ hJo hst_cut hidx'_cut hidx'_te rfl hres_add1 hres_nz1 hres_bd3 hs3 hp_get3
        hrsn_get3 hlvl_get3 hnb' hcref hng (hall_mrk3 hnb') hant_eq hlt_ant hinit hm3

private theorem ded_lp_rsn_wp {Γ : Env} (hRsn : Γ.Has "kissat_analyze_reason" analyzeReasonSpec)
    (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec)
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 F_cur cut cut_cur} {hp : Val i64} {h0 hb h : FullHdr} {ext0 ext} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m_hl : Mem 64}
    {idx idx' resolved : BitVec 64} {p_bv rsn : BitVec 32} {Js : Cont [i64, i32, i64]}
    (hw0 : DeduceCutInvW F0 F_cur cut hp h0 ext0 vs0) (hcur_pos : 0 < h0.cur_level.toNat)
    (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0) (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (hJs : ∀ (xs : Tup Val [i64, i32, i64]) (m : Mem 64),
      DedLpInv F0 F_cur cut hp h0 hb ext0 vs0 R xs.1 idx' xs.2.2.1 m → Js xs m)
    (hcut_le : cut_cur ≤ cut) (hs : DedStateInv F0 F_cur cut_cur idx.toNat hp h0 h ext0 ext vs0 vs)
    (hidx_le : idx.toNat ≤ h.trail_end.toNat)
    (hres_bd : resolved.toNat + idx.toNat ≤ h.trail_end.toNat)
    (hct0 : resolved = 0#64 → DedInitConfl h0 h vs0 vs)
    (hidx_pos : 0 < idx.toNat) (htc_pos : 0#64 < h.tmp_cnt)
    (hidx'_toNat : idx'.toNat = idx.toNat - 1) (hidx'_te : idx'.toNat < h.trail_end.toNat)
    (hp_bv : p_bv = vs.trail[idx'.toNat]?.getD 0#32)
    (hrsn_bv : rsn = vs.reason[(p_bv >>> 1#32).toNat]?.getD 0xFFFFFFFF#32)
    (hm_p : vs.mark[p_bv.toNat / 2]?.getD 0#8 ≠ 0#8)
    (hl_p : (vs.level[p_bv.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hm_hl : (DedFocusMem hp h0 ((h.set_tmp_cnt (h.tmp_cnt - 1#64)).set_ant_sz 0#64)
      ext vs ⋆ R) m_hl) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_analyze_reason"
        (.var hp, .var rsn, .var (p_bv >>> 1#32), ()) fun ok2 => .jnz (.var ok2.1)
          (dedRsnAfterExpr hp p_bv rsn (resolved + 1#64) hb.res_sz Js) (dedReset hp 0#64))
      m_hl := by
  let hl := (h.set_tmp_cnt (h.tmp_cnt - 1#64)).set_ant_sz 0#64
  have hp_nat : (vs.trail[idx'.toNat]?.getD 0#32).toNat = p_bv.toNat :=
    congrArg BitVec.toNat hp_bv.symm
  have hrsn_eq : vs.reason[p_bv.toNat / 2]?.getD 0xFFFFFFFF#32 = rsn := by
    rw [← bv32_lshr1_toNat]; exact hrsn_bv.symm
  have hidx'_lt : idx'.toNat < idx.toNat := hidx'_toNat ▸ Nat.sub_lt hidx_pos Nat.one_pos
  have hidx_cut := hs.cmcut idx'.toNat hidx'_lt (by rw [hp_nat]; exact hm_p)
    (by rw [hp_nat]; exact hl_p)
  have hok_l : AnalyzeRsnOk hl vs := ded_analyzeRsnOk { hs.len with } hs.tl_cv
  have hw_l : DeduceCutCoreInvW F0 F_cur cut_cur hl vs :=
    deduceCutCoreInvW_with_hdr hs.hw rfl rfl rfl rfl rfl rfl rfl
  have htc_lt : hl.tmp_cnt.toNat + hl.cur_vars.toNat + 1 < 2 ^ 64 := by
    have hle_te : h.tmp_cnt.toNat ≤ h.trail_end.toNat := by
      rw [hs.tc_eq]; unfold dedCurTrailIdxs
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact hidx_le)
    have hl_tc_le : hl.tmp_cnt.toNat ≤ h.tmp_cnt.toNat :=
      Common.bv64_sub1_toNat (BitVec.lt_def.mp htc_pos) ▸ Nat.sub_le _ 1
    have h1 : hl.tmp_cnt.toNat ≤ h.max_vars.toNat :=
      Nat.le_trans hl_tc_le (Nat.le_trans hle_te (Nat.le_trans hs.len.trail_end_le
        hs.len.cur_vars_le))
    have h2 : hl.cur_vars.toNat ≤ h.max_vars.toNat := hs.len.cur_vars_le
    exact Nat.lt_trans (Nat.succ_lt_succ (Nat.add_lt_add (Nat.lt_of_le_of_lt h1 hs.len.max_vars_lt)
      (Nat.lt_of_le_of_lt h2 hs.len.max_vars_lt))) (by decide)
  have href_l : rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 →
      rsn.toNat ∈ arenaClauseRefs hl vs.arena := fun hne hnb => by
    have hi := hs.hw.reason_inv_cut idx'.toNat hidx_cut (by rw [hp_nat, hrsn_eq]; exact hne)
    rw [hp_nat, hrsn_eq, ite_eq_right (fun h => h hnb)] at hi; exact hi.1
  have hstat_l : DedStaticEq h0 hl vs0 vs :=
    hs.stat.trans ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
  refine wp_call_of_spec _ _ (ded_rsn_call_wp hRsn (rsn := rsn) (skip_var := p_bv >>> 1#32)
    hs.m6 hok_l hw_l hs.cov htc_lt href_l hstat_l.hdr.cfg hm_hl
    fun ok2 mrk2 tmp2 mclr2 ar2 ws2 tc2 tl2 mcl2 ant2 res2 ext2 m2 hm6_2 hext2 hok2 hw2 hcov2
      htl2_ge htl2_cv htc2_ge hrefs2 hcl2 hmp2 htp2 hnm2 hnt2 hnd2 hcnt2 hres2 hok2_lits hm2 => ?_)
  dsimp only [Arg.val] at hm2
  refine wp_jnz_bool ok2 rfl (fun hok2_t => ?_) (fun _ => ded_clear_ret0_wp hClr hQ hm6_2
    (hs.ext_rel.trans hext2) (ded_lengthsOk_analyzeRsn ({ hs.len with } : DeduceLengthsOk hl vs)
      hok2) hw2 hcov2 (dedStaticEq_of_anaRsn hstat_l (deduceHdrFrame_of_anaLitHdr _ _ _ _ _ _)
        hrefs2) hm2)
  let h2 := anaLitHdr hl mcl2 tc2 tl2 ant2 res2
  let vs2 : ArrVals :=
    { vs with mark := mrk2, tmp_lits := tmp2, min_clr := mclr2, arena := ar2, work_stk1 := ws2 }
  have hst_eq : idx.toNat = idx'.toNat + 1 := ded_succ_eq_of_sub1 hidx_pos hidx'_toNat
  obtain ⟨hidx'_cut_s, hpos_res, hs3, hrsn_ar, hall_mrk⟩ :=
    ded_loop_rsn_sem (h1 := h) (vs1 := vs) (by rwa [hst_eq] at hs) hidx'_te hp_nat
      hm_p hl_p hrsn_eq rfl rfl rfl hm6_2 hext2 hok2 hw2 hcov2 htl2_ge htl2_cv htc2_ge hrefs2
      hcl2 hmp2 htp2 hnm2 hnt2 hnd2 hcnt2 hres2
      (hok2_lits hok2_t).1 (hok2_lits hok2_t).2.1 (hok2_lits hok2_t).2.2
  have hall_mrk' : (rsn &&& pwBinFlag) = 0#32 → ∀ l ∈ arenaClauseLits vs2.arena rsn.toNat,
      l / 2 ≠ p_bv.toNat / 2 → 0 < (vs2.level[l / 2]?.getD 0#32).toNat →
      vs2.mark[l / 2]?.getD 0#8 ≠ 0#8 := fun hnb l hl_ => by
    have hne := (hok2_lits hok2_t).1
    have hmem_rsn : l ∈ rsnLits vs.arena rsn := by unfold rsnLits; rw [ite_eq_right hne,
      ite_eq_right (fun h => h hnb), ← (hcl2 rsn.toNat (href_l hne hnb)).2.2]; exact hl_
    exact hall_mrk l hmem_rsn
  have hres_bd_l : resolved.toNat + (idx'.toNat + 1) ≤ h2.trail_end.toNat := hst_eq ▸ hres_bd
  have hinit_l : resolved = 0#64 → DedInitConfl h0 (h2.set_res_sz (h2.res_sz - 1#64)) vs0 vs2 :=
    fun hr0 => by
      obtain ⟨hc1, hc2, hc3, hc4⟩ := hct0 hr0
      refine ⟨hc1, hc2, ?_, fun hct2 => ?_⟩
      · change arenaClauseRefs h2 vs2.arena = _; rw [hrefs2]; exact hc3
      · have hmem0 : h0.confl_ref.toNat ∈ arenaClauseRefs h0 vs0.arena :=
          (hconfl0.1.resolve_left (fun h => by
            have h1 := h.1; rw [hct2] at h1; exact absurd h1 (by decide))).2.1
        have hmem_hl : h0.confl_ref.toNat ∈ arenaClauseRefs hl vs.arena := by
          change h0.confl_ref.toNat ∈ arenaClauseRefs h vs.arena; rw [hc3]; exact hmem0
        change arenaClauseGarb ar2 h0.confl_ref.toNat = false
        rw [(hcl2 h0.confl_ref.toNat hmem_hl).2.1]; exact hc4 hct2
  exact ded_rsn_after_wp hClr hLarge hBin hSub (h2 := h2) (p_bv := p_bv) (rsn := rsn)
    (resolved_old := resolved) (init_res_sz := hb.res_sz) hw0 hcur_pos hconfl0 hQ hJs
    cut_cur hcut_le hidx'_cut_s hidx'_te hpos_res hs3 hp_nat hrsn_eq
    hl_p hrsn_ar hall_mrk' hres_bd_l hinit_l hm2

/-! ## 3. Seed, While Loop, Post-Seed & Main WP Theorem -/

private def dedSeedBody (hp : Val i64) (Js : Cont [.bool]) : Expr Val Cont [i64] :=
  dedAddLoad i64 hp 528#64 fun ld => dedCmp64 .eq (.var ld) (.imm 1#64) fun p => .jnz (.var p)
    (.group (fun _ => Blocks.cons (fun (p : Tup Val [.bool]) => .jump Js (.var p.1, ()))
      Blocks.nil) fun J1 => dedAddLoad i64 hp 536#64 fun ld => dedTrunc32 ld fun p =>
        .call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_analyze_literal"
          (.var hp, .var p, .imm 0xFFFFFFFF#32, ()) fun p => .jnz (.var p.1)
          (dedAddLoad i64 hp 544#64 fun ld => dedTrunc32 ld fun p =>
            .call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_analyze_literal"
              (.var hp, .var p, .imm 0xFFFFFFFF#32, ()) fun p =>
              .jnz (.var p.1) (.jump J1.1 (.imm true, ())) (.jump J1.1 (.imm false, ())))
          (.jump J1.1 (.imm false, ())))
    (.group (fun _ => Blocks.cons (fun (p : Tup Val [.bool]) => .jump Js (.var p.1, ()))
      Blocks.nil) fun J2 => dedAddLoad i64 hp 176#64 fun ld => dedOp64 (.add i64) (.var ld)
        (.imm 3#64) fun p => dedAddLoad i64 hp 48#64 fun ld => dedCmp64 .ule (.var p) (.var ld)
        fun p => .jnz (.var p) (dedAddLoad i64 hp 176#64 fun ld => dedTrunc32 ld fun p =>
          .call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_analyze_reason"
            (.var hp, .var p, .imm 0xFFFFFFFF#32, ()) fun p => .jump J2.1 (.var p.1, ()))
          (.jump J2.1 (.imm false, ())))

private theorem ded_seed_wp {Γ : Env} (hLit : Γ.Has "kissat_analyze_literal" analyzeLiteralSpec)
    (hRsn : Γ.Has "kissat_analyze_reason" analyzeReasonSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 : FullHdr} {ext0} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m_init : Mem 64} {Jseed : Cont [.bool]}
    (hw0 : DeduceCutInvW F0 F_cur cut hp h0 ext0 vs0) (hlp0 : SparseWatchLargePairs0 h0 vs0)
    (hcur_pos : 0 < h0.cur_level.toNat)
    (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0)
    (hm_init : (Eq (dedInitAna h0 |>.toBytes.At hp) ⋆ DedHdrTail hp h0 ext0 vs0 R) m_init)
    (hJseed : ∀ (xs : Tup Val [.bool]) (m' : Mem 64),
      DedSeedPost F0 F_cur cut hp h0 ext0 vs0 R xs.1 m' → Jseed xs m') :
    wp Γ Q X (dedSeedBody hp Jseed) m_init := by
  let ha := dedInitAna h0
  have h1_cv : 1 ≤ h0.cur_vars.toNat :=
    Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hcur_pos
      (Nat.le_trans hw0.core.cur_level_le hw0.lengths.trail_end_le))
  have h1_mv := Nat.le_trans h1_cv hw0.lengths.cur_vars_le
  have hlena : DeduceLengthsOk ha vs0 :=
    { hw0.lengths with tmp_len_le := h1_mv, min_clr_len_le := Nat.zero_le _ }
  have hwa : DeduceCutCoreInvW F0 F_cur cut ha vs0 :=
    deduceCutCoreInvW_with_hdr hw0.core rfl rfl rfl rfl rfl rfl rfl
  have hcov_a : AnaMarksCov ha vs0.mark vs0.work_stk1 := by
    simp only [AnaMarksCov, ha, dedInitAna, anaLitHdr, FullHdr.set_res_sz, FullHdr.set_ant_sz,
      FullHdr.set_tmp_len, FullHdr.set_tmp_cnt, FullHdr.set_min_clr_len]
    refine ⟨Nat.zero_le _, by simp, fun k hk => absurd hk (Nat.not_lt_zero k),
      fun v hv hnz => absurd (hw0.mrk_zero v hv) hnz⟩
  have hstat_a : DedStaticEq h0 ha vs0 vs0 :=
    ⟨deduceHdrFrame_of_anaLitHdr _ _ _ _ _ _, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
  have hconfl_a : DeduceConflictOkCut F_cur cut ha vs0 := hconfl0
  have htc_a_eq : ha.tmp_cnt.toNat = (dedCurTrailIdxs ha vs0 ha.trail_end.toNat).length := by
    have hnil := dedCurTrailIdxs_nil_of_clear (Nat.le_refl _) hlena.cur_vars_le
      hwa.trail_lits_lt hw0.mrk_zero
    change (0#64 : BitVec 64).toNat = _; rw [hnil]; rfl
  have hlow_a : DedLowerInv ha vs0 :=
    ⟨fun _ hj1 hj2 => absurd hj2 (Nat.not_lt_of_ge hj1),
     fun _ _ hj1 _ hj2 => absurd hj2 (Nat.not_lt_of_ge (Nat.le_trans hj1 (Nat.le_of_lt ‹_›)))⟩
  have hmcov_a : DedMarksCov ha vs0 := fun v hv hnz =>
    absurd (hw0.mrk_zero v (Nat.lt_of_lt_of_le hv hw0.lengths.cur_vars_le)) hnz
  have hcm_a : DedCurMarksBelow ha vs0 ha.trail_end.toNat cut := fun j hj hnz _ => by
    have hv := hwa.trail_lits_lt j hj; rw [show ha.cur_vars = h0.cur_vars from rfl] at hv
    exact absurd (hw0.mrk_zero _ (Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hv)
      hw0.lengths.cur_vars_le)) hnz
  have htc_a_rsn : ha.tmp_cnt.toNat + ha.cur_vars.toNat + 1 < 2 ^ 64 := by
    change 0 + h0.cur_vars.toNat + 1 < 2 ^ 64
    rw [Nat.zero_add]
    exact Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt hlena.cur_vars_le hlena.max_vars_lt))
      (by decide)
  have hcl_lt32 : ha.cur_level.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans
    hw0.core.cur_level_le (Nat.le_trans hw0.lengths.trail_end_le hw0.lengths.cur_vars_le))
    (Nat.lt_trans hlena.max_vars_lt (by decide))
  have hana_a : AnaLitOk ha vs0 :=
    ⟨hlena.toResetAna, h1_cv, hcl_lt32, hlena.level_len, hlena.tmp_lits_len⟩
  have hm_a : (DedFocusMem hp h0 ha ext0 vs0 ⋆ R) m_init := dedFocus_of_hdr hm_init
  refine ded_ld_hdr (by decide) (FullHdr.slice_confl_type ha) hm_init <|
    ded_jnz64_eq (fun hct0 => ?_) fun hnbin0 => ?_
  · refine wp_join_group (ts := [.bool])
      (fun p => DedSeedPost F0 F_cur cut hp h0 ext0 vs0 R p.1)
      (fun _ xs m1 h => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJseed xs m1 h))
      fun _ hJ1 => ded_ld_hdr (by decide) (FullHdr.slice_confl_lit0 ha) hm_init <|
        head_wp_trunc rfl (by decide) <| ded_seed_bin_wp hLit hw0.m6 hlena hwa hlp0 hcov_a
          hstat_a hconfl_a htc_a_eq hlow_a hmcov_a hcm_a hana_a hct0 hm_a hJ1
  · have hnbin : ha.confl_type ≠ 1#64 := hnbin0
    obtain ⟨_, hbd, _, _, _, href32, _⟩ := ded_seed_rsn_pre hlena hwa hconfl_a hnbin
    refine wp_join_group (ts := [.bool])
      (fun p => DedSeedPost F0 F_cur cut hp h0 ext0 vs0 R p.1)
      (fun _ xs m1 h => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJseed xs m1 h))
      fun _ hJ2 => ded_ld_hdr (by decide) (FullHdr.slice_confl_ref ha) hm_init <|
        head_wp_add rfl rfl <| ded_ld_hdr (by decide) (FullHdr.slice_arena_len ha) hm_init <|
        ded_jnz64_ule (fun _ => ?_) fun hno => by
          have h1_cf : (h0.confl_ref + 3#64).toNat = h0.confl_ref.toNat + 3 :=
            bv64_add3_toNat (Nat.lt_of_le_of_lt (Nat.le_trans hbd hw0.lengths.arena_len_le)
              (Nat.lt_trans hw0.lengths.arena_cap_lt (by decide)))
          exact absurd (BitVec.le_def.mpr (h1_cf.symm ▸ hbd)) hno
    have hok_a : AnalyzeRsnOk ha vs0 := ded_analyzeRsnOk hlena h1_cv
    refine ded_ld_hdr (by decide) (FullHdr.slice_confl_ref ha) hm_init <|
      head_wp_trunc rfl (by decide) <| wp_call_of_spec _ _
        (ded_rsn_call_wp hRsn (rsn := h0.confl_ref.setWidth 32) (skip_var := 0xFFFFFFFF#32)
          hw0.m6 hok_a hwa hcov_a htc_a_rsn (fun _ _ => href32) hstat_a.hdr.cfg hm_a
          fun ok2 mrk2 tmp2 mclr2 ar2 ws2 tc2 tl2 mcl2 ant2 res2 ext2 m2 hm6_2 hext2 hok2
            hw2 hcov2 htl2_ge htl2_cv _ hrefs2 hcl2 hmp2 htp2 hnm2 hnt2 hnd2 hcnt2 hres2
            hok2_lits hm2 => ?_)
    let hb2 := anaLitHdr ha mcl2 tc2 tl2 ant2 res2
    let vsb2 := { vs0 with mark := mrk2, tmp_lits := tmp2, min_clr := mclr2,
                           arena := ar2, work_stk1 := ws2 }
    have hlen2 := ded_lengthsOk_analyzeRsn hlena hok2
    have hstat2 : DedStaticEq h0 hb2 vs0 vsb2 :=
      dedStaticEq_of_anaRsn hstat_a (deduceHdrFrame_of_anaLitHdr _ _ _ _ _ _) hrefs2
    exact head_wp_jump rfl rfl <| hJ2 (ok2, ()) m2 ⟨hb2, ext2, vsb2, hm6_2, hext2, hlen2, hw2,
      hcov2, hstat2, ⟨rfl, rfl, hrefs2, fun hct2 => by
        have hc2 := hconfl0.1.resolve_left (fun h => by
          have h1 := h.1; rw [hct2] at h1; exact absurd h1 (by decide))
        change arenaClauseGarb ar2 h0.confl_ref.toNat = false
        rw [(hcl2 h0.confl_ref.toNat hc2.2.1).2.1]; exact hc2.2.2.1⟩,
      fun hokt => ded_seed_rsn_sem hw0.lengths hw0.core hlp0 hcur_pos hw0.mrk_zero hconfl0 rfl rfl
        rfl hm6_2 hext2 hok2 hw2 hcov2 htl2_ge htl2_cv hrefs2 hcl2 hmp2 htp2 hnm2 hnt2 hnd2 hcnt2
        hres2 (hok2_lits hokt).2.2 hnbin, hm2⟩

private def dedLpMrkExpr (hp tc_v res_v mrk_p lvl_p rsn_p : Val i64) (ld10 cl_v : Val i32)
    (init_res_sz p22 : Val i64) (v32 : Val i32) (B : Cont [i64, i64, i32, i64])
    (Js : Cont [i64, i32, i64]) : Expr Val Cont [i64] :=
  dedZext64 v32 fun p28 => dedOp64 (.add i64) (.var mrk_p) (.var p28) fun p29 =>
    .load (t := i8) (.var p29) fun ld11 =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p30 =>
        .let_ (Op.mk (.zext 8 32) (.var ld11, ())) fun p31 =>
          .let_ (Op.mk (.zext 8 32) (.var p30.1, ())) fun p32 =>
            dedCmp32 .ne (.var p31.1) (.var p32.1) fun p33 =>
              .jnz (.var p33) (dedZext64 v32 fun p34 => dedArr32Load lvl_p p34 fun ld12 =>
                dedCmp32 .eq (.var ld12) (.var cl_v) fun p37 => .jnz (.var p37)
                  (dedOp64 (.sub i64) (.var tc_v) (.imm 1#64) fun p38 =>
                    dedAddStore i64 (.var p38) hp 184#64
                      (dedCmp64 .eq (.var p38) (.imm 0#64) fun p40 => .jnz (.var p40)
                        (.let_ (Op.mk (.xor i32) (.var ld10, .imm 1#32, ())) fun px =>
                          .jump B (.var p38, .var p22, .var px.1, .var res_v, ()))
                        (dedZext64 v32 fun p41 => dedArr32Load rsn_p p41 fun ld13 =>
                          dedAddStore i64 (.imm 0#64) hp 1136#64
                            (dedOp64 (.add i64) (.var res_v) (.imm 1#64) fun p45 =>
                              .call (as := [i64, i32, i32]) (bs := [.bool])
                                "kissat_analyze_reason" (.var hp, .var ld13, .var v32, ())
                                fun p46 => .jnz (.var p46.1)
                                  (dedRsnAfterExpr hp ld10 ld13 p45 init_res_sz Js)
                                  (dedReset hp 0#64)))))
                  (.jump Js (.var tc_v, .imm 0xFFFFFFFF#32, .var res_v, ())))
                (.jump Js (.var tc_v, .imm 0xFFFFFFFF#32, .var res_v, ()))

private def dedLpIterExpr (hp tc_v idx_v res_v cv_v trl_p mrk_p lvl_p rsn_p : Val i64)
    (cl_v : Val i32) (init_res_sz : Val i64)
    (B : Cont [i64, i64, i32, i64]) (L : Cont [i64, i64, i64]) : Expr Val Cont [i64] :=
  dedCmp64 .ugt (.var tc_v) (.imm 0#64) fun p => .jnz (.var p)
    (dedCmp64 .eq (.var idx_v) (.imm 0#64) fun p => .jnz (.var p) (dedReset hp 0#64)
      (dedOp64 (.sub i64) (.var idx_v) (.imm 1#64) fun p22 =>
        dedArr32Load trl_p p22 fun ld10 =>
          .let_ (Op.mk (.lshr i32) (.var ld10, .imm 1#32, ()))
            fun p25 => dedZext64 p25.1 fun p26 => dedCmp64 .uge (.var p26) (.var cv_v) fun p27 =>
              .jnz (.var p27) (dedReset hp 0#64)
                (.group (fun _ => Blocks.cons (fun (p28 : Tup Val [i64, i32, i64]) =>
                  .jump L (.var p28.1, .var p22, .var p28.2.2.1, ())) Blocks.nil) fun Js =>
                  dedLpMrkExpr hp tc_v res_v mrk_p lvl_p rsn_p ld10 cl_v init_res_sz p22
                    p25.1 B Js.1)))
    (.jump B (.var tc_v, .var idx_v, .imm 0xFFFFFFFF#32, .var res_v, ()))

private theorem ded_lp_lvl_eq {lvl : List (BitVec 32)} {p_bv : BitVec 32} {cl cb : BitVec 64}
    (hlt : (p_bv >>> 1#32).toNat < lvl.length) (hcl_lt32 : cl.toNat < 2 ^ 32) (hcl_eq : cb = cl)
    (hl : lvl[(p_bv >>> 1#32).toNat] = BitVec.setWidth 32 cb) :
    (lvl[p_bv.toNat / 2]?.getD 0#32).toNat = cl.toNat := by
  have hl_eq : lvl[p_bv.toNat / 2]?.getD 0#32 = BitVec.setWidth 32 cb := by
    rw [← bv32_lshr1_toNat, List.getElem?_eq_getElem hlt, Option.getD_some]; exact hl
  rw [hl_eq, hcl_eq, bv64_setWidth32_toNat hcl_lt32]

private theorem ded_lp_iter_wp {Γ : Env} (hRsn : Γ.Has "kissat_analyze_reason" analyzeReasonSpec)
    (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec)
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 hb : FullHdr} {ext0} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m' : Mem 64} {tc idx resolved : BitVec 64}
    (B : Cont [i64, i64, i32, i64]) (L : Cont [i64, i64, i64])
    (hw0 : DeduceCutInvW F0 F_cur cut hp h0 ext0 vs0) (hcur_pos : 0 < h0.cur_level.toNat)
    (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0) (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (htrl_ptr : hb.trail = h0.trail) (hmrk_ptr : hb.mark = h0.mark)
    (hlvl_ptr : hb.level = h0.level) (hrsn_ptr : hb.reason = h0.reason)
    (hcl_b : hb.cur_level = h0.cur_level)
    (hB : ∀ tc' idx' uip' res' m'', DedBrkInv F0 F_cur hp h0 ext0 vs0 R uip' m'' →
      B (tc', idx', uip', res', ()) m'')
    (hL : ∀ tc' idx' res' m'', idx'.toNat < idx.toNat →
      DedLpInv F0 F_cur cut hp h0 hb ext0 vs0 R tc' idx' res' m'' → L (tc', idx', res', ()) m'')
    (hlp : DedLpInv F0 F_cur cut hp h0 hb ext0 vs0 R tc idx resolved m') :
    wp Γ Q X (dedLpIterExpr hp tc idx resolved hb.cur_vars hb.trail
      hb.mark hb.level hb.reason (BitVec.setWidth 32 hb.cur_level) hb.res_sz B L) m' := by
  rcases hlp with ⟨cut_cur, h, ext, vs, htc_eq, hcut_le, hs, hidx_le, hres_bd, hrsz0, hct0, hm_st⟩
  subst htc_eq
  have hcl_eq : hb.cur_level = h.cur_level :=
    hcl_b.trans (congrArg DeduceStaticHdr.cur_level hs.stat.hdr.static).symm
  have hm_lp := dedFocus_to_lparr hm_st
  rw [← htrl_ptr, ← hmrk_ptr, ← hlvl_ptr, ← hrsn_ptr] at hm_lp
  have hidx_max : idx.toNat ≤ vs.trail.length := by
    rw [hs.len.trail_len]; exact Nat.le_trans hidx_le (Nat.le_trans hs.len.trail_end_le
      hs.len.cur_vars_le)
  refine ded_jnz64_ugt (fun htc_pos => ?_) fun _ => head_wp_jump rfl rfl <|
    hB h.tmp_cnt idx 0xFFFFFFFF#32 resolved m'
      ⟨cut_cur, h, ext, vs, hs.m6, hs.ext_rel, hs.len, hs.hw, hs.cov, hs.stat, hs.tl_ge, hs.tl_cv,
        hs.low, Or.inl rfl, hm_st⟩
  refine ded_jnz64_eq (fun _ => ded_clear_ret0_wp hClr hQ hs.m6 hs.ext_rel hs.len hs.hw hs.cov
    hs.stat hm_st) fun hidx_nz => ?_
  have hidx_pos : 0 < idx.toNat := Nat.pos_of_ne_zero (fun h => hidx_nz (BitVec.eq_of_toNat_eq h))
  let idx' := idx - 1#64
  have hidx'_toNat : idx'.toNat = idx.toNat - 1 := Common.bv64_sub1_toNat hidx_pos
  have hidx'_lt : idx'.toNat < idx.toNat := hidx'_toNat ▸ Nat.sub_lt hidx_pos Nat.one_pos
  have hidx'_te : idx'.toNat < h.trail_end.toNat := Nat.lt_of_lt_of_le hidx'_lt hidx_le
  have hidx'_trl : idx'.toNat < vs.trail.length := Nat.lt_of_lt_of_le hidx'_lt hidx_max
  let p_bv := vs.trail[idx'.toNat]'hidx'_trl
  have hp_bv : p_bv = vs.trail[idx'.toNat]?.getD 0#32 := by
    rw [List.getElem?_eq_getElem hidx'_trl, Option.getD_some]
  have hp_nat : (vs.trail[idx'.toNat]?.getD 0#32).toNat = p_bv.toNat :=
    congrArg BitVec.toNat hp_bv.symm
  have hpv_lt_cv : (p_bv >>> 1#32).toNat < h.cur_vars.toNat := by
    have hlt := hs.hw.trail_lits_lt idx'.toNat hidx'_te; rw [hp_nat] at hlt
    rw [bv32_lshr1_toNat]; exact Nat.div_lt_of_lt_mul hlt
  have hmrk_lt : (p_bv >>> 1#32).toNat < vs.mark.length :=
    hs.len.mark_len.symm ▸ Nat.lt_of_lt_of_le hpv_lt_cv hs.len.cur_vars_le
  have hlvl_lt : (p_bv >>> 1#32).toNat < vs.level.length :=
    hs.len.level_len.symm ▸ Nat.lt_of_lt_of_le hpv_lt_cv hs.len.cur_vars_le
  have hrsn_lt : (p_bv >>> 1#32).toNat < vs.reason.length :=
    hs.len.reason_len.symm ▸ Nat.lt_of_lt_of_le hpv_lt_cv hs.len.cur_vars_le
  have hcl_lt32 : h.cur_level.toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hs.hw.cur_level_le
      (Nat.le_trans hs.len.trail_end_le hs.len.cur_vars_le)) hs.len.max_vars_lt) (by decide)
  have hskip : ∀ hnot : ¬ (vs.mark[(vs.trail[idx'.toNat]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 ∧
      (vs.level[(vs.trail[idx'.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        h.cur_level.toNat),
      DedLpInv F0 F_cur cut hp h0 hb ext0 vs0 R h.tmp_cnt idx' resolved m' := fun hnot => by
    have hst_eq : idx'.toNat + 1 = idx.toNat := (ded_succ_eq_of_sub1 hidx_pos hidx'_toNat).symm
    exact ⟨cut_cur, h, ext, vs, rfl, hcut_le,
      dedStateInv_skip (by rwa [hst_eq]) rfl hnot, Nat.le_of_lt hidx'_te,
      Nat.le_trans (Nat.add_le_add_left (hidx'_toNat ▸ Nat.sub_le _ 1) _) hres_bd,
      hrsz0, hct0, hm_st⟩
  refine head_wp_sub rfl rfl <| ded_ld32_64 hidx'_trl (sep_f4 hm_lp) <|
    head_wp_lshr_imm (c := 1) rfl rfl <| head_wp_zext rfl (by decide) <|
    ded_jnz64_uge (fun _ => ded_clear_ret0_wp hClr hQ hs.m6 hs.ext_rel hs.len hs.hw hs.cov
      hs.stat hm_st) fun _ => ?_
  refine wp_join_group (ts := [i64, i32, i64])
    (fun xs m'' => DedLpInv F0 F_cur cut hp h0 hb ext0 vs0 R xs.1 idx' xs.2.2.1 m'')
    (fun _ xs m'' hinv => by
      rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hL xs.1 idx' xs.2.2.1 m'' hidx'_lt hinv))
    fun _ hJs => ?_
  refine ded_ld8 hmrk_lt (sep_f1 hm_lp) <| head_wp_trunc rfl (by decide) <|
    head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    ded_jnz32_ne (fun hmrk_ne => ?_) fun hmrk_0 => head_wp_jump rfl rfl <| hJs _ m' <| hskip
      fun ⟨hmz, _⟩ => by
        rw [hp_nat, ← bv32_lshr1_toNat, List.getElem?_eq_getElem hmrk_lt, Option.getD_some] at hmz
        exact hmz ((bv8_zext32_zero_iff _).mp hmrk_0)
  have hm_p : vs.mark[p_bv.toNat / 2]?.getD 0#8 ≠ 0#8 := fun h0 => by
    rw [← bv32_lshr1_toNat, List.getElem?_eq_getElem hmrk_lt, Option.getD_some] at h0
    exact hmrk_ne ((bv8_zext32_zero_iff _).mpr h0)
  refine ded_ld32_32 hlvl_lt (sep_f2 hm_lp) <| ded_jnz32_eq (fun hl_eq => ?_) fun hne => by
    dsimp only [Arg.val, Prod.fst] at hne
    exact head_wp_jump rfl rfl <| hJs _ m' <| hskip fun ⟨_, hlv⟩ => by
      rw [hp_nat, ← bv32_lshr1_toNat, List.getElem?_eq_getElem hlvl_lt, Option.getD_some] at hlv
      exact hne (BitVec.eq_of_toNat_eq (hlv.trans (by rw [hcl_eq, bv64_setWidth32_toNat hcl_lt32])))
  dsimp only [Arg.val, Prod.fst] at hl_eq
  have hl_p := ded_lp_lvl_eq hlvl_lt hcl_lt32 hcl_eq hl_eq
  let h_tc := h.set_tmp_cnt (h.tmp_cnt - 1#64)
  refine head_wp_sub rfl rfl <| ded_st_hdr (by decide) (FullHdr.slice_tmp_cnt h)
    (FullHdr.set_tmp_cnt_toBytes h (h.tmp_cnt - 1#64)) hm_lp fun m_tc hm_tc =>
    ded_jnz64_eq (fun htc0 => head_wp_xor rfl rfl <| head_wp_jump rfl rfl <|
      hB (h.tmp_cnt - 1#64) idx' (p_bv ^^^ 1#32) resolved m_tc
        (ded_uip_brk_inv hs hidx_pos hidx'_toNat hidx'_te hp_nat hm_p hl_p htc0
          (dedFocus_of_lparr (by rwa [htrl_ptr, hmrk_ptr, hlvl_ptr, hrsn_ptr] at hm_tc))))
      fun _ => ded_ld32_32 hrsn_lt (sep_f3 hm_tc) <| ded_st_hdr (by decide)
        (FullHdr.slice_ant_sz h_tc) (FullHdr.set_ant_sz_toBytes h_tc 0#64) hm_tc fun m_hl hm_hl =>
        head_wp_add rfl rfl <| ded_lp_rsn_wp hRsn hClr hLarge hBin hSub (p_bv := p_bv)
          (rsn := vs.reason[(p_bv >>> 1#32).toNat]'hrsn_lt) hw0 hcur_pos hconfl0 hQ hJs
          hcut_le hs hidx_le hres_bd hct0 hidx_pos htc_pos hidx'_toNat hidx'_te hp_bv
          (by rw [List.getElem?_eq_getElem hrsn_lt, Option.getD_some]) hm_p hl_p
          (dedFocus_of_lparr (by rwa [htrl_ptr, hmrk_ptr, hlvl_ptr, hrsn_ptr] at hm_hl))

private def dedWhileExpr (hp tc_0 te_0 cv_v trl_p mrk_p lvl_p rsn_p tmp_lits_p : Val i64)
    (cl_v : Val i32) (init_res_sz : Val i64) : Expr Val Cont [i64] :=
  .group (fun _ => Blocks.cons (fun (p_19 : Tup Val [i64, i64, i32, i64]) =>
    dedHafterExpr hp tmp_lits_p p_19.2.2.1) Blocks.nil) fun Js =>
    .group (fun L => Blocks.cons (fun (p_19 : Tup Val [i64, i64, i64]) =>
      dedLpIterExpr hp p_19.1 p_19.2.1 p_19.2.2.1 cv_v trl_p mrk_p lvl_p rsn_p
        cl_v init_res_sz Js.1 L.1) Blocks.nil) fun L =>
      .jump L.1 (.var tc_0, .var te_0, .imm 0#64, ())

private theorem ded_while_wp {Γ : Env} (hRsn : Γ.Has "kissat_analyze_reason" analyzeReasonSpec)
    (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec)
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 hb : FullHdr} {ext0 extb} {vs0 vsb : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m1 : Mem 64}
    (hw0 : DeduceCutInvW F0 F_cur cut hp h0 ext0 vs0) (hcur_pos : 0 < h0.cur_level.toNat)
    (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0) (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (hstat_b : DedStaticEq h0 hb vs0 vsb) (hb_confl : DedInitConfl h0 hb vs0 vsb)
    (hst_b : DedStateInv F0 F_cur cut hb.trail_end.toNat hp h0 hb ext0 extb vs0 vsb)
    (hm_b : (DedFocusMem hp h0 hb extb vsb ⋆ R) m1) :
    wp Γ Q X (dedWhileExpr hp hb.tmp_cnt hb.trail_end hb.cur_vars hb.trail hb.mark
      hb.level hb.reason hb.tmp_lits (BitVec.setWidth 32 hb.cur_level) hb.res_sz) m1 := by
  refine wp_while_break_state
    (β := BitVec 64 × BitVec 64 × BitVec 32 × BitVec 64)
    (α := BitVec 64 × BitVec 64 × BitVec 64)
    (fun b => (b.1, b.2.1, b.2.2.1, b.2.2.2, ()))
    (fun b m' => DedBrkInv F0 F_cur hp h0 ext0 vs0 R b.2.2.1 m')
    (fun s => (s.1, s.2.1, s.2.2, ()))
    (fun s => s.2.1.toNat)
    (fun s m' => DedLpInv F0 F_cur cut hp h0 hb ext0 vs0 R s.1 s.2.1 s.2.2 m') ?_ ?_ ?_
  · intro _ ⟨_, _, uip, _⟩ _ hbrk; rw [Blocks.get_here]
    exact ded_hafter_wp hClr hQ (congrArg FullHdrCfg.tmp_lits hstat_b.hdr.cfg) hbrk
  · intro B L ⟨tc, idx, res⟩ m' hB hL hlp; rw [Blocks.get_here]
    exact ded_lp_iter_wp hRsn hClr hLarge hBin hSub B L hw0 hcur_pos hconfl0 hQ
      (congrArg FullHdrCfg.trail hstat_b.hdr.cfg) (congrArg FullHdrCfg.mark hstat_b.hdr.cfg)
      (congrArg FullHdrCfg.level hstat_b.hdr.cfg) (congrArg FullHdrCfg.reason hstat_b.hdr.cfg)
      (congrArg DeduceStaticHdr.cur_level hstat_b.hdr.static)
      (fun tc' idx' uip' res' m'' h => hB (tc', idx', uip', res') m'' h)
      (fun tc' idx' res' m'' hlt h => hL (tc', idx', res') m'' hlt h) hlp
  · intro _ _ _ hL
    exact head_wp_jump rfl rfl <| hL (hb.tmp_cnt, hb.trail_end, 0#64) m1
      ⟨cut, hb, extb, vsb, rfl, Nat.le_refl _, hst_b, Nat.le_refl _, by simp, fun _ => rfl,
        fun _ => hb_confl, hm_b⟩

private def dedPostSeedExpr (hp : Val i64) (seed_ok : Val .bool) : Expr Val Cont [i64] :=
  dedAddLoad i64 hp 1144#64 fun ld => dedAddLoad i64 hp 184#64 fun ld1 =>
    .group (fun _ => Blocks.cons (fun (_ : Tup Val []) => dedEarlyExitExpr hp seed_ok) Blocks.nil)
      fun Js => .jnz (.var seed_ok)
        (dedCmp64 .eq (.var ld1) (.imm 0#64) fun p9 => .jnz (.var p9) (.jump Js.1 PUnit.unit)
          (dedAddLoad i64 hp 72#64 fun ld2 => dedAddLoad i64 hp 80#64 fun ld3 =>
            dedAddLoad i64 hp 88#64 fun ld4 => dedAddLoad i64 hp 96#64 fun ld5 =>
              dedAddLoad i64 hp 136#64 fun ld6 => dedAddLoad i64 hp 776#64 fun ld7 =>
                dedAddLoad i64 hp 160#64 fun ld8 => dedTrunc32 ld8 fun p17 =>
                  dedAddLoad i64 hp 144#64 fun ld9 =>
                    dedWhileExpr hp ld1 ld9 ld7 ld5 ld2 ld3 ld4 ld6 p17 ld))
        (.jump Js.1 PUnit.unit)

private theorem ded_post_seed_wp {Γ : Env} (hRsn : Γ.Has "kissat_analyze_reason" analyzeReasonSpec)
    (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec)
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 F_cur cut} {hp : Val i64} {h0 : FullHdr} {ext0} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m1 : Mem 64} (hw0 : DeduceCutInvW F0 F_cur cut hp h0 ext0 vs0)
    (hcur_pos : 0 < h0.cur_level.toNat) (hconfl0 : DeduceConflictOkCut F_cur cut h0 vs0)
    (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q) (seed_ok : Bool)
    (hs1 : DedSeedPost F0 F_cur cut hp h0 ext0 vs0 R seed_ok m1) :
    wp Γ Q X (dedPostSeedExpr hp seed_ok) m1 := by
  obtain ⟨hb, extb, vsb, hm6_b, hext_b, hlen_b, hw_b, hcov_b, hstat_b, hb_confl, hst_b, hm_b⟩ := hs1
  have hm_b_hdr := dedFocus_to_hdr hm_b
  refine ded_ld_hdr (by decide) (FullHdr.slice_res_sz hb) hm_b_hdr <|
    ded_ld_hdr (by decide) (FullHdr.slice_tmp_cnt hb) hm_b_hdr <|
    wp_join0 (fun m' =>
        (seed_ok = false ∨ hb.tmp_cnt = 0#64) ∧ (DedFocusMem hp h0 hb extb vsb ⋆ R) m')
      (fun _ m' ⟨hdisj, hm_b'⟩ => by
        rw [Blocks.get_here]
        exact ded_early_exit_wp hClr hQ hm6_b hext_b hlen_b hw_b hcov_b hstat_b seed_ok hst_b
          hdisj hm_b')
      fun _ hJs => head_wp_jnz rfl (fun hs_t => ded_jnz64_eq
        (fun htc0 => head_wp_jump rfl rfl (hJs m1 ⟨Or.inr htc0, hm_b⟩))
        fun _ => ded_ld_hdr (by decide) (FullHdr.slice_mark hb) hm_b_hdr <|
          ded_ld_hdr (by decide) (FullHdr.slice_level hb) hm_b_hdr <|
          ded_ld_hdr (by decide) (FullHdr.slice_reason hb) hm_b_hdr <|
          ded_ld_hdr (by decide) (FullHdr.slice_trail hb) hm_b_hdr <|
          ded_ld_hdr (by decide) (FullHdr.slice_tmp_lits hb) hm_b_hdr <|
          ded_ld_hdr (by decide) (FullHdr.slice_cur_vars hb) hm_b_hdr <|
          ded_ld_hdr (by decide) (FullHdr.slice_cur_level hb) hm_b_hdr <|
          head_wp_trunc rfl (by decide) <|
          ded_ld_hdr (by decide) (FullHdr.slice_trail_end hb) hm_b_hdr <|
          ded_while_wp hRsn hClr hLarge hBin hSub hw0 hcur_pos hconfl0 hQ hstat_b
            hb_confl (hst_b hs_t) hm_b)
        fun hs_f => head_wp_jump rfl rfl (hJs m1 ⟨Or.inl hs_f, hm_b⟩)

public theorem kissat_deduce_first_uip_clause_wp (Γ : Env)
    (hLit : Γ.Has "kissat_analyze_literal" analyzeLiteralSpec)
    (hRsn : Γ.Has "kissat_analyze_reason" analyzeReasonSpec)
    (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec)
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec)
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec) :
    ∀ a m Q X,
      deduceFirstUipSpec a m Q X → Func.wp Γ kissat_deduce_first_uip_clause_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, h0, ext0, vs0, R, hw0, hlp0, hcur_pos, hconfl0, hm0, hQ⟩
  rw [← dedFocusMem_eq_deduceMem (FullHdr.CfgEq.refl h0)] at hm0
  have hm0_hdr := dedFocus_to_hdr hm0
  dsimp only [Func.wp, kissat_deduce_first_uip_clause_body, Prod.fst, Prod.snd]
  let h1 := h0.set_tmp_cnt 0#64
  let h2 := h1.set_tmp_len 1#64
  let h3 := h2.set_min_clr_len 0#64
  let h4 := h3.set_ant_sz 0#64
  have ha_eq : h4.set_res_sz 0#64 = dedInitAna h0 := by cases h0; rfl
  refine ded_st_hdr (by decide) (FullHdr.slice_tmp_cnt h0)
    (FullHdr.set_tmp_cnt_toBytes h0 0#64) hm0_hdr fun _ hm1 =>
    ded_st_hdr (by decide) (FullHdr.slice_tmp_len h1)
      (FullHdr.set_tmp_len_toBytes h1 1#64) hm1 fun _ hm2 =>
    ded_st_hdr (by decide) (FullHdr.slice_min_clr_len h2)
      (FullHdr.set_min_clr_len_toBytes h2 0#64) hm2 fun _ hm3 =>
    ded_st_hdr (by decide) (FullHdr.slice_ant_sz h3)
      (FullHdr.set_ant_sz_toBytes h3 0#64) hm3 fun _ hm4 =>
    ded_st_hdr (by decide) (FullHdr.slice_res_sz h4)
      (FullHdr.set_res_sz_toBytes h4 0#64) hm4 fun m_init hm_init => ?_
  rw [ha_eq] at hm_init
  exact wp_join_group (ts := [.bool])
    (fun p => DedSeedPost F0 F_cur cut hp h0 ext0 vs0 R p.1)
    (fun _ xs m1 hs1 => by
      rw [Blocks.get_here]
      exact ded_post_seed_wp hRsn hClr hLarge hBin hSub hw0 hcur_pos hconfl0 hQ xs.1 hs1)
    (fun _ hJseed => ded_seed_wp hLit hRsn hw0 hlp0 hcur_pos hconfl0 hm_init hJseed)

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
