/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectPhases
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Post-Sweep Exit Combinators & Proofs (`Proofs.Collect.SparseCollectPost`)

Compact AST shorthands, post-sweep exit invariants, `postMoveJoin_wp`, and `postSweep_wp`
extracted from `kissat_sparse_collect_impl` to keep every module `<= 1,500` lines.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Classical
open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 0. Compact QBE AST Shorthands -/

public noncomputable abbrev qAdd (a b : Arg Val i64)
    (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (a, b, ()) } k
public noncomputable abbrev qMul (a b : Arg Val i64)
    (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (a, b, ()) } k
public noncomputable abbrev qAdd32 (a b : Arg Val i32)
    (k : Tup Val [i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.add i32, args := (a, b, ()) } k
public noncomputable abbrev qAnd32 (a b : Arg Val i32)
    (k : Tup Val [i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.and i32, args := (a, b, ()) } k
public noncomputable abbrev qOr32 (a b : Arg Val i32)
    (k : Tup Val [i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.or i32, args := (a, b, ()) } k
public noncomputable abbrev qNot32 (a : Arg Val i32)
    (k : Tup Val [i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32], code := OpCode.not i32, args := (a, ()) } k
public noncomputable abbrev qLshr1 (a : Val i32)
    (k : Tup Val [i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var a, Arg.imm 1, ()) } k
public noncomputable abbrev qCmp (c : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [Ty.bool] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp c i64 Ty.bool rfl, args := (a, b, ()) } k
public noncomputable abbrev qCmp32 (c : CmpOp) (a b : Arg Val i32)
    (k : Tup Val [Ty.bool] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp c i32 Ty.bool rfl, args := (a, b, ()) } k
public noncomputable abbrev qZext (a : Val i32)
    (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var a, ()) } k
public noncomputable abbrev qTrunc (a : Val i64)
    (k : Tup Val [i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var a, ()) } k
public noncomputable abbrev qIdx (ar off : Arg Val i64)
    (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  qMul off (Arg.imm 4) fun p => qAdd ar (Arg.var p.fst) k

/-! ## 1. Pure `Nat`/`BitVec`, Separation & `FC.Head` Micro-Kit -/

private theorem sc_lt64_of_cap {n c : Nat} (h1 : n ≤ c) (h2 : c < 2 * dimacsBound) :
    n < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt h1 h2) (by decide)

private theorem sc_not_lt_ff64 {d c : Nat} (hd : d ≤ c) (hc : c < 2 * dimacsBound) :
    ¬ (0xFFFFFFFF#64 : BitVec 64).toNat < d :=
  Nat.not_lt.mpr (Nat.le_trans hd (Nat.le_trans (Nat.le_of_lt hc) (by decide)))

private theorem sc_sub_lt {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : c - b < c - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le h1 h2) h1

private theorem sc_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]

private theorem sc_f1 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h

private theorem sc_u1 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (A ⋆ B ⋆ C) m := (sep_assoc A B C).symm ▸ h

private theorem sc_carve_one {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (a : ArrayFieldTag) (hsub : [a] ⊆ sparseCollectArrs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m) :
    (array (t := a.elemTy) (a.ptr h) (vs.get a) ⋆
      (Eq (h.At hp) ⋆ ArrSet h (sparseCollectArrs.filter (· ∉ [a])) vs ⋆ R)) m := by
  rw [ArrSet.carve [a] hsub sparseCollectArrs_nodup
      (List.Pairwise.cons (fun _ h => absurd h List.not_mem_nil) List.Pairwise.nil),
    ArrSet.cons, ArrSet.nil, arrAtom_eq_array, sep_emp] at hm
  rw [← sep_assoc (Eq (h.At hp)) (array (t := a.elemTy) (a.ptr h) (vs.get a)),
    sep_comm (Eq (h.At hp)) (array (t := a.elemTy) (a.ptr h) (vs.get a)),
    sep_assoc (array (t := a.elemTy) (a.ptr h) (vs.get a)) (Eq (h.At hp)),
    sep_assoc (array (t := a.elemTy) (a.ptr h) (vs.get a))] at hm
  exact hm

private theorem sc_pack_one {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (a : ArrayFieldTag) (xs : List (Val a.elemTy))
    (hsub : [a] ⊆ sparseCollectArrs)
    (hm : (array (t := a.elemTy) (a.ptr h) xs ⋆
      (Eq (h.At hp) ⋆ ArrSet h (sparseCollectArrs.filter (· ∉ [a])) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set a xs) ⋆ R) m := by
  have hrest : ArrSet h (sparseCollectArrs.filter (· ∉ [a])) vs =
      ArrSet h (sparseCollectArrs.filter (· ∉ [a])) (vs.set a xs) :=
    ArrSet.congr_vals fun b hb =>
      (ArrVals.get_set_ne vs (a := a) (b := b)
        (fun e => of_decide_eq_true (List.mem_filter.mp hb).2 (e ▸ List.mem_cons_self ..)) xs).symm
  rw [ArrSet.carve [a] hsub sparseCollectArrs_nodup
      (List.Pairwise.cons (fun _ h => absurd h List.not_mem_nil) List.Pairwise.nil), ← hrest,
    ArrSet.cons, ArrSet.nil, arrAtom_eq_array, sep_emp, ArrVals.get_set_self]
  rw [← sep_assoc (array (t := a.elemTy) (a.ptr h) xs),
    ← sep_assoc (array (t := a.elemTy) (a.ptr h) xs) (Eq (h.At hp)),
    sep_comm (array (t := a.elemTy) (a.ptr h) xs) (Eq (h.At hp)),
    sep_assoc (Eq (h.At hp)) (array (t := a.elemTy) (a.ptr h) xs)] at hm
  exact hm

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {R : Mem 64 → Prop}

private theorem sc_ld_hdr {h : FullHdr} {hp val : BitVec 64} {off : Nat}
    {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem sc_st_hdr {h h' : FullHdr} {hp v0 : BitVec 64} {off : Nat} {v : Arg Val i64}
    {k : Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem sc_ld32 {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {k : Val i32 → Expr Val Cont rs} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (sc_addr4 hn) hlt hm hk

private theorem sc_st32_at {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {v : Arg Val i32} {a : Arg Val i64} {k : Expr Val Cont rs}
    (ha : a.val = base + idx * 4#64) (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v a k) m :=
  wp_store_array (t := i32) (by decide) (ha.trans (sc_addr4 hn)) hlt hm hk

private theorem sc_st32 {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {v : Arg Val i32} {k : Expr Val Cont rs} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| sc_st32_at rfl hn hlt hm hk

private theorem sc_jnz_ult {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem sc_jnz_eq {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem sc_jnz_ne {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))

end HeadKit

/-! ## 1b. Post-Sweep Invariants & ASTs -/

private theorem set_oom_cfg_eq (h : FullHdr) (x : BitVec 64) : (h.set_oom x).cfg = h.cfg := by
  cases h; rfl

public theorem cfgEq_fields {h1 h2 : FullHdr} (hc : h1.CfgEq h2) :
    h1.arena_cap = h2.arena_cap ∧ h1.arena = h2.arena ∧ h1.scratch_cap = h2.scratch_cap := by
  simp only [FullHdr.CfgEq] at hc
  have h1c : h1.cfg.arena_cap = h1.arena_cap := by cases h1; rfl
  have h2c : h2.cfg.arena_cap = h2.arena_cap := by cases h2; rfl
  have h1a : h1.cfg.arena = h1.arena := by cases h1; rfl
  have h2a : h2.cfg.arena = h2.arena := by cases h2; rfl
  have h1s : h1.cfg.scratch_cap = h1.scratch_cap := by cases h1; rfl
  have h2s : h2.cfg.scratch_cap = h2.scratch_cap := by cases h2; rfl
  exact ⟨h1c ▸ h2c ▸ (congrArg FullHdrCfg.arena_cap hc).symm,
    h1a ▸ h2a ▸ (congrArg FullHdrCfg.arena hc).symm,
    h1s ▸ h2s ▸ (congrArg FullHdrCfg.scratch_cap hc).symm⟩

private theorem sweepHdrRel_of_set_oom {h0 hE : FullHdr} {vs0 vsE : ArrVals}
    (hom : hE.oom = h0.oom) (h : SweepHdrRel h0 (hE.set_oom h0.oom) vs0 vsE) :
    SweepHdrRel h0 hE vs0 vsE := by
  have heq : hE.set_oom h0.oom = hE := by rw [← hom]; cases hE; rfl
  exact heq ▸ h

public abbrev SweepExitInv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 hPre : FullHdr) (vs0 vsPre : ArrVals) (R : Mem 64 → Prop) (start : Nat)
    (dst first_red _irred _redd : BitVec 64) (pre_garb : Nat)
    (use_first_red at_root has_iar unsat new_unit : Bool) (mE : Mem 64) : Prop :=
  start ≤ dst.toNat ∧ dst.toNat ≤ h0.arena_len.toNat ∧ pre_garb ≤ start ∧
  (use_first_red = false → h0.cur_level = 0#64 → pre_garb = 0) ∧
  (has_iar = true → first_red ≠ 0xFFFFFFFF#64) ∧
  (unsat = true → F0.Unsat) ∧
  ∃ (hE : FullHdr) (vsE : ArrVals) (rwE : Nat),
    DenseHdrBounds hE ∧ ArrLensOk hE sparseCollectArrs vsE ∧
    SweepHdrRel h0 (hE.set_oom h0.oom) vs0 vsE ∧
    (hE.oom = h0.oom ∨ (hE.cur_level = 0#64 ∧ hE.oom = 1#64)) ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsE.arena ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start start vsE.arena ∧
    WatchStackLayout hE.cur_vars.toNat hE.wlen.toNat vsE.watch_vec vsE.watch_stk ∧
    (∀ l < 2 * hE.cur_vars.toNat,
      WatchSliceLtOk start F_cur hE.cur_vars.toNat hE.arena_len.toNat vsE.arena vsE.watch_stk l
        (watchOff vsE.watch_vec l) (watchSize vsE.watch_vec l)) ∧
    (∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsE.arena start) vsE.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsE.watch_stk (watchOff vsE.watch_vec l)
          (watchSize vsE.watch_vec l))) ∧
    (start < dst.toNat → start ∈ arenaClauseRefs vsE.arena dst.toNat) ∧
    SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwE hPre.trail_end.toNat
      vsPre.trail vsE.reason vsE.arena vsE.values hE.cur_level.toNat first_red ∧
    (unsat = true → hE.cur_level = 0#64) ∧
    (at_root = true → hE.cur_level = 0#64) ∧
    (hE.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hE.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsE ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hE.trail_end.toNat) ∧
        ∃ l < 2 * hE.cur_vars.toNat, vsE.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8))) ∧
    (new_unit = true → hE.cur_level = 0#64) ∧
    (0 < hE.cur_level.toNat → new_unit = false ∧ hE.cur_level = h0.cur_level ∧
      vsE.values = vs0.values ∧ vsE.level = vs0.level ∧ vsE.trail = vs0.trail ∧
      vsE.trail_pos = vs0.trail_pos ∧ hE.trail_end = h0.trail_end ∧
      hE.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsE.reason vsE.arena vsPre.level vsPre.values) ∧
    (Eq (hE.At hp) ⋆ ArrSet hE sparseCollectArrs vsE ⋆ R) mE

private def PostMoveInv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (start : Nat)
    (dst fredOut : BitVec 64) (pre_garb : Nat) (use_first_red unsat new_unit : Bool)
    (mM : Mem 64) : Prop :=
  pre_garb ≤ dst.toNat ∧
  (use_first_red = false → h0.cur_level = 0#64 → pre_garb = 0) ∧
  ∃ (hM : FullHdr) (vsM : ArrVals),
    DenseHdrBounds hM ∧ ArrLensOk hM sparseCollectArrs vsM ∧
    SweepHdrRel h0 (hM.set_oom h0.oom) vs0 vsM ∧
    (hM.oom = h0.oom ∨ (hM.cur_level = 0#64 ∧ hM.oom = 1#64)) ∧
    (unsat = true → hM.cur_level = 0#64 ∧ F0.Unsat) ∧
    CoreWitnessInv F0 F_cur (hM.set_arena_len dst) vsM ∧
    (∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsM.arena dst.toNat) vsM.arena hM.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
          (watchSize vsM.watch_vec l))) ∧
    (∀ l < 2 * h0.cur_vars.toNat,
      ∀ pr ∈ Arena.arenaWatchLargePairs vsM.watch_stk
          (watchOff vsM.watch_vec l) (watchSize vsM.watch_vec l),
        pr.2.toNat < start) ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsM.arena ∧
    (start < dst.toNat → start ∈ arenaClauseRefs vsM.arena dst.toNat) ∧
    (hM.cur_level = 0#64 →
      new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hM.trail_end.toNat) ∧
        ∃ l < 2 * hM.cur_vars.toNat, vsM.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)) ∧
    (new_unit = true → hM.cur_level = 0#64) ∧
    (0 < hM.cur_level.toNat → new_unit = false ∧ hM.cur_level = h0.cur_level ∧
      vsM.values = vs0.values ∧ vsM.level = vs0.level ∧ vsM.trail = vs0.trail ∧
      vsM.trail_pos = vs0.trail_pos ∧ hM.trail_end = h0.trail_end ∧
      hM.unflushed = h0.unflushed) ∧
    FirstReducibleOk dst.toNat fredOut vsM.arena ∧
    (Eq ((hM.set_first_reducible fredOut).At hp) ⋆
      ArrSet (hM.set_first_reducible fredOut) sparseCollectArrs vsM ⋆ R) mM

@[expose] public noncomputable def postSweepClrBody (arPtr dst : Val i64)
    (Js_exit : Cont []) (Js_loop : Cont [i64])
    (p : Tup Val [i64]) : Expr Val Cont [i64] :=
  qCmp .ult (Arg.var p.fst) (Arg.var dst) fun p_12 =>
  Expr.jnz (Arg.var p_12.fst)
    (qAdd (Arg.var p.fst) (Arg.imm 2) fun p_13 =>
     qIdx (Arg.var arPtr) (Arg.var p_13.fst) fun p_15 =>
     Expr.load i32 (Arg.var p_15.fst) fun ld_6 =>
     qIdx (Arg.var arPtr) (Arg.var p.fst) fun p_17 =>
     qIdx (Arg.var arPtr) (Arg.var p.fst) fun p_19 => Expr.load i32 (Arg.var p_19.fst) fun ld =>
     qNot32 (Arg.imm 2097152) fun p_20 =>
     qAnd32 (Arg.var ld) (Arg.var p_20.fst) fun p_21 =>
     Expr.store (Arg.var p_21.fst) (Arg.var p_17.fst)
       (qAdd (Arg.var p.fst) (Arg.imm 3) fun p => qZext ld_6 fun p_22 =>
        qAdd (Arg.var p.fst) (Arg.var p_22.fst) fun p => Expr.jump Js_loop (Arg.var p.fst, ())))
    (Expr.jump Js_exit ())

@[expose] public noncomputable def postMoveJoinAst
    (hp startVal dst pre_garb irred redd : Val i64)
    (unsat new_unit : Val Ty.bool) : Expr Val Cont [i64] :=
  qAdd (Arg.var hp) (Arg.imm 48) fun p_12 => Expr.store (Arg.var dst) (Arg.var p_12.fst)
  (qAdd (Arg.var hp) (Arg.imm 472) fun p_13 => Expr.store (Arg.var pre_garb) (Arg.var p_13.fst)
  (qAdd (Arg.var hp) (Arg.imm 488) fun p_14 => Expr.store (Arg.var irred) (Arg.var p_14.fst)
  (qAdd (Arg.var hp) (Arg.imm 496) fun p_15 => Expr.store (Arg.var redd) (Arg.var p_15.fst)
  (qAdd (Arg.var hp) (Arg.imm 936) fun p_16 => Expr.load i64 (Arg.var p_16.fst) fun ld =>
  Expr.group
    (fun (Js : Tup Cont [[i64]]) =>
      Blocks.cons
        (fun p_17 => qCmp .ult (Arg.var p_17.fst) (Arg.imm 16) fun p_18 =>
          Expr.jnz (Arg.var p_18.fst)
            (qIdx (Arg.var ld) (Arg.var p_17.fst) fun p =>
             Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
               (qAdd (Arg.var p_17.fst) (Arg.imm 1) fun p => Expr.jump Js.fst (Arg.var p.fst, ())))
            (Expr.jnz (Arg.var unsat)
              (Expr.ret ((Arg.imm 2, ()) : Tup (Arg Val) [i64]))
              (qAdd (Arg.var hp) (Arg.imm 760) fun p_19 =>
               Expr.load i64 (Arg.var p_19.fst) fun ld =>
               qCmp .ne (Arg.var ld) (Arg.imm 0) fun p_20 =>
               Expr.jnz (Arg.var p_20.fst)
                 (Expr.ret ((Arg.imm 3, ()) : Tup (Arg Val) [i64]))
                 (Expr.call (as := [i64, i64, i64]) (bs := [Ty.bool])
                   "kissat_rewatch_clauses_range"
                   (Arg.var hp, Arg.var startVal, Arg.var dst, ())
                   fun p =>
                   Expr.jnz (Arg.var p.fst)
                     (Expr.group
                       (fun (_ : Tup Cont [[i64]]) =>
                         Blocks.cons (fun p => Expr.ret (Arg.var p.fst, ())) Blocks.nil)
                       fun Js => Expr.jnz (Arg.var new_unit)
                         (Expr.jump Js.fst (Arg.imm 1, ())) (Expr.jump Js.fst (Arg.imm 0, ())))
                     (Expr.ret ((Arg.imm 3, ()) : Tup (Arg Val) [i64]))))))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())))))

@[expose] public noncomputable def postSweepAst
    (hp arPtr startVal dst first_red pre_garb irred redd : Val i64)
    (at_root has_iar unsat new_unit : Val Ty.bool) : Expr Val Cont [i64] :=
  Expr.group
    (fun (_ : Tup Cont [[]]) =>
      Blocks.cons
        (fun (_ : Tup Val []) =>
          postMoveJoinAst hp startVal dst pre_garb irred redd unsat new_unit)
        Blocks.nil)
    fun Js =>
    Expr.group
      (fun (_ : Tup Cont [[]]) =>
        Blocks.cons
          (fun (_ : Tup Val []) =>
            qAdd (Arg.var hp) (Arg.imm 480) fun p =>
            Expr.store (Arg.var first_red) (Arg.var p.fst)
              (Expr.group (fun (_ : Tup Cont [[]]) => Blocks.cons (fun _ => Expr.jump Js.fst ())
                Blocks.nil)
                fun Js =>
                Expr.jnz (Arg.var at_root) (Expr.jump Js.fst ())
                  (qCmp .ult (Arg.var first_red) (Arg.var dst) fun p =>
                   Expr.jnz (Arg.var p.fst)
                     (Expr.group
                       (fun (Js_2 : Tup Cont [[i64]]) =>
                         Blocks.cons (fun p => postSweepClrBody arPtr dst Js.fst Js_2.fst p)
                           Blocks.nil)
                       fun Js => Expr.jump Js.fst (Arg.var first_red, ()))
                     (Expr.jump Js.fst ()))))
          Blocks.nil)
      fun Js_1 =>
      Expr.jnz (Arg.var unsat) (Expr.jump Js_1.fst ())
        (qAdd (Arg.var hp) (Arg.imm 760) fun p_11 => Expr.load i64 (Arg.var p_11.fst) fun ld =>
         qCmp .eq (Arg.var ld) (Arg.imm 0) fun p_12 =>
         Expr.jnz (Arg.var p_12.fst)
           (Expr.jnz (Arg.var has_iar)
             (qCmp .ult (Arg.var first_red) (Arg.var dst) fun p_13 =>
              Expr.jnz (Arg.var p_13.fst)
                (Expr.call (as := [i64, i64, i64]) (bs := [])
                  "kissat_move_redundant_clauses_to_end"
                  (Arg.var hp, Arg.var first_red, Arg.var dst, ())
                  fun _ => Expr.jump Js.fst ())
                (Expr.jump Js_1.fst ()))
             (Expr.jump Js_1.fst ()))
           (Expr.jump Js_1.fst ()))

/-! ## 2. Post-Move Join WP (`postMoveJoin_wp`) -/

private theorem postMoveRewatch_wp (Γ : Env)
    (hRewatch : Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec)
    (hp : BitVec 64) (mL : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 hM : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs0 vsM : ArrVals)
    (llL : List (BitVec 32)) (R : Mem 64 → Prop) (start : Nat)
    (dst fredOut irred redd : BitVec 64) (pre_garb : Nat) (use_first_red new_unit : Bool)
    (hb0 : DenseHdrBounds h0) (hdm0 : h0.dense_mode = 0#64)
    (hst_dst : start ≤ dst.toNat) (hdst_al : dst.toNat ≤ h0.arena_len.toNat)
    (hpg_le : pre_garb ≤ dst.toNat)
    (hpg_0 : use_first_red = false → h0.cur_level = 0#64 → pre_garb = 0)
    (hbM : DenseHdrBounds hM) (hlenM : ArrLensOk hM sparseCollectArrs vsM)
    (hrelM : SweepHdrRel h0 (hM.set_oom h0.oom) vs0 vsM)
    (hoomM : hM.oom = h0.oom ∨ (hM.cur_level = 0#64 ∧ hM.oom = 1#64))
    (hoom_0 : hM.oom = 0#64)
    (hwEnd : CoreWitnessInv F0 F_cur (hM.set_arena_len dst) vsM)
    (hwokM : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsM.arena dst.toNat) vsM.arena hM.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
          (watchSize vsM.watch_vec l)))
    (hltM : ∀ l < 2 * h0.cur_vars.toNat,
      ∀ pr ∈ Arena.arenaWatchLargePairs vsM.watch_stk
          (watchOff vsM.watch_vec l) (watchSize vsM.watch_vec l),
        pr.2.toNat < start)
    (_hcmpM : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsM.arena)
    (hst_inM : start < dst.toNat → start ∈ arenaClauseRefs vsM.arena dst.toNat)
    (hunitM : new_unit = true → hM.cur_level = 0#64 ∧
      (h0.cur_level = 0#64 → h0.trail_end.toNat < hM.trail_end.toNat) ∧
      ∃ l < 2 * hM.cur_vars.toNat, vsM.values[l]?.getD 0#8 = 1#8 ∧
        (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8))
    (hposM : 0 < hM.cur_level.toNat → new_unit = false ∧ hM.cur_level = h0.cur_level ∧
      vsM.values = vs0.values ∧ vsM.level = vs0.level ∧ vsM.trail = vs0.trail ∧
      vsM.trail_pos = vs0.trail_pos ∧ hM.trail_end = h0.trail_end ∧
      hM.unflushed = h0.unflushed)
    (hfrM : FirstReducibleOk dst.toNat fredOut vsM.arena)
    (hll_l : llL.length = 16) (hll_pre : ∀ k < 16, llL[k]? = some 0xFFFFFFFF#32)
    (hm_pk : (Eq ((sparseCollectOutHdr hM dst (BitVec.ofNat 64 pre_garb) fredOut irred redd
        hM.wlen hM.wusable hM.oom).At hp) ⋆
      ArrSet (sparseCollectOutHdr hM dst (BitVec.ofNat 64 pre_garb) fredOut irred redd
        hM.wlen hM.wusable hM.oom) sparseCollectArrs (vsM.set .last_learned llL) ⋆ R) mL)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SparseCollectHdrFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' sparseCollectArrs vs' →
      (∀ a, a ∉ sparseCollectArrs → vs' a = vs0 a) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.arena_garbage.toNat ≤ h'.arena_len.toNat →
      (use_first_red = false → h0.cur_level = 0#64 → h'.arena_garbage = 0#64) →
      h'.cur_level.toNat ≤ h0.cur_level.toNat →
      (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) →
      (0 < h'.cur_level.toNat → r ≠ 1#64 ∧ r ≠ 2#64 ∧ h'.cur_level = h0.cur_level ∧
        vs'.values = vs0.values ∧ vs'.level = vs0.level ∧ vs'.trail = vs0.trail ∧
        vs'.trail_pos = vs0.trail_pos ∧ h'.trail_end = h0.trail_end ∧
        h'.unflushed = h0.unflushed) →
      (h0.cur_level = 0#64 → h0.trail_end.toNat ≤ h'.trail_end.toNat) →
      (r = 1#64 → h'.cur_level = 0#64 ∧
        (h0.cur_level = 0#64 → h0.trail_end.toNat < h'.trail_end.toNat)) →
      (h0.cur_level = 0#64 → ∀ l < 2 * h0.cur_vars.toNat,
        vs0.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs0.values[l]?) →
      (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
        vs'.values[l]?.getD 0#8 = 1#8 ∧
        (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)) →
      (r = 2#64 → F0.Unsat) → (r = 3#64 → h'.oom ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [Ty.bool])
      "kissat_rewatch_clauses_range"
      (Arg.var hp, Arg.var (BitVec.ofNat 64 start), Arg.var dst, ())
      fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.group
          (fun (_ : Tup Cont [[i64]]) =>
            Blocks.cons (fun p => Expr.ret (Arg.var p.fst, ())) Blocks.nil)
          fun Js => Expr.jnz (Arg.var new_unit)
            (Expr.jump Js.fst (Arg.imm 1, ())) (Expr.jump Js.fst (Arg.imm 0, ())))
        (Expr.ret ((Arg.imm 3, ()) : Tup (Arg Val) [i64]))) mL := by
  have hdst_cap : dst.toNat ≤ h0.arena_cap.toNat := Nat.le_trans hdst_al hb0.arena_len_le
  have hst_tn : (BitVec.ofNat 64 start).toNat = start :=
    Nat.mod_eq_of_lt (sc_lt64_of_cap (Nat.le_trans hst_dst hdst_cap) hb0.arena_cap_lt)
  have hcapM : hM.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hrelM.cf.cfg
  have hdst_capM : dst.toNat ≤ hM.arena_cap.toNat := hcapM.symm ▸ hdst_cap
  let hS := sparseCollectOutHdr hM dst (BitVec.ofNat 64 pre_garb) fredOut irred redd hM.wlen
    hM.wusable hM.oom
  change (Eq (hS.At hp) ⋆ ArrSet hS sparseCollectArrs (vsM.set .last_learned llL) ⋆ R) mL at hm_pk
  have hrelM_exact : SweepHdrRel h0 hM vs0 vsM := by
    have hom : hM.oom = h0.oom := by
      rcases hoomM with heq | ⟨_, h1⟩
      · exact heq
      · rw [hoom_0] at h1; exact absurd h1 (by decide)
    exact sweepHdrRel_of_set_oom hom hrelM
  have hS_al : hS.arena_len = dst := by dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
  have hS_cv : hS.cur_vars = hM.cur_vars := by dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
  have hS_wl : hS.wlen = hM.wlen := by dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
  have hS_capM : hS.arena_cap = hM.arena_cap := by
    dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
  have hS_mv : hS.max_vars = hM.max_vars := by dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
  have hS_wc : hS.wcap = hM.wcap := by dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
  have hS_dm : hS.dense_mode = hM.dense_mode := by
    dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
  have hS_oom : hS.oom = hM.oom := by dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
  have hwatM : WatchesInv F_cur hM.cur_vars.toNat dst.toNat hM.wlen.toNat
      vsM.arena vsM.watch_vec vsM.watch_stk := by
    have hw := hwEnd.watches; unfold ModeWatchesInv at hw
    have hdm_M : (hM.set_arena_len dst).dense_mode = 0#64 := by
      have hd1 : (hM.set_arena_len dst).dense_mode = hM.dense_mode := by cases hM; rfl
      exact hd1.trans (hrelM_exact.cf.dense_mode.trans hdm0)
    rw [ite_eq_left hdm_M] at hw
    have hal1 : (hM.set_arena_len dst).arena_len = dst := by cases hM; rfl
    have hcv1 : (hM.set_arena_len dst).cur_vars = hM.cur_vars := by cases hM; rfl
    have hwl1 : (hM.set_arena_len dst).wlen = hM.wlen := by cases hM; rfl
    rwa [hal1, hcv1, hwl1] at hw
  refine wp_call_of_spec _ _ (rewatchRangeSparseSpec_of_spec hRewatch _ mL _ X ?_)
  dsimp only [rewatchRangeSparseSpec, vals, Arg.val]
  refine ⟨hS, F_cur, vsM.set .last_learned llL, R,
    ⟨⟨hS_mv ▸ hbM.max_vars_lt, hS_wc ▸ hbM.wcap_lt,
      hS_cv ▸ hS_mv ▸ hbM.cur_vars_le, hS_wl ▸ hS_wc ▸ hbM.wlen_le⟩,
      hS_capM ▸ hbM.arena_cap_lt, by rw [hS_al, hS_capM]; exact hdst_capM⟩,
    col_arrLensOk_congr_hdr (h := hM) (h' := hS) rfl (arrLensOk_sparse_set_ll hlenM hll_l),
    by rw [hst_tn, hS_al]; exact hst_dst,
    fun hlt_s => by rw [hst_tn, hS_al] at hlt_s ⊢; exact hst_inM hlt_s,
    by rw [hS_al],
    hS_dm.trans (hrelM_exact.cf.dense_mode.trans hdm0),
    by rw [hS_al]; exact _hcmpM.nodup,
    by rw [hS_al]; exact _hcmpM.srch_ok,
    fun _ => by
      change ∀ l < 2 * hS.cur_vars.toNat,
        Arena.arenaWatchLargePairsOk (arenaClauseRefs vsM.arena hS.arena_len.toNat)
          vsM.arena hS.oom hS.cur_vars.toNat l
          (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
            (watchSize vsM.watch_vec l))
      rw [hS_cv, hS_al, hS_oom, hrelM_exact.cf.cur_vars]; exact hwokM,
    fun l hl pr hpr => by
      have hwv : (vsM.set .last_learned llL).watch_vec = vsM.watch_vec := rfl
      have hws : (vsM.set .last_learned llL).watch_stk = vsM.watch_stk := rfl
      rw [hwv, hws] at hpr; rw [hst_tn]
      exact hltM l (by rw [hS_cv, hrelM_exact.cf.cur_vars] at hl; exact hl) pr hpr,
    by rw [hS_cv, hS_al, hrelM_exact.cf.cur_vars]; exact _hcmpM.arena,
    by rw [hS_cv, hS_al, hS_wl]; exact hwatM,
    fun r hr hrs => by
      rw [hS_al] at hr; rw [hst_tn] at hrs
      exact ⟨(_hcmpM.no_shrk_garb r hr hrs).2, (_hcmpM.no_shrk_garb r hr hrs).1⟩,
    hm_pk, fun ok arW wvecW wstkW wsortW wlenW wuW oomW mW hbW hlenW haW hwatW
      hpermW _hhdrW hsrchW hdwlW hok_f hok_t hm => ?_⟩
  have hS_fin : collectRewatchHdr hS wlenW wuW oomW =
      sparseCollectOutHdr hM dst (BitVec.ofNat 64 pre_garb) fredOut irred redd
        wlenW wuW oomW := by
    dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
  have hS_rew_old : hS = (((((hM.set_arena_len dst).set_arena_garbage
      (BitVec.ofNat 64 pre_garb)).set_first_reducible fredOut).set_num_irred
      irred).set_num_redundant redd) := by
    dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
  rw [hS_rew_old] at hbW hlenW
  rw [hS_al] at hpermW
  have hcr_al : (collectRewatchHdr hS wlenW wuW oomW).arena_len = dst := by
    rw [hS_fin]; dsimp only [sparseCollectOutHdr]; cases hM; rfl
  rw [hcr_al] at hsrchW
  have hwEnd_ll : CoreWitnessInv F0 F_cur (hM.set_arena_len dst)
      (vsM.set .last_learned llL) :=
    { ext_sound := hwEnd.ext_sound, inconsistent_sound := hwEnd.inconsistent_sound,
      arena := hwEnd.arena, srch_ok := hwEnd.srch_ok, watches := hwEnd.watches,
      cur_level_le := hwEnd.cur_level_le, trail_lits_lt := hwEnd.trail_lits_lt,
      trail_vars_nodup := hwEnd.trail_vars_nodup, vals_domain := hwEnd.vals_domain,
      vals_neg_iff := hwEnd.vals_neg_iff, trail_vals_true := hwEnd.trail_vals_true,
      vals_pos_on_trail := hwEnd.vals_pos_on_trail, vals_lvl_le := hwEnd.vals_lvl_le,
      dec_earliest := hwEnd.dec_earliest, levels_inhabited := hwEnd.levels_inhabited,
      vals_level0_sound := hwEnd.vals_level0_sound, trail_pos_inv := hwEnd.trail_pos_inv,
      vals_level0_rsn_none := hwEnd.vals_level0_rsn_none,
      frame_trail_lt := hwEnd.frame_trail_lt, frame_trail_mono := hwEnd.frame_trail_mono,
      frame_trail_before_lt := hwEnd.frame_trail_before_lt,
      reason_inv := hwEnd.reason_inv, reason_lit_mem := hwEnd.reason_lit_mem }
  have hwokW : ∀ l < 2 * hM.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs arW dst.toNat) arW oomW
        hM.cur_vars.toNat l
        (Arena.arenaWatchLargePairs wstkW (watchOff wvecW l) (watchSize wvecW l)) := by
    have hdmW : (collectRewatchHdr hS wlenW wuW oomW).dense_mode = 0#64 := by
      rw [hS_fin]; dsimp only [sparseCollectOutHdr]; cases hM
      exact hrelM_exact.cf.dense_mode.trans hdm0
    have hd := hdwlW hdmW
    have hcvW : (collectRewatchHdr hS wlenW wuW oomW).cur_vars = hM.cur_vars := by
      rw [hS_fin]; dsimp only [sparseCollectOutHdr]; cases hM; rfl
    have hoomW : (collectRewatchHdr hS wlenW wuW oomW).oom = oomW := by cases hS; rfl
    rw [hcr_al, hcvW, hoomW] at hd; exact hd
  have hpost := post_rewatch_exit hbM hrelM_exact hdm0 hdst_capM hpg_le hpg_0
    hll_l hll_pre hwEnd_ll _hcmpM.nodup hunitM hposM
    hbW hlenW haW hwatW hpermW hsrchW hwokW hok_f (fun ht => (hok_t ht).trans (hS_oom.trans hoom_0))
    hfrM
  rw [hS_fin] at hm
  obtain ⟨hscf', hb', hlen', hunw', hr_or, hll', hfrok', hw', hdwl', hnd', hpg', hpg0',
    hcl', hoom', hpos', hr1', hte0', hvm', hr1v', hr2', hr3'⟩ := hpost
  refine head_wp_jnz rfl (fun hok_t' => ?_) (fun hok_f' => ?_)
  · subst hok_t'
    simp only [↓reduceIte] at hr_or hoom' hpos' hte0' hr1' hvm' hr1v' hr2' hr3'
    refine wp_join_state_pure (ts := [i64]) (α := BitVec 64) (fun r => (r, ()))
      (fun r => r = if new_unit then 1#64 else 0#64)
      (fun _ r hr => by
        rw [Blocks.get_here]; subst hr
        exact head_wp_ret rfl (hQ (if new_unit then 1#64 else 0#64) _
          (((((vsM.set .last_learned llL).set .arena arW).set
            .watch_vec wvecW).set .watch_stk wstkW).set .wsort wsortW) mW
          hscf' hb' hlen' hunw' hr_or hll' hfrok' hw' hdwl' hnd' hpg' hpg0' hcl'
          hoom' hpos' hte0' hr1' hvm' hr1v' hr2' hr3' hm))
      (fun _ hJ => head_wp_jnz rfl
        (fun hn => head_wp_jump rfl rfl (hJ 1#64 (by
          dsimp only [Arg.val] at hn; rw [ite_eq_left hn])))
        (fun hn => head_wp_jump rfl rfl (hJ 0#64 (by
          dsimp only [Arg.val] at hn; rw [ite_eq_right (by rw [hn]; decide)]))))
  · subst hok_f'
    simp only [Bool.false_eq_true, ↓reduceIte] at hoom' hpos' hr1' hte0' hr1v' hr2'
    exact head_wp_ret rfl (hQ 3#64 _
      (((((vsM.set .last_learned llL).set .arena arW).set
        .watch_vec wvecW).set .watch_stk wstkW).set .wsort wsortW)
      mW hscf' hb' hlen' hunw' (Or.inr (Or.inr (Or.inr rfl))) hll' hfrok' hw' hdwl'
      hnd' hpg' hpg0' hcl' hoom' hpos' hte0' (fun h => absurd h (by decide))
      hvm' (fun h => absurd h (by decide)) hr2' (fun _ => hr3' rfl) hm)

private theorem postMoveJoin_wp (Γ : Env)
    (hRewatch : Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec)
    (hp : BitVec 64) (mM : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (start : Nat) (dst fredOut irred redd : BitVec 64)
    (pre_garb : Nat) (use_first_red unsat new_unit : Bool)
    (hb0 : DenseHdrBounds h0) (hdm0 : h0.dense_mode = 0#64)
    (hst_dst : start ≤ dst.toNat) (hdst_al : dst.toNat ≤ h0.arena_len.toNat)
    (hpostM : PostMoveInv hp F0 F_cur h0 vs0 R start dst fredOut pre_garb use_first_red unsat
      new_unit mM)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SparseCollectHdrFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' sparseCollectArrs vs' →
      (∀ a, a ∉ sparseCollectArrs → vs' a = vs0 a) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.arena_garbage.toNat ≤ h'.arena_len.toNat →
      (use_first_red = false → h0.cur_level = 0#64 → h'.arena_garbage = 0#64) →
      h'.cur_level.toNat ≤ h0.cur_level.toNat →
      (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) →
      (0 < h'.cur_level.toNat → r ≠ 1#64 ∧ r ≠ 2#64 ∧ h'.cur_level = h0.cur_level ∧
        vs'.values = vs0.values ∧ vs'.level = vs0.level ∧ vs'.trail = vs0.trail ∧
        vs'.trail_pos = vs0.trail_pos ∧ h'.trail_end = h0.trail_end ∧
        h'.unflushed = h0.unflushed) →
      (h0.cur_level = 0#64 → h0.trail_end.toNat ≤ h'.trail_end.toNat) →
      (r = 1#64 → h'.cur_level = 0#64 ∧
        (h0.cur_level = 0#64 → h0.trail_end.toNat < h'.trail_end.toNat)) →
      (h0.cur_level = 0#64 → ∀ l < 2 * h0.cur_vars.toNat,
        vs0.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs0.values[l]?) →
      (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
        vs'.values[l]?.getD 0#8 = 1#8 ∧
        (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)) →
      (r = 2#64 → F0.Unsat) → (r = 3#64 → h'.oom ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (postMoveJoinAst hp (BitVec.ofNat 64 start) dst (BitVec.ofNat 64 pre_garb) irred redd
      unsat new_unit) mM := by
  dsimp only [PostMoveInv] at hpostM
  obtain ⟨hpg_le, hpg_0, hM, vsM, hbM, hlenM, hrelM, hoomM, hunsatM, hwEnd, hwokM, hltM, _hcmpM,
    hst_inM, hrootM, hnu_rootM, hposM, hfrM, hmM⟩ := hpostM
  have hdst_cap : dst.toNat ≤ h0.arena_cap.toNat := Nat.le_trans hdst_al hb0.arena_len_le
  have hcapM : hM.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hrelM.cf.cfg
  have hdst_capM : dst.toNat ≤ hM.arena_cap.toNat := hcapM.symm ▸ hdst_cap
  let hM1 := hM.set_first_reducible fredOut
  let h1 := hM1.set_arena_len dst
  let h2 := h1.set_arena_garbage (BitVec.ofNat 64 pre_garb)
  let h3 := h2.set_num_irred irred
  let h4 := h3.set_num_redundant redd
  let hS := sparseCollectOutHdr hM dst (BitVec.ofNat 64 pre_garb) fredOut irred redd hM.wlen
    hM.wusable hM.oom
  have hS_rew : hS = h4 := by
    dsimp only [hS, h4, h3, h2, h1, hM1, sparseCollectOutHdr]; cases hM; rfl
  have hS_oom : hS.oom = hM.oom := by dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
  have hll_len0 : vsM.last_learned.length = 16 := hlenM .last_learned (by decide)
  have hunitM : new_unit = true → hM.cur_level = 0#64 ∧
      (h0.cur_level = 0#64 → h0.trail_end.toNat < hM.trail_end.toNat) ∧
      ∃ l < 2 * hM.cur_vars.toNat, vsM.values[l]?.getD 0#8 = 1#8 ∧
        (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8) := fun ht =>
    ⟨hnu_rootM ht, hrootM (hnu_rootM ht) ht⟩
  unfold postMoveJoinAst
  refine sc_st_hdr (by decide) hM1.slice_arena_len (hM1.set_arena_len_toBytes dst)
    (sc_f1 hmM) fun m1 hm1 =>
    sc_st_hdr (by decide) h1.slice_arena_garbage
      (h1.set_arena_garbage_toBytes (BitVec.ofNat 64 pre_garb)) hm1 fun m2 hm2 =>
    sc_st_hdr (by decide) h2.slice_num_irred (h2.set_num_irred_toBytes irred) hm2 fun m3 hm3 =>
    sc_st_hdr (by decide) h3.slice_num_redundant (h3.set_num_redundant_toBytes redd) hm3
      fun m4 hm4 => ?_
  have hm4' : (Eq (hS.At hp) ⋆ (ArrSet hS sparseCollectArrs vsM ⋆ R)) m4 := by
    change (Eq (h4.At hp) ⋆ (ArrSet hM1 sparseCollectArrs vsM ⋆ R)) m4 at hm4
    rw [← hS_rew, ArrSet.congr_hdr (h := hM1) (h' := hS) rfl] at hm4; exact hm4
  refine sc_ld_hdr (by decide) hS.slice_last_learned hm4' ?_
  refine wp_while_state (fun j : Nat => (BitVec.ofNat 64 j, PUnit.unit)) (fun j => 16 - j)
    (fun j mL => j ≤ 16 ∧ ∃ llL : List (BitVec 32), llL.length = 16 ∧
      (∀ k < j, llL[k]? = some 0xFFFFFFFF#32) ∧
      (array (t := i32) hS.last_learned llL ⋆
        (Eq (hS.At hp) ⋆
          ArrSet hS (sparseCollectArrs.filter (· ∉ ([.last_learned] : List ArrayFieldTag))) vsM ⋆
          R)) mL)
    (fun _ hLoop => head_wp_jump rfl rfl (hLoop 0 m4 ⟨Nat.zero_le _, vsM.last_learned, hll_len0,
      fun _ hk => absurd hk (Nat.not_lt_zero _),
      sc_carve_one .last_learned (by decide) (sc_u1 hm4')⟩)) ?_
  intro _ j mL ⟨hj_le, llL, hll_l, hll_pre, hmL⟩ hLoop
  rw [Blocks.get_here]; dsimp only
  have hjm : (BitVec.ofNat 64 j).toNat = j :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hj_le (by decide))
  refine sc_jnz_ult rfl rfl (fun hj_lt => ?_) (fun h16_le => ?_)
  · have hj_lt' : j < 16 := hjm ▸ hj_lt
    refine sc_st32 hjm (hll_l.symm ▸ hj_lt') hmL fun m' hm' =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
    dsimp only [vals, Arg.val]
    rw [show BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) from (BitVec.ofNat_add j 1).symm]
    refine hLoop (j + 1) m' (Nat.sub_lt_sub_left hj_lt' (Nat.lt_succ_self j))
      ⟨Nat.succ_le_of_lt hj_lt', llL.set j 0xFFFFFFFF#32, by rw [List.length_set, hll_l],
        fun k hk => ?_, hm'⟩
    by_cases hkj : k = j
    · subst hkj; rw [List.getElem?_set_self (hll_l.symm ▸ hj_lt')]
    · rw [List.getElem?_set_ne (Ne.symm hkj)]
      exact hll_pre k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)
  · have hj_eq : j = 16 := Nat.le_antisymm hj_le (hjm ▸ h16_le)
    subst hj_eq
    have hm_pk := sc_pack_one .last_learned llL (by decide) hmL
    refine head_wp_jnz rfl (fun huns_t => head_wp_ret rfl ?_) (fun _ => ?_)
    · have hpost := post_unsat_oom_exit (fred' := fredOut) (ni := irred) (nr := redd)
        (pre_garb := pre_garb) (use_first_red := use_first_red) hbM hlenM hrelM
        hdst_capM hpg_le hpg_0 hll_l hll_pre hwEnd hwokM _hcmpM.nodup
        (fun hp0 => (hposM hp0).2) (Or.inl rfl)
        (fun _ => hunsatM huns_t) (fun h => absurd h (by decide)) hfrM
      obtain ⟨hscf', hb', hlen', hunw', hr_or, hll', hfrok', hw', hdwl', hnd', hpg',
        hpg0', hcl', hoom', hpos', hte0', hr1', hvm', hr1v', hr2', hr3'⟩ := hpost
      exact hQ 2#64 hS (vsM.set .last_learned llL) mL hscf' hb' hlen' hunw' hr_or hll'
        hfrok' hw' hdwl' hnd' hpg' hpg0' hcl' hoom' hpos' hte0' hr1' hvm' hr1v' hr2' hr3' hm_pk
    · refine sc_ld_hdr (by decide) hS.slice_oom (sc_f1 hm_pk) <|
        sc_jnz_ne rfl rfl (fun hS_oom_ne => head_wp_ret rfl ?_) (fun hS_oom_eq => ?_)
      · have hM_oom : hM.oom ≠ 0#64 := hS_oom ▸ hS_oom_ne
        have hpost := post_unsat_oom_exit (fred' := fredOut) (ni := irred) (nr := redd)
          (pre_garb := pre_garb) (use_first_red := use_first_red) hbM hlenM hrelM
          hdst_capM hpg_le hpg_0 hll_l hll_pre hwEnd hwokM _hcmpM.nodup
          (fun hp0 => (hposM hp0).2) (Or.inr rfl)
          (fun h => absurd h (by decide)) (fun _ => hM_oom) hfrM
        obtain ⟨hscf', hb', hlen', hunw', hr_or, hll', hfrok', hw', hdwl', hnd', hpg',
          hpg0', hcl', hoom', hpos', hte0', hr1', hvm', hr1v', hr2', hr3'⟩ := hpost
        exact hQ 3#64 hS (vsM.set .last_learned llL) mL hscf' hb' hlen' hunw' hr_or hll'
          hfrok' hw' hdwl' hnd' hpg' hpg0' hcl' hoom' hpos' hte0' hr1' hvm' hr1v' hr2' hr3' hm_pk
      · exact postMoveRewatch_wp Γ hRewatch hp mL Q X h0 hM F0 F_cur vs0 vsM llL R start
          dst fredOut irred redd pre_garb use_first_red new_unit hb0 hdm0 hst_dst
          hdst_al hpg_le hpg_0 hbM hlenM hrelM hoomM (hS_oom ▸ hS_oom_eq) hwEnd hwokM hltM _hcmpM
          hst_inM hunitM hposM hfrM hll_l hll_pre hm_pk hQ

/-! ## 3. Post-Sweep Move & Clear WP (`postSweep_wp`) -/

private theorem postSweep_move_witness
    {h0 hPre hE : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {vs0 vsPre vsE : ArrVals} {arM scrM rsnsM : List (BitVec 32)}
    {start : Nat} {dst first_red : BitVec 64} {new_unit : Bool} {rwE rwOut : Nat}
    (hb0 : DenseHdrBounds h0) (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hpre_cv : hPre.cur_vars = h0.cur_vars) (hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_cl : hPre.cur_level = h0.cur_level) (hpre_inc : hPre.inconsistent = h0.inconsistent)
    (hpre_ft : vsPre.frame_trail = vs0.frame_trail) (hdm0 : h0.dense_mode = 0#64)
    (hpre_pos : 0 < h0.cur_level.toNat → vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      vsPre.trail = vs0.trail ∧ vsPre.trail_pos = vs0.trail_pos ∧ hPre.trail_end = h0.trail_end)
    (hst_dst : start ≤ dst.toNat) (hdst_al : dst.toNat ≤ h0.arena_len.toNat)
    (_hbE : DenseHdrBounds hE) (hlenE : ArrLensOk hE sparseCollectArrs vsE)
    (hrelE_ex : SweepHdrRel h0 hE vs0 vsE)
    (hcmpD : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsE.arena)
    (hcmpS : CompactRangeOk F_cur h0.cur_vars.toNat start start vsE.arena)
    (hlayE : WatchStackLayout hE.cur_vars.toNat hE.wlen.toNat vsE.watch_vec vsE.watch_stk)
    (hltE : ∀ l < 2 * hE.cur_vars.toNat,
      WatchSliceLtOk start F_cur hE.cur_vars.toNat hE.arena_len.toNat vsE.arena vsE.watch_stk l
        (watchOff vsE.watch_vec l) (watchSize vsE.watch_vec l))
    (hwokE : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsE.arena start) vsE.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsE.watch_stk (watchOff vsE.watch_vec l)
          (watchSize vsE.watch_vec l)))
    (hst_inE : start < dst.toNat → start ∈ arenaClauseRefs vsE.arena dst.toNat)
    (hrootE : hE.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hE.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsE ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hE.trail_end.toNat) ∧
        ∃ l < 2 * hE.cur_vars.toNat, vsE.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)))
    (hnu_rootE : new_unit = true → hE.cur_level = 0#64)
    (hposE : 0 < hE.cur_level.toNat → new_unit = false ∧ hE.cur_level = h0.cur_level ∧
      vsE.values = vs0.values ∧ vsE.level = vs0.level ∧ vsE.trail = vs0.trail ∧
      vsE.trail_pos = vs0.trail_pos ∧ hE.trail_end = h0.trail_end ∧
      hE.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsE.reason vsE.arena vsPre.level vsPre.values)
    (hfr_lt : first_red.toNat < dst.toNat) (hs_fr : start ≤ first_red.toNat)
    (hcmpE_fr : CompactRangeOk F_cur h0.cur_vars.toNat start first_red.toNat vsE.arena)
    (hmvE : MoveRangeChain vsE.arena first_red.toNat dst.toNat rwE)
    (hfr_inE : first_red.toNat ∈ arenaClauseRefs vsE.arena dst.toNat)
    (hrmkE : 0 < hE.cur_level.toNat → ReasonMarkRange hPre.trail_end.toNat vsPre.trail vsE.arena
      vsE.reason vsE.values first_red.toNat dst.toNat)
    (hcapE : hE.arena_cap = h0.arena_cap) (harE_l : vsE.arena.length = h0.arena_cap.toNat)
    (harM_l : arM.length = hE.arena_cap.toNat) (hscrM_l : scrM.length = hE.scratch_cap.toNat)
    (hrsnM_l : rsnsM.length = vsE.reason.length)
    (hpreM : ∀ i < first_red.toNat, arM[i]? = vsE.arena[i]?)
    (hmvM : MoveRangeChain arM first_red.toNat dst.toNat rwOut)
    (hblkM : ∀ r, RefInChain arM first_red.toNat dst.toNat r →
      (arM[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧ ∃ src,
        RefInChain vsE.arena first_red.toNat dst.toNat src ∧
        (arM[r + 1]? = some 2#32 ∨ arM[r + 1]? = vsE.arena[src + 1]?) ∧
        (arM[r + 2]?.getD 0#32).toNat = (vsE.arena[src + 2]?.getD 0#32).toNat ∧
        ∀ j < (vsE.arena[src + 2]?.getD 0#32).toNat, arM[r + 3 + j]? = vsE.arena[src + 3 + j]?)
    (hrsnsM : ∀ v < hE.cur_vars.toNat,
      let r0 := vsE.reason[v]?.getD 0xFFFFFFFF#32
      if MoveLiveRsn vsE.arena vsE.values vsE.reason first_red.toNat dst.toNat v then
        let r' := (rsnsM[v]?.getD 0xFFFFFFFF#32).toNat
        first_red.toNat ≤ r' ∧ r' < dst.toNat ∧ r' < 0x80000000 ∧
        RefInChain arM first_red.toNat dst.toNat r' ∧
        (arM[r' + 2]?.getD 0#32).toNat = (vsE.arena[r0.toNat + 2]?.getD 0#32).toNat ∧
        ∀ j < (vsE.arena[r0.toNat + 2]?.getD 0#32).toNat,
          arM[r' + 3 + j]? = vsE.arena[r0.toNat + 3 + j]?
      else rsnsM[v]?.getD 0xFFFFFFFF#32 = r0) :
    let vsM := ((vsE.set .arena arM).set .scratch_buf scrM).set .reason rsnsM
    ArrLensOk hE sparseCollectArrs vsM ∧
    SweepHdrRel h0 hE vs0 vsM ∧
    CoreWitnessInv F0 F_cur (hE.set_arena_len dst) vsM ∧
    (∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsM.arena dst.toNat) vsM.arena hE.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
          (watchSize vsM.watch_vec l))) ∧
    (∀ l < 2 * h0.cur_vars.toNat,
      ∀ pr ∈ Arena.arenaWatchLargePairs vsM.watch_stk
          (watchOff vsM.watch_vec l) (watchSize vsM.watch_vec l),
        pr.2.toNat < start) ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat arM ∧
    first_red.toNat ∈ arenaClauseRefs arM dst.toNat ∧
    (start < dst.toNat → start ∈ arenaClauseRefs vsM.arena dst.toNat) ∧
    (hE.cur_level = 0#64 →
      new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hE.trail_end.toNat) ∧
        ∃ l < 2 * hE.cur_vars.toNat, vsM.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)) ∧
    (new_unit = true → hE.cur_level = 0#64) ∧
    (0 < hE.cur_level.toNat → new_unit = false ∧ hE.cur_level = h0.cur_level ∧
      vsM.values = vs0.values ∧ vsM.level = vs0.level ∧ vsM.trail = vs0.trail ∧
      vsM.trail_pos = vs0.trail_pos ∧ hE.trail_end = h0.trail_end ∧
      hE.unflushed = h0.unflushed) := by
  dsimp only
  let vsM := ((vsE.set .arena arM).set .scratch_buf scrM).set .reason rsnsM
  have hcap_lt : h0.arena_cap.toNat < 2 ^ 29 := Nat.lt_of_lt_of_le hb0.arena_cap_lt (by decide)
  have hdst_cap : dst.toNat ≤ h0.arena_cap.toNat := Nat.le_trans hdst_al hb0.arena_len_le
  have hst_al : start ≤ h0.arena_len.toNat := Nat.le_trans hst_dst hdst_al
  have hst_cap : start ≤ h0.arena_cap.toNat := Nat.le_trans hst_al hb0.arena_len_le
  have hdst_lt_264 : dst.toNat < 2 ^ 64 := dst.isLt
  have hcmp_rsm := move_red_end_compact_and_rsn (_vs0 := vs0) hwPre hpre_cv hcmpD
    hcmpE_fr hcap_lt harE_l (by rw [← hcapE]; exact harM_l)
    hs_fr hfr_lt hdst_cap hfr_inE hmvE hmvM hpreM hblkM
    (fun hp0 => (hposE hp0).2.2.2.2.2.2.2.2) hrmkE
    (hrelE_ex.cf.cur_vars.trans hpre_cv.symm) hrsnsM
  have hlenM : ArrLensOk hE sparseCollectArrs vsM := by
    have h1 := col_arrLensOk_set hlenE (a := .arena) harM_l
    have h2 := col_arrLensOk_set h1 (a := .scratch_buf) hscrM_l
    refine col_arrLensOk_set h2 (a := .reason) ?_
    change rsnsM.length = expectedArrLen hE .reason
    rw [hrsnM_l]; exact hlenE .reason (by decide)
  have hvsM_unw : ∀ a, a ∉ ([.arena, .scratch_buf, .reason] : List ArrayFieldTag) →
      vsM a = vsE a := fun a ha => by
    dsimp only [vsM]
    rw [ArrVals.get_set_ne _ (a := .reason) (b := a) (fun e => ha (by subst e; decide)) rsnsM,
      ArrVals.get_set_ne _ (a := .scratch_buf) (b := a) (fun e => ha (by subst e; decide)) scrM,
      ArrVals.get_set_ne _ (a := .arena) (b := a) (fun e => ha (by subst e; decide)) arM]
  have hrelM : SweepHdrRel h0 hE vs0 vsM :=
    { hrelE_ex with
      ft_pos := fun hp => (hvsM_unw .frame_trail (by decide)).trans (hrelE_ex.ft_pos hp),
      ll := (hvsM_unw .last_learned (by decide)).trans hrelE_ex.ll,
      unw := fun a ha =>
        (hvsM_unw a (fun hm => ha (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;> decide))).trans (hrelE_ex.unw a ha),
      vals_mono0 := fun h0c l hl hne => by
        have hvsM_v : vsM.values = vsE.values := hvsM_unw .values (by decide)
        rw [hvsM_v]; exact hrelE_ex.vals_mono0 h0c l hl hne }
  have harM_c : arM.length = h0.arena_cap.toNat := by rw [← hcapE]; exact harM_l
  obtain ⟨hcmpSM, hrefSM⟩ := compactRange_of_prefix_agree hcmpS
    (by rw [harE_l]; exact hst_cap) (by rw [harM_c]; exact hst_cap)
    (fun i hi => hpreM i (Nat.lt_of_lt_of_le hi hs_fr))
  have hmwv : vsM.watch_vec = vsE.watch_vec := hvsM_unw .watch_vec (by decide)
  have hmws : vsM.watch_stk = vsE.watch_stk := hvsM_unw .watch_stk (by decide)
  have hltM : ∀ l < 2 * hE.cur_vars.toNat,
      WatchSliceLtOk start F_cur hE.cur_vars.toNat hE.arena_len.toNat vsM.arena
        vsM.watch_stk l (watchOff vsM.watch_vec l) (watchSize vsM.watch_vec l) := by
    intro l hl
    rw [hmwv, hmws]
    refine watchSliceLtOk_relocate (fun r hr hrlt => ?_) (fun _ _ => rfl) (hltE l hl)
    have hrc := compactRange_refs_lt hcmpS
      (by rw [hrelE_ex.cf.arena_len]; exact hst_al) r hr hrlt
    exact (arenaClauseRefs_mono_prefix (by rw [hrelE_ex.cf.arena_len]; exact hst_al)
      hcmpSM.arena r (hrefSM.1 ▸ hrc)).1
  have hst_inM : start < dst.toNat → start ∈ arenaClauseRefs vsM.arena dst.toNat := by
    intro hlt_s
    rcases Nat.lt_or_eq_of_le hs_fr with hsf | rfl
    · have hcf := compactRange_of_prefix_agree hcmpE_fr
        (by rw [harE_l]; exact Nat.le_of_lt (Nat.lt_of_lt_of_le hfr_lt hdst_cap))
        (by rw [harM_c]; exact Nat.le_of_lt (Nat.lt_of_lt_of_le hfr_lt hdst_cap)) hpreM
      have href_e := compactRange_refs_lt hcmpE_fr (Nat.le_of_lt hfr_lt) start (hst_inE hlt_s) hsf
      exact (arenaClauseRefs_mono_prefix (Nat.le_of_lt hfr_lt)
        hcf.1.arena start (hcf.2.1 ▸ href_e)).1
    · exact hcmp_rsm.2.1
  have hlayM : WatchStackLayout hE.cur_vars.toNat hE.wlen.toNat vsM.watch_vec vsM.watch_stk := by
    rw [hmwv, hmws]; exact hlayE
  have hwEndM : CoreWitnessInv F0 F_cur (hE.set_arena_len dst) vsM := by
    have hsw := sweep_end_witness hwPre hrelM hpre_cl hpre_cv
      hpre_al hpre_ft hpre_inc (fun _ => hrelM.cf.dense_mode.trans hdm0) hcmp_rsm.1 hcmpSM
      hlayM hltM hst_dst hst_al hdst_lt_264
      (fun hc0 => by
        have hwE0 : CoreWitnessInv F0 F_cur (hE.set_arena_len dst) vsE := by
          have h := (hrootE hc0).1; rw [BitVec.ofNat_toNat] at h; exact h
        have hwatM : ModeWatchesInv F_cur hE.cur_vars.toNat dst.toNat
            hE.wlen.toNat hE.dense_mode vsM.arena vsM.watch_vec vsM.watch_stk := by
          unfold ModeWatchesInv
          rw [ite_eq_left (hrelM.cf.dense_mode.trans hdm0)]
          refine ⟨hlayM, fun l hl => watchSliceLtOk_to_watch (watchSliceLtOk_relocate
            (fun r hr hrlt => ?_) (fun _ _ => rfl) (hltM l hl))⟩
          have h1 := compactRange_refs_lt hcmpSM (by rw [hrelM.cf.arena_len]; exact hst_al)
            r hr hrlt
          exact (arenaClauseRefs_mono_prefix hst_dst hcmpSM.arena r h1).1
        have hrsn0 : ∀ v < hE.cur_vars.toNat,
            vsE.reason[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
            vsM.reason[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := fun v hv hff => by
          have hnl : ¬ MoveLiveRsn vsE.arena vsE.values vsE.reason first_red.toNat dst.toNat v :=
            fun hlv =>
              Nat.not_lt.mpr (Nat.le_trans hdst_cap
                (Nat.le_trans (Nat.le_of_lt hb0.arena_cap_lt) (by decide)))
                (hff ▸ hlv.2.1)
          have hsp := hrsnsM v hv
          rw [ite_eq_right hnl] at hsp
          change rsnsM[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
          rw [hsp, hff]
        exact coreWitnessInv_zero_upd (hL := hE) hwE0 hc0 rfl rfl rfl rfl hdst_lt_264
          (hvsM_unw .values (by decide)) (hvsM_unw .level (by decide))
          (hvsM_unw .trail (by decide)) (hvsM_unw .trail_pos (by decide))
          (hvsM_unw .frame_trail (by decide)) hrsn0
          (by
            change ArenaClausesInv F_cur hE.cur_vars.toNat dst.toNat vsM.arena
            rw [hrelE_ex.cf.cur_vars]; exact hcmp_rsm.1.arena) hcmp_rsm.1.srch_ok hwatM)
      (fun hp0 => by
        obtain ⟨_, hclE, hv, hl, ht, htp, hte, _, _⟩ := hposE hp0
        have hp0' : 0 < h0.cur_level.toNat := Nat.lt_of_lt_of_le hp0 hrelE_ex.cl_le
        obtain ⟨hpv, hpl, hpt, hptp, hpte⟩ := hpre_pos hp0'
        exact ⟨hclE, (hvsM_unw .values (by decide)).trans (hv.trans hpv.symm),
          (hvsM_unw .level (by decide)).trans (hl.trans hpl.symm),
          (hvsM_unw .trail (by decide)).trans (ht.trans hpt.symm),
          (hvsM_unw .trail_pos (by decide)).trans (htp.trans hptp.symm),
          hte.trans hpte.symm, hcmp_rsm.2.2 hp0⟩)
    rw [BitVec.ofNat_toNat] at hsw; exact hsw
  have hwokM : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsM.arena dst.toNat) vsM.arena hE.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
          (watchSize vsM.watch_vec l)) := by
    change ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs arM dst.toNat) arM hE.oom h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
          (watchSize vsM.watch_vec l))
    rw [hmwv, hmws, hrelE_ex.oom_eq]
    have hwok_st := sc_watchLargePairsOk_of_prefix hcmpS (Nat.le_refl _)
      (by rw [harE_l]; exact hst_cap) (by rw [harM_c]; exact hst_cap)
      (fun i hi => hpreM i (Nat.lt_of_lt_of_le hi hs_fr)) hwokE
    exact sc_watchLargePairsOk_mono_refs hcmpSM hst_dst hwok_st
  have hltM_out : ∀ l < 2 * h0.cur_vars.toNat,
      ∀ pr ∈ Arena.arenaWatchLargePairs vsM.watch_stk
          (watchOff vsM.watch_vec l) (watchSize vsM.watch_vec l),
        pr.2.toNat < start := fun l hl pr hpr => by
    rw [hmwv, hmws] at hpr
    exact sc_wlp_lt_of_watchSliceLtOk (hltE l (by rw [hrelE_ex.cf.cur_vars]; exact hl)) pr hpr
  exact ⟨hlenM, hrelM, hwEndM, hwokM, hltM_out, hcmp_rsm.1, hcmp_rsm.2.1, hst_inM,
    fun hc0 hnu => by
      obtain ⟨hte, l, hl_lt, hv1, hv0⟩ := (hrootE hc0).2 hnu
      have hvsM_v : vsM.values = vsE.values := hvsM_unw .values (by decide)
      exact ⟨hte, l, hl_lt, by rw [hvsM_v]; exact hv1, hv0⟩,
    hnu_rootE, fun hp0 => by
      obtain ⟨hnu, hclE, hv, hl, ht, htp, hte, hu, _⟩ := hposE hp0
      exact ⟨hnu, hclE, (hvsM_unw .values (by decide)).trans hv,
        (hvsM_unw .level (by decide)).trans hl,
        (hvsM_unw .trail (by decide)).trans ht,
        (hvsM_unw .trail_pos (by decide)).trans htp, hte, hu⟩⟩

private def PostClrInv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 hPre : FullHdr) (vs0 vsPre : ArrVals) (R : Mem 64 → Prop) (start : Nat)
    (dst first_red : BitVec 64) (at_root unsat new_unit : Bool) (mC : Mem 64) : Prop :=
  ∃ (hC : FullHdr) (vsC : ArrVals) (rwC : Nat),
    DenseHdrBounds hC ∧ ArrLensOk hC sparseCollectArrs vsC ∧
    SweepHdrRel h0 (hC.set_oom h0.oom) vs0 vsC ∧
    (hC.oom = h0.oom ∨ (hC.cur_level = 0#64 ∧ hC.oom = 1#64)) ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsC.arena ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start start vsC.arena ∧
    WatchStackLayout hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
    (∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena vsC.watch_stk l
        (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l)) ∧
    (∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsC.arena start) vsC.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
          (watchSize vsC.watch_vec l))) ∧
    (start < dst.toNat → start ∈ arenaClauseRefs vsC.arena dst.toNat) ∧
    SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwC hPre.trail_end.toNat
      vsPre.trail vsC.reason vsC.arena vsC.values hC.cur_level.toNat first_red ∧
    (unsat = true → hC.cur_level = 0#64) ∧
    (at_root = true → hC.cur_level = 0#64) ∧
    (hC.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hC.trail_end.toNat) ∧
        ∃ l < 2 * hC.cur_vars.toNat, vsC.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8))) ∧
    (new_unit = true → hC.cur_level = 0#64) ∧
    (0 < hC.cur_level.toNat → new_unit = false ∧ hC.cur_level = h0.cur_level ∧
      vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.trail = vs0.trail ∧
      vsC.trail_pos = vs0.trail_pos ∧ hC.trail_end = h0.trail_end ∧
      hC.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat
        dst.toNat vsPre.trail vsPre.reason vsPre.arena vsC.reason vsC.arena vsPre.level
        vsPre.values) ∧
    (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs vsC ⋆ R) mC

private theorem postSweep_clr_to_moveInv
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hC : FullHdr} {vs0 vsPre vsC : ArrVals} {R : Mem 64 → Prop}
    {start pre_garb : Nat} {dst first_red : BitVec 64}
    {use_first_red unsat new_unit : Bool}
    (hb0 : DenseHdrBounds h0) (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hpre_cv : hPre.cur_vars = h0.cur_vars) (hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_cl : hPre.cur_level = h0.cur_level) (hpre_inc : hPre.inconsistent = h0.inconsistent)
    (hpre_ft : vsPre.frame_trail = vs0.frame_trail) (hdm0 : h0.dense_mode = 0#64)
    (hpre_pos : 0 < h0.cur_level.toNat → vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      vsPre.trail = vs0.trail ∧ vsPre.trail_pos = vs0.trail_pos ∧ hPre.trail_end = h0.trail_end)
    (hst_dst : start ≤ dst.toNat) (hdst_al : dst.toNat ≤ h0.arena_len.toNat)
    (hpg_dst : pre_garb ≤ dst.toNat)
    (hpg_0 : use_first_red = false → h0.cur_level = 0#64 → pre_garb = 0)
    (hunsat_F0 : unsat = true → F0.Unsat)
    (hbC : DenseHdrBounds hC) (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hrelC : SweepHdrRel h0 (hC.set_oom h0.oom) vs0 vsC)
    (hoomC : hC.oom = h0.oom ∨ (hC.cur_level = 0#64 ∧ hC.oom = 1#64))
    (hcmpCS : CompactRangeOk F_cur h0.cur_vars.toNat start start vsC.arena)
    (hlayC : WatchStackLayout hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk)
    (hltC : ∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena vsC.watch_stk l
        (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l))
    (hwokC : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsC.arena start) vsC.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
          (watchSize vsC.watch_vec l)))
    (hunsatC : unsat = true → hC.cur_level = 0#64)
    (hrootC : hC.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hC.trail_end.toNat) ∧
        ∃ l < 2 * hC.cur_vars.toNat, vsC.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)))
    (hnu_rootC : new_unit = true → hC.cur_level = 0#64)
    (hposC : 0 < hC.cur_level.toNat → new_unit = false ∧ hC.cur_level = h0.cur_level ∧
      vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.trail = vs0.trail ∧
      vsC.trail_pos = vs0.trail_pos ∧ hC.trail_end = h0.trail_end ∧
      hC.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat
        dst.toNat vsPre.trail vsPre.reason vsPre.arena vsC.reason vsC.arena vsPre.level
        vsPre.values)
    (arL : List (BitVec 32)) (mL : Mem 64)
    (harL_l : arL.length = h0.arena_cap.toNat)
    (hpre_s : ∀ i < start, arL[i]? = vsC.arena[i]?)
    (hcmpL : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat arL)
    (hstL : start < dst.toNat → start ∈ arenaClauseRefs arL dst.toNat)
    (hrmL : 0 < hC.cur_level.toNat →
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat
        dst.toNat vsPre.trail vsPre.reason vsPre.arena vsC.reason arL vsPre.level vsPre.values)
    (hfrL : FirstReducibleOk dst.toNat first_red arL)
    (hmL : (Eq ((hC.set_first_reducible first_red).At hp) ⋆
      ArrSet (hC.set_first_reducible first_red) sparseCollectArrs (vsC.set .arena arL) ⋆ R) mL) :
    PostMoveInv hp F0 F_cur h0 vs0 R start dst first_red pre_garb use_first_red unsat
      new_unit mL := by
  have hst_al : start ≤ h0.arena_len.toNat := Nat.le_trans hst_dst hdst_al
  have hst_cap : start ≤ h0.arena_cap.toNat := Nat.le_trans hst_al hb0.arena_len_le
  have hdst_lt_264 : dst.toNat < 2 ^ 64 := dst.isLt
  have hcapC : hC.arena_cap = h0.arena_cap :=
    (cfgEq_fields (hrelC.cf.cfg.trans (by
      change (hC.set_oom h0.oom).cfg = hC.cfg; exact set_oom_cfg_eq hC h0.oom))).1.symm
  have halC : hC.arena_len = h0.arena_len := by cases hC; exact hrelC.cf.arena_len
  have hcvC : hC.cur_vars = h0.cur_vars := by cases hC; exact hrelC.cf.cur_vars
  have harC_l : vsC.arena.length = h0.arena_cap.toNat := by
    rw [← hcapC]; exact hlenC .arena (by decide)
  have harL_c : arL.length = hC.arena_cap.toNat := by rw [hcapC]; exact harL_l
  let vsL := vsC.set .arena arL
  have hlenL : ArrLensOk hC sparseCollectArrs vsL := arrLensOk_sparse_set_arena hlenC harL_c
  have hrelL : SweepHdrRel h0 (hC.set_oom h0.oom) vs0 vsL :=
    { hrelC with
      ft_pos := fun hp =>
        (ArrVals.get_set_ne vsC (a := .arena) (b := .frame_trail) (by decide) arL).trans
          (hrelC.ft_pos hp),
      ll := (ArrVals.get_set_ne vsC (a := .arena) (b := .last_learned) (by decide) arL).trans
        hrelC.ll,
      unw := fun a ha => (ArrVals.get_set_ne vsC (a := .arena) (b := a)
        (fun h => ha (h ▸ by decide)) arL).trans (hrelC.unw a ha),
      vals_mono0 := fun h0c l hl => hrelC.vals_mono0 h0c l hl }
  obtain ⟨hcmpSL, href_s⟩ := compactRange_of_prefix_agree hcmpCS
    (by rw [harC_l]; exact hst_cap) (by rw [harL_l]; exact hst_cap) hpre_s
  have hltL : ∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsL.arena
        vsL.watch_stk l (watchOff vsL.watch_vec l)
        (watchSize vsL.watch_vec l) := fun l hl => by
    change WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat arL
      vsC.watch_stk l (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l)
    refine watchSliceLtOk_relocate (fun r hr hrlt => ?_) (fun _ _ => rfl) (hltC l hl)
    have hrc := compactRange_refs_lt hcmpCS (by rw [halC]; exact hst_al) r hr hrlt
    exact (arenaClauseRefs_mono_prefix (by rw [halC]; exact hst_al) hcmpSL.arena r
      (href_s.1 ▸ hrc)).1
  have hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)) :=
    sc_watchLargePairsOk_of_prefix hcmpCS (Nat.le_refl _)
      (by rw [harC_l]; exact hst_cap)
      (by rw [show vsL.arena = arL from rfl, harL_l]; exact hst_cap) hpre_s hwokC
  have hwokL_dst : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena dst.toNat) vsL.arena hC.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)) := by
    have hw0 := sc_watchLargePairsOk_mono_refs hcmpSL hst_dst hwokL
    intro l hl; refine ⟨(hw0 l hl).1, fun pr hpr => ?_⟩
    have hpr0 := (hw0 l hl).2 pr hpr
    refine ⟨hpr0.1, hpr0.2.1, fun hCc hng => hpr0.2.2 ?_ hng⟩
    rcases hoomC with h | ⟨_, h1⟩
    · exact h ▸ hCc
    · rw [h1] at hCc; exact absurd hCc (by decide)
  have hltL_out : ∀ l < 2 * h0.cur_vars.toNat,
      ∀ pr ∈ Arena.arenaWatchLargePairs vsL.watch_stk
          (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l),
        pr.2.toNat < start := fun l hl pr hpr =>
    sc_wlp_lt_of_watchSliceLtOk (hltL l (by rw [hcvC]; exact hl)) pr hpr
  have hwEndL : CoreWitnessInv F0 F_cur (hC.set_arena_len dst) vsL := by
    by_cases hC_pos : 0 < hC.cur_level.toNat
    · have hom_eq : hC.oom = h0.oom := by
        rcases hoomC with h | ⟨hc0, _⟩
        · exact h
        · rw [hc0] at hC_pos; exact absurd hC_pos (Nat.lt_irrefl _)
      have hrelL_ex := sweepHdrRel_of_set_oom hom_eq hrelL
      have hsw := sweep_end_witness hwPre hrelL_ex hpre_cl hpre_cv
        hpre_al hpre_ft hpre_inc (fun _ => hrelL_ex.cf.dense_mode.trans hdm0) hcmpL hcmpSL
        hlayC hltL hst_dst hst_al hdst_lt_264
        (fun hc0 => by rw [hc0] at hC_pos; exact absurd hC_pos (Nat.lt_irrefl _))
        (fun hp0' => by
          obtain ⟨_, hclC, hv, hl, ht, htp, hte, _, _⟩ := hposC hp0'
          obtain ⟨hpv, hpl, hpt, hptp, hpte⟩ :=
            hpre_pos (Nat.lt_of_lt_of_le hp0' hrelL_ex.cl_le)
          exact ⟨hclC, by change vsC.values = _; rw [hv, hpv],
            by change vsC.level = _; rw [hl, hpl], by change vsC.trail = _; rw [ht, hpt],
            by change vsC.trail_pos = _; rw [htp, hptp], hte.trans hpte.symm, hrmL hp0'⟩)
      rw [BitVec.ofNat_toNat] at hsw; exact hsw
    · have hC_cl0 : hC.cur_level = 0#64 := BitVec.eq_of_toNat_eq (Nat.eq_zero_of_not_pos hC_pos)
      have hwC0 : CoreWitnessInv F0 F_cur (hC.set_arena_len dst) vsC := by
        have h := (hrootC hC_cl0).1; rw [BitVec.ofNat_toNat] at h; exact h
      have hwatL : ModeWatchesInv F_cur hC.cur_vars.toNat dst.toNat
          hC.wlen.toNat hC.dense_mode vsL.arena vsL.watch_vec vsL.watch_stk := by
        unfold ModeWatchesInv
        have hdmC : hC.dense_mode = 0#64 := by
          have h1 := hrelC.cf.dense_mode; cases hC; exact h1.trans hdm0
        rw [ite_eq_left hdmC]
        refine ⟨hlayC, fun l hl => watchSliceLtOk_to_watch (watchSliceLtOk_relocate
          (fun r hr hrlt => ?_) (fun _ _ => rfl) (hltL l hl))⟩
        have h1 := compactRange_refs_lt hcmpSL (by rw [halC]; exact hst_al) r hr hrlt
        exact (arenaClauseRefs_mono_prefix hst_dst hcmpSL.arena r h1).1
      have hupd := coreWitnessInv_zero_upd (hL := hC) (vsL := vsL) hwC0 hC_cl0 rfl rfl rfl rfl
          hdst_lt_264 rfl rfl rfl rfl rfl (fun _ _ hff => hff)
          (by change ArenaClausesInv F_cur hC.cur_vars.toNat dst.toNat arL
              rw [hcvC]; exact hcmpL.arena)
          hcmpL.srch_ok hwatL
      rw [BitVec.ofNat_toNat] at hupd; exact hupd
  exact ⟨hpg_dst, hpg_0, hC, vsL, hbC, hlenL, hrelL, hoomC,
    fun hu => ⟨hunsatC hu, hunsat_F0 hu⟩, hwEndL, hwokL_dst, hltL_out, hcmpL, hstL,
    fun hc0 hnu => (hrootC hc0).2 hnu, hnu_rootC, fun hp0 => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := hposC hp0
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hfrL, hmL⟩

private theorem postSweep_clr_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp arPtr : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hC : FullHdr} {vs0 vsPre vsC : ArrVals} {R : Mem 64 → Prop}
    {start rwC pre_garb : Nat} {dst first_red : BitVec 64}
    {use_first_red unsat new_unit : Bool} {Js_ex : Cont []} {mC1 : Mem 64}
    (harPtr : arPtr = h0.arena) (hb0 : DenseHdrBounds h0)
    (hdst_cap : dst.toNat ≤ h0.arena_cap.toNat)
    (_hcapC : hC.arena_cap = h0.arena_cap) (harC_l : vsC.arena.length = h0.arena_cap.toNat)
    (hrelC : SweepHdrRel h0 (hC.set_oom h0.oom) vs0 vsC)
    (hcmpCD : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsC.arena)
    (hst_inC : start < dst.toNat → start ∈ arenaClauseRefs vsC.arena dst.toNat)
    (hfrC : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwC hPre.trail_end.toNat
      vsPre.trail vsC.reason vsC.arena vsC.values hC.cur_level.toNat first_red)
    (hrmC : 0 < hC.cur_level.toNat →
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat
        dst.toNat vsPre.trail vsPre.reason vsPre.arena vsC.reason vsC.arena vsPre.level
        vsPre.values)
    (hfr_lt : first_red.toNat < dst.toNat)
    (hmC1 : (Eq ((hC.set_first_reducible first_red).At hp) ⋆
      ArrSet (hC.set_first_reducible first_red) sparseCollectArrs vsC ⋆ R) mC1)
    (hclr_pre : ∀ (arL : List (BitVec 32)) (mL : Mem 64),
      arL.length = h0.arena_cap.toNat → (∀ i < start, arL[i]? = vsC.arena[i]?) →
      CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat arL →
      (start < dst.toNat → start ∈ arenaClauseRefs arL dst.toNat) →
      (0 < hC.cur_level.toNat →
        SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat
          dst.toNat vsPre.trail vsPre.reason vsPre.arena vsC.reason arL vsPre.level vsPre.values) →
      FirstReducibleOk dst.toNat first_red arL →
      (Eq ((hC.set_first_reducible first_red).At hp) ⋆
        ArrSet (hC.set_first_reducible first_red) sparseCollectArrs (vsC.set .arena arL) ⋆ R) mL →
      PostMoveInv hp F0 F_cur h0 vs0 R start dst first_red pre_garb use_first_red unsat
        new_unit mL)
    (hJs_ex : ∀ (x : Tup Val []) (mM : Mem 64),
      PostMoveInv hp F0 F_cur h0 vs0 R start dst first_red pre_garb use_first_red unsat
        new_unit mM → wp Γ Q X (Expr.jump Js_ex x) mM) :
    wp Γ Q X
      (Expr.group
        (fun (Js_2 : Tup Cont [[i64]]) =>
          Blocks.cons (fun p => postSweepClrBody arPtr dst Js_ex Js_2.fst p) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var first_red, ())) mC1 := by
  let hC1 := hC.set_first_reducible first_red
  cases hfrC with
  | none heq => exact absurd (heq ▸ hfr_lt) (sc_not_lt_ff64 hdst_cap hb0.arena_cap_lt)
  | some hsome =>
    obtain ⟨hs_fr, _, _, _, hmvC, hfr_inC, _⟩ := hsome
    have hC1_ar_eq : hC1.arena = arPtr := by
      have hc1_c : hC1.CfgEq hC := rfl
      have hco_c : (hC.set_oom h0.oom).CfgEq hC := set_oom_cfg_eq hC h0.oom
      exact (cfgEq_fields ((hc1_c.trans hco_c.symm).trans hrelC.cf.cfg.symm)).2.1.trans harPtr.symm
    have hmC_carve : (array (t := i32) arPtr vsC.arena ⋆
        (Eq (hC1.At hp) ⋆
          ArrSet hC1 (sparseCollectArrs.filter (· ∉ ([.arena] : List ArrayFieldTag))) vsC ⋆
          R)) mC1 := by
      have hc := sc_carve_one .arena (by decide) hmC1
      dsimp only [ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get] at hc
      rwa [hC1_ar_eq] at hc
    refine wp_while_state (fun cp : Nat => (BitVec.ofNat 64 cp, PUnit.unit))
      (fun cp => dst.toNat - cp)
      (fun cp mL =>
        first_red.toNat ≤ cp ∧ cp ≤ dst.toNat ∧
        ∃ (arL : List (BitVec 32)) (rwRem : Nat),
          arL.length = h0.arena_cap.toNat ∧
          (∀ i < first_red.toNat, arL[i]? = vsC.arena[i]?) ∧
          (∀ i, cp ≤ i → i < dst.toNat → arL[i]? = vsC.arena[i]?) ∧
          MoveRangeChain vsC.arena cp dst.toNat rwRem ∧
          CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat arL ∧
          (0 < hC.cur_level.toNat →
            SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat
              hPre.arena_len.toNat dst.toNat vsPre.trail vsPre.reason vsPre.arena
              vsC.reason arL vsPre.level vsPre.values) ∧
          arenaClauseRefs arL dst.toNat = arenaClauseRefs vsC.arena dst.toNat ∧
          (cp < dst.toNat → cp ∈ arenaClauseRefs arL dst.toNat) ∧
          (array (t := i32) arPtr arL ⋆
            (Eq (hC1.At hp) ⋆
              ArrSet hC1 (sparseCollectArrs.filter (· ∉ ([.arena] : List ArrayFieldTag))) vsC ⋆
              R)) mL)
      (fun _ hLoop => head_wp_jump rfl rfl <| by
        dsimp only [vals, Arg.val]
        rw [show first_red = BitVec.ofNat 64 first_red.toNat from
          (BitVec.ofNat_toNat 64 first_red).symm]
        exact hLoop first_red.toNat mC1 ⟨Nat.le_refl _, Nat.le_of_lt hfr_lt,
          vsC.arena, rwC, harC_l, fun _ _ => rfl, fun _ _ _ => rfl, hmvC,
          hcmpCD, hrmC, rfl, fun _ => hfr_inC, hmC_carve⟩) ?_
    intro _ cp mL ⟨hfr_cp, hcp_le, arL, rwRem, harL_l, hpreL, htailL, hmvRem,
        hcmpL, hrmL, hrefsL, hcp_inL, hmL⟩ hLoop
    rw [Blocks.get_here]; unfold postSweepClrBody; dsimp only
    have hcp_lt64 : cp < 2 ^ 64 := Nat.lt_of_le_of_lt hcp_le dst.isLt
    have hcp_tn : (BitVec.ofNat 64 cp).toNat = cp := Nat.mod_eq_of_lt hcp_lt64
    refine sc_jnz_ult rfl rfl (fun hcp_lt_bv => ?_) (fun hdst_le_bv => ?_)
    · have hcp_lt : cp < dst.toNat := hcp_tn ▸ hcp_lt_bv
      have hcp_in' := hcp_inL hcp_lt
      have h3 := moveRangeChain_three_le hmvRem hcp_lt
      have hcp_bd : cp < arL.length := harL_l.symm ▸ Nat.lt_of_lt_of_le hcp_lt hdst_cap
      have hcp2_lt : cp + 2 < dst.toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) cp) h3
      have hcp2_bd : cp + 2 < arL.length := harL_l.symm ▸ Nat.lt_of_lt_of_le hcp2_lt hdst_cap
      have hcp2_tn : (BitVec.ofNat 64 cp + 2#64).toNat = cp + 2 := by
        rw [show BitVec.ofNat 64 cp + 2#64 = BitVec.ofNat 64 (cp + 2) from
            (BitVec.ofNat_add cp 2).symm,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hcp2_lt (Nat.le_of_lt dst.isLt))]
      have hstep := nonroot_clear_rsn_step (hE := hC) hs_fr hfr_cp hcp_lt
        hdst_cap harL_l harC_l hpreL htailL hmvRem hcmpL hrmL hrefsL hcp_in' rfl
      rcases hstep with ⟨h1, h2, h3', h4, h5, ⟨rwR', h6⟩, h7, h8, h9, h10⟩
      refine head_wp_add rfl rfl <| sc_ld32 hcp2_tn hcp2_bd hmL <|
        head_wp_mul rfl rfl <| head_wp_add rfl rfl <| sc_ld32 hcp_tn hcp_bd hmL <|
        head_wp_not_bits rfl <| head_wp_and rfl rfl <|
        sc_st32_at rfl hcp_tn hcp_bd hmL fun m' hm' =>
        head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
        head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
      have hcp3sz_lt64 : cp + 3 + (arL[cp + 2]'hcp2_bd).toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt h2 dst.isLt
      have hcp3_lt64 : cp + 3 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hcp3sz_lt64
      have hcp_nxt : BitVec.ofNat 64 cp + 3 + (arL[cp + 2]'hcp2_bd).setWidth 64 =
          BitVec.ofNat 64 (cp + 3 + (arL[cp + 2]'hcp2_bd).toNat) := BitVec.eq_of_toNat_eq <| by
        have hcp3_tn : (BitVec.ofNat 64 cp + 3).toNat = cp + 3 := by
          rw [show BitVec.ofNat 64 cp + 3 = BitVec.ofNat 64 (cp + 3) from
              (BitVec.ofNat_add cp 3).symm,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcp3_lt64]
        rw [BitVec.toNat_add, hcp3_tn, Lib.BvIndex.bv32_zext64_toNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcp3sz_lt64]
      dsimp only [vals, Arg.val]; rw [hcp_nxt]
      exact hLoop (cp + 3 + (arL[cp + 2]'hcp2_bd).toNat) m'
        (sc_sub_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
          (Nat.le_add_right _ _)) h2)
        ⟨h1, h2, arL.set cp (arL[cp]'hcp_bd &&& ~~~0x00200000#32), rwR', h3', h4, h5, h6, h7, h8,
          h9, h10, hm'⟩
    · have hcp_eq : cp = dst.toNat := Nat.le_antisymm hcp_le (hcp_tn ▸ hdst_le_bv)
      subst hcp_eq
      have hstL : start < dst.toNat → start ∈ arenaClauseRefs arL dst.toNat :=
        fun hlt_s => hrefsL.symm ▸ hst_inC hlt_s
      have hm_pk : (Eq (hC1.At hp) ⋆ ArrSet hC1 sparseCollectArrs (vsC.set .arena arL) ⋆ R) mL :=
        sc_pack_one .arena arL (by decide)
          (by change (array (t := i32) hC1.arena arL ⋆ _) mL; rw [hC1_ar_eq]; exact hmL)
      exact hJs_ex () mL (hclr_pre arL mL harL_l
        (fun i hi => hpreL i (Nat.lt_of_lt_of_le hi hs_fr)) hcmpL hstL hrmL
        (Or.inr (hrefsL.symm ▸ hfr_inC)) hm_pk)

public theorem postSweep_wp (Γ : Env)
    (hMoveRed : Γ.Has "kissat_move_redundant_clauses_to_end" moveEndSpec)
    (hRewatch : Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec)
    (hp arPtr : BitVec 64) (mE : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 hPre : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs0 vsPre : ArrVals)
    (R : Mem 64 → Prop) (start : Nat) (dst first_red irred redd : BitVec 64)
    (pre_garb : Nat) (use_first_red at_root has_iar unsat new_unit : Bool) (harPtr : arPtr =
        h0.arena)
    (hb0 : DenseHdrBounds h0) (hcap_b : h0.scratch_cap.toNat < dimacsBound)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_cv : hPre.cur_vars = h0.cur_vars)
    (hpre_al : hPre.arena_len = h0.arena_len) (hpre_cl : hPre.cur_level = h0.cur_level)
    (hpre_inc : hPre.inconsistent = h0.inconsistent) (hpre_ft : vsPre.frame_trail = vs0.frame_trail)
    (hdm0 : h0.dense_mode = 0#64)
    (hpre_pos : 0 < h0.cur_level.toNat → vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      vsPre.trail = vs0.trail ∧ vsPre.trail_pos = vs0.trail_pos ∧ hPre.trail_end = h0.trail_end)
    (hexit : SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst first_red irred redd pre_garb
      use_first_red at_root has_iar unsat new_unit mE)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SparseCollectHdrFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' sparseCollectArrs vs' →
      (∀ a, a ∉ sparseCollectArrs → vs' a = vs0 a) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.arena_garbage.toNat ≤ h'.arena_len.toNat →
      (use_first_red = false → h0.cur_level = 0#64 → h'.arena_garbage = 0#64) →
      h'.cur_level.toNat ≤ h0.cur_level.toNat →
      (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) →
      (0 < h'.cur_level.toNat → r ≠ 1#64 ∧ r ≠ 2#64 ∧ h'.cur_level = h0.cur_level ∧
        vs'.values = vs0.values ∧ vs'.level = vs0.level ∧ vs'.trail = vs0.trail ∧
        vs'.trail_pos = vs0.trail_pos ∧ h'.trail_end = h0.trail_end ∧
        h'.unflushed = h0.unflushed) →
      (h0.cur_level = 0#64 → h0.trail_end.toNat ≤ h'.trail_end.toNat) →
      (r = 1#64 → h'.cur_level = 0#64 ∧
        (h0.cur_level = 0#64 → h0.trail_end.toNat < h'.trail_end.toNat)) →
      (h0.cur_level = 0#64 → ∀ l < 2 * h0.cur_vars.toNat,
        vs0.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs0.values[l]?) →
      (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
        vs'.values[l]?.getD 0#8 = 1#8 ∧
        (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)) →
      (r = 2#64 → F0.Unsat) → (r = 3#64 → h'.oom ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (postSweepAst hp arPtr (BitVec.ofNat 64 start) dst first_red (BitVec.ofNat 64 pre_garb) irred
        redd at_root has_iar unsat new_unit) mE := by
  unfold postSweepAst
  obtain ⟨hst_dst, hdst_al, hpg_le, hpg_0, _hhas_iar, hunsat_F0, hE, vsE, rwE, hbE, hlenE, hrelE,
    hoomE, hcmpD, hcmpS, hlayE, hltE, hwokE, hst_inE, hfrE, hunsat_cl0, hat_rootE, hrootE,
    hnu_rootE, hposE, hmE⟩ := hexit
  have hdst_cap : dst.toNat ≤ h0.arena_cap.toNat := Nat.le_trans hdst_al hb0.arena_len_le
  have hdk : 0 < start → hE.dense_mode = 0#64 := fun _ => hrelE.cf.dense_mode.trans hdm0
  have hst_al : start ≤ h0.arena_len.toNat := Nat.le_trans hst_dst hdst_al
  have hdst_lt_264 : dst.toNat < 2 ^ 64 := dst.isLt
  have hpg_dst : pre_garb ≤ dst.toNat := Nat.le_trans hpg_le hst_dst
  refine wp_join_state (fun _ : BitVec 64 => PUnit.unit)
    (fun fredOut mM => PostMoveInv hp F0 F_cur h0 vs0 R start dst fredOut pre_garb use_first_red
      unsat new_unit mM)
    (fun _ fredOut mM hpostM => by
      rw [Blocks.get_here]
      exact postMoveJoin_wp Γ hRewatch hp mM Q X h0 F0 F_cur vs0 R start dst fredOut irred redd
        pre_garb use_first_red unsat new_unit hb0 hdm0 hst_dst hdst_al hpostM hQ) ?_
  intro Js hJs
  refine wp_join_state (fun _ : Unit => ())
    (fun _ mC => PostClrInv hp F0 F_cur h0 hPre vs0 vsPre R start dst first_red at_root unsat
      new_unit mC) ?_ ?_
  · rintro _ ⟨⟩ mC hclrC
    rw [Blocks.get_here]; dsimp only [PostClrInv] at hclrC
    obtain ⟨hC, vsC, rwC, hbC, hlenC, hrelC, hoomC, hcmpCD, hcmpCS, hlayC, hltC,
      hwokC, hst_inC, hfrC, hunsatC, hat_rootC, hrootC, hnu_rootC, hposC, hmC⟩ := hclrC
    have hcapC : hC.arena_cap = h0.arena_cap :=
      (cfgEq_fields (hrelC.cf.cfg.trans (by
        change (hC.set_oom h0.oom).cfg = hC.cfg; exact set_oom_cfg_eq hC h0.oom))).1.symm
    have harC_l : vsC.arena.length = h0.arena_cap.toNat := by
      rw [← hcapC]; exact hlenC .arena (by decide)
    have hclr_pre := postSweep_clr_to_moveInv (hp := hp) (R := R) (first_red := first_red)
      hb0 hwPre hpre_cv hpre_al hpre_cl hpre_inc hpre_ft hdm0 hpre_pos hst_dst hdst_al hpg_dst
      hpg_0 hunsat_F0 hbC hlenC hrelC hoomC hcmpCS hlayC hltC hwokC hunsatC hrootC hnu_rootC
      hposC
    refine sc_st_hdr (by decide) hC.slice_first_reducible (hC.set_first_reducible_toBytes first_red)
      (sc_f1 hmC) fun mC1 hmC1 => ?_
    have hmC1' : (Eq ((hC.set_first_reducible first_red).At hp) ⋆
        ArrSet (hC.set_first_reducible first_red) sparseCollectArrs vsC ⋆ R) mC1 := by
      rw [ArrSet.congr_hdr (h := hC.set_first_reducible first_red) (h' := hC) rfl]
      exact sc_u1 hmC1
    refine wp_join_state (fun _ : Unit => ())
      (fun _ mM => PostMoveInv hp F0 F_cur h0 vs0 R start dst first_red pre_garb
        use_first_red unsat new_unit mM)
      (fun _ _ mM hM => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs first_red mM hM))
      (fun Js_ex hJs_ex => ?_)
    have hvs_id : vsC.set .arena vsC.arena = vsC := by cases vsC; rfl
    have hfrC_ok : FirstReducibleOk dst.toNat first_red vsC.arena := by
      cases hfrC with
      | none heq => exact Or.inl heq
      | some hs => exact Or.inr hs.2.2.2.2.2.1
    refine head_wp_jnz rfl
      (fun hat_t => head_wp_jump rfl rfl (hJs_ex () mC1 (hclr_pre vsC.arena mC1 harC_l
        (fun _ _ => rfl) hcmpCD hst_inC
        (fun hp0 => by rw [hat_rootC hat_t] at hp0; exact absurd hp0 (Nat.lt_irrefl _))
        hfrC_ok (hvs_id.symm ▸ hmC1'))))
      (fun _ => sc_jnz_ult rfl rfl
        (fun hfr_lt => postSweep_clr_loop_wp harPtr hb0 hdst_cap hcapC harC_l hrelC hcmpCD
          hst_inC hfrC (fun hp0 => (hposC hp0).2.2.2.2.2.2.2.2) hfr_lt hmC1' hclr_pre
          (fun _ mM hM => head_wp_jump rfl rfl (hJs_ex () mM hM)))
        (fun _ => head_wp_jump rfl rfl (hJs_ex () mC1 (hclr_pre vsC.arena mC1 harC_l
          (fun _ _ => rfl) hcmpCD hst_inC (fun hp0 => (hposC hp0).2.2.2.2.2.2.2.2)
          hfrC_ok (hvs_id.symm ▸ hmC1')))))
  · intro Js_1 hJs1
    have hClr : PostClrInv hp F0 F_cur h0 hPre vs0 vsPre R start dst first_red at_root
        unsat new_unit mE :=
      ⟨hE, vsE, rwE, hbE, hlenE, hrelE, hoomE, hcmpD, hcmpS, hlayE, hltE, hwokE, hst_inE, hfrE,
        hunsat_cl0, hat_rootE, hrootE, hnu_rootE, hposE, hmE⟩
    refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJs1 () mE hClr)) fun _ =>
      sc_ld_hdr (by decide) hE.slice_oom (sc_f1 hmE) <|
      sc_jnz_eq rfl rfl (fun hoom0 =>
        head_wp_jnz rfl (fun _ =>
          sc_jnz_ult rfl rfl (fun hfr_lt => ?_)
            (fun _ => head_wp_jump rfl rfl (hJs1 () mE hClr)))
          (fun _ => head_wp_jump rfl rfl (hJs1 () mE hClr)))
        (fun _ => head_wp_jump rfl rfl (hJs1 () mE hClr))
    cases hfrE with
    | none heq => exact absurd (heq ▸ hfr_lt) (sc_not_lt_ff64 hdst_cap hb0.arena_cap_lt)
    | some hsome =>
      obtain ⟨hs_fr, _, hcmpE_fr, hrw_pos, hmvE, hfr_inE, hrmkE⟩ := hsome
      have hrelE_ex : SweepHdrRel h0 hE vs0 vsE := by
        have hom : hE.oom = h0.oom := by
          rcases hoomE with h1 | ⟨_, h1⟩
          · exact h1
          · dsimp only [Arg.val] at hoom0; rw [hoom0] at h1; exact absurd h1 (by decide)
        exact sweepHdrRel_of_set_oom hom hrelE
      have hwEndE : CoreWitnessInv F0 F_cur (hE.set_arena_len dst) vsE := by
        have hsw := sweep_end_witness hwPre hrelE_ex hpre_cl hpre_cv
          hpre_al hpre_ft hpre_inc hdk hcmpD hcmpS hlayE hltE hst_dst hst_al
          hdst_lt_264 (fun hc0 => (hrootE hc0).1)
          (fun hp0 => by
            obtain ⟨_, hclE, hv, hl, ht, htp, hte, _, hrm⟩ := hposE hp0
            have hp0' : 0 < h0.cur_level.toNat := Nat.lt_of_lt_of_le hp0 hrelE_ex.cl_le
            obtain ⟨hpv, hpl, hpt, hptp, hpte⟩ := hpre_pos hp0'
            exact ⟨hclE, by change vsE.values = _; rw [hv, hpv],
              by change vsE.level = _; rw [hl, hpl],
              by change vsE.trail = _; rw [ht, hpt],
              by change vsE.trail_pos = _; rw [htp, hptp],
              hte.trans hpte.symm, hrm⟩)
        rw [BitVec.ofNat_toNat] at hsw; exact hsw
      have heo_c : (hE.set_oom h0.oom).CfgEq hE := set_oom_cfg_eq hE h0.oom
      have hcapE : hE.arena_cap = h0.arena_cap :=
        (cfgEq_fields (hrelE.cf.cfg.trans heo_c)).1.symm
      have hscE : hE.scratch_cap = h0.scratch_cap :=
        (cfgEq_fields (hrelE.cf.cfg.trans heo_c)).2.2.symm
      have harE_l : vsE.arena.length = h0.arena_cap.toNat := by
        rw [← hcapE]; exact hlenE .arena (by decide)
      have hmvPre : MoveEndPre hE vsE.arena vsE.scratch_buf vsE.reason vsE.values
          first_red.toNat dst.toNat rwE := by
        have hvl : vsE.values.length = 2 * hE.max_vars.toNat := hlenE .values (by decide)
        have hrl : vsE.reason.length = hE.max_vars.toNat := hlenE .reason (by decide)
        refine ⟨hfr_lt, hcapE.symm ▸ hdst_cap, hbE.arena_cap_lt,
          hlenE .arena (by decide),
          hscE.symm ▸ Nat.lt_trans hcap_b (by decide : dimacsBound < 2 * dimacsBound),
          hlenE .scratch_buf (by decide),
          Nat.lt_of_le_of_lt hbE.cur_vars_le hbE.max_vars_lt,
          hvl.symm ▸ Nat.mul_le_mul_left 2 hbE.cur_vars_le,
          hvl.symm ▸ Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hbE.max_vars_lt (by decide))
            (by decide),
          hrl.symm ▸ hbE.cur_vars_le,
          hrl.symm ▸ hbE.max_vars_lt, hrw_pos, hmvE,
          fun l hl => hwEndE.vals_domain l hl,
          moveRedRsnUnique_of_core hwEndE
            (Nat.lt_trans (Nat.lt_of_le_of_lt hdst_cap hb0.arena_cap_lt) (by decide))⟩
      refine wp_call_of_spec _ _ (moveEndSparseSpec_of_spec hMoveRed _ mE _ X ?_)
      dsimp only [moveEndSparseSpec, vals, Arg.val]
      refine ⟨hE, vsE, rwE, R, hmvPre, hmE,
        fun arM scrM rsnsM fredM rwOut mM hpostM hfredM hmM => ?_⟩
      let vsM := ((vsE.set .arena arM).set .scratch_buf scrM).set .reason rsnsM
      obtain ⟨harM_l, hscrM_l, hrsnM_l, hpreM, hmvM, hblkM, hrsnsM⟩ := hpostM
      obtain ⟨hlenM, hrelM, hwEndM, hwokM, hltM, hcmpM, hfr_inM, hst_inM, hrootM,
        hnuM, hposM⟩ :=
        postSweep_move_witness hb0 hwPre hpre_cv hpre_al hpre_cl hpre_inc hpre_ft hdm0
          hpre_pos hst_dst hdst_al hbE hlenE hrelE_ex hcmpD hcmpS hlayE hltE hwokE
          hst_inE hrootE hnu_rootE hposE hfr_lt hs_fr hcmpE_fr hmvE hfr_inE hrmkE
          hcapE harE_l harM_l hscrM_l hrsnM_l hpreM hmvM hblkM hrsnsM
      have hfredM_ok : FirstReducibleOk dst.toNat fredM vsM.arena :=
        hfredM.imp id (fun hrc => refInChain_in_refs hcmpM.arena hfr_inM hrc)
      exact head_wp_jump rfl rfl (hJs fredM mM ⟨hpg_dst, hpg_0, hE, vsM, hbE, hlenM,
        { hrelM with cf := hrelE.cf, oom_eq := by cases hE; rfl },
        Or.inl hrelM.oom_eq,
        fun hu => ⟨hunsat_cl0 hu, hunsat_F0 hu⟩, hwEndM, hwokM, hltM, hcmpM,
        hst_inM, hrootM, hnuM, hposM, hfredM_ok, hmM⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Collect
