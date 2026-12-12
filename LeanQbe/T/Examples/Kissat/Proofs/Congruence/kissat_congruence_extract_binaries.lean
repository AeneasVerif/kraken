/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_count_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_binary
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_sort_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_sort_lex_pairs
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.BinHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_congruence_extract_binaries`
(`Proofs.Congruence.kissat_congruence_extract_binaries`)

Certifies `Src.Congruence.kissat_congruence_extract_binaries` against canonical
`Spec.Congruence.congExtractBinariesSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

local macro "step_eb" : tactic =>
  `(tactic| (
    repeat (first
      | rw [wp_let_add_eq]
      | rw [wp_let_mul_eq]
      | rw [wp_let_zext_eq]
      | rw [wp_let_sext_eq]
      | rw [wp_let_trunc_eq]
      | rw [wp_let_and_eq]
      | rw [wp_let_or_eq]
      | rw [wp_let_cmp_eq _ _ rfl])
    dsimp only [Arg.val, vals, cast_eq, lift2, liftCmp, CmpOp.evalBits,
      i64, i32, i8, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
    repeat (first | refine ⟨by decide, ?_⟩ | rw [ite_eq_right_iff]; intro _)))

private theorem eb_call_next {Γ : Env} {hp : BitVec 64} {cr : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {bs : List Ty} {Q : Post bs} {X : XPost}
    {k : Tup Val [i32] → Expr Val Cont bs}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hok : ArenaOk h vs.arena)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m)
    (hcont : wp Γ Q X (k (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cr.toNat), ()))
      m) :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
      (Arg.var hp, Arg.var cr, ()) k) m := by
  have hm' : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      (ArrSet h (congExtractBinsArrs.filter (· ∉ [.arena])) vs ⋆ R)) m := by
    rw [eb_carve_arena] at hm; exact sep_cast hm (by ac_rfl)
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hNext
  exact ⟨h, vs.arena, _, hok, hm', hcont⟩

private theorem eb_call_match {Γ : Env} {hp : BitVec 64} {x l k_lit : BitVec 32}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    {bs : List Ty} {Q : Post bs} {X : XPost}
    {cont : Tup Val [.bool] → Expr Val Cont bs}
    (hMatch : Γ.Has "kissat_congruence_match_binary" congMatchBinarySpec)
    (hwb : WatchHdrBounds h) (hlen : ArrLensOk h congExtractBinsArrs vs)
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hx : x.toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m)
    (hcont : ∀ ok : Bool,
      (ok = true →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [x.toNat ^^^ 1, l.toNat]) ∨
        (cnfOfClauses F_cur).EntailsClause (cnfClause [x.toNat ^^^ 1, k_lit.toNat])) →
      wp Γ Q X (cont (ok, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32, i32]) (bs := [.bool])
      "kissat_congruence_match_binary"
      (Arg.var hp, Arg.var x, Arg.var l, Arg.var k_lit, ()) cont) m := by
  have hm' : (Eq (h.At hp) ⋆ ArrSet h congCountBinsArrs vs ⋆
      (ArrSet h (congExtractBinsArrs.filter (· ∉ congCountBinsArrs)) vs ⋆ R)) m := by
    rw [eb_carve_countBins] at hm; exact sep_cast hm (by ac_rfl)
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hMatch
  exact ⟨F_cur, h, h.arena_len.toNat, vs.arena, vs, _, hwb,
    fun t ht => hlen t (congCountBinsArrs_sub_extractBins ht), hmw, hx, hm', hcont⟩

private theorem eb_call_hasBin {Γ : Env} {hp : BitVec 64} {a b : BitVec 32}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    {bs : List Ty} {Q : Post bs} {X : XPost}
    {cont : Tup Val [.bool] → Expr Val Cont bs}
    (hHasBin : Γ.Has "kissat_has_binary" hasBinarySpec)
    (hwb : WatchHdrBounds h) (hlen : ArrLensOk h congExtractBinsArrs vs)
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m)
    (hcont : ∀ ok : Bool,
      (ok = true → a.toNat < 2 * h.cur_vars.toNat ∧ b.toNat < 2 * h.cur_vars.toNat ∧
        a ≠ b ∧ a ≠ b ^^^ 1#32 ∧ (cnfOfClauses F_cur).EntailsClause
          (cnfClause [a.toNat, b.toNat])) →
      wp Γ Q X (cont (ok, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_has_binary"
      (Arg.var hp, Arg.var a, Arg.var b, ()) cont) m := by
  have hm' : (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vs ⋆
      (ArrSet h (congExtractBinsArrs.filter (· ∉ watchBaseArrs)) vs ⋆ R)) m := by
    rw [eb_carve_watchBase] at hm; exact sep_cast hm (by ac_rfl)
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hHasBin
  exact ⟨h, F_cur, h.arena_len.toNat, vs.arena, vs, _, hwb,
    fun t ht => hlen t (by revert t ht; decide), hmw, hm', hcont⟩

private theorem eb_call_addBin {Γ : Env} {hp : BitVec 64} {a b : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    {bs : List Ty} {Q : Post bs} {X : XPost}
    {cont : Tup Val [i64] → Expr Val Cont bs}
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hc : CongDenseCore F0 F_cur h vs) (hlen : ArrLensOk h congExtractBinsArrs vs)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m)
    (hcont : ∀ (r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64)
      (vs' : ArrVals) (m' : Mem 64),
      let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
      AddBinPost F0 F_cur h h' vs vs' r →
      h.CfgEq h' → ArrLensOk h' congExtractBinsArrs vs' → CongDenseCore F0 F_cur h' vs' →
      h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
      h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
      h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
      vs'.arena = vs.arena → vs'.frame_trail = vs.frame_trail →
      vs'.work_stk1 = vs.work_stk1 → vs'.scratch_buf = vs.scratch_buf →
      (Eq (h'.At hp) ⋆ ArrSet h' congExtractBinsArrs vs' ⋆ R) m' →
      wp Γ Q X (cont (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
      (Arg.var hp, Arg.var a, Arg.var b, ()) cont) m := by
  have hm' : (Eq (h.At hp) ⋆ ArrSet h addBinArrs vs ⋆
      (ArrSet h (congExtractBinsArrs.filter (· ∉ addBinArrs)) vs ⋆ R)) m := by
    rw [eb_carve_addBin] at hm; exact sep_cast hm (by ac_rfl)
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hAddBin
  refine ⟨F0, F_cur, h, vs, _,
    cg_addBinOk_of_core hc.bounds (fun t ht => hlen t (addBinArrs_sub_extractBins ht))
      hc.witness hc.cur_level_zero,
    ⟨F_cur, h.arena_len.toNat, vs.arena, hc.witness.watches⟩,
    fun _ _ => hent, hm',
    fun r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs' m' hp' hm_p => ?_⟩
  let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
  obtain ⟨hcfg, hlen', hc', hcv, hfu, hal, htl, hmcl, hel, hdl, hd, har, hft, hws1, hscr⟩ :=
    eb_addBin_dense hc hlen hp'
  have hrem : ArrSet h' (congExtractBinsArrs.filter (· ∉ addBinArrs)) vs' =
      ArrSet h (congExtractBinsArrs.filter (· ∉ addBinArrs)) vs := by
    have hf : congExtractBinsArrs.filter (· ∉ addBinArrs) =
        [.arena, .work_stk1, .scratch_buf] := by decide
    rw [hf]
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, har, hws1, hscr]; rfl
  have hm_out : (Eq (h'.At hp) ⋆ ArrSet h' congExtractBinsArrs vs' ⋆ R) m' := by
    rw [eb_carve_addBin h' vs', hrem]; exact sep_cast hm_p (by ac_rfl)
  exact hcont r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs' m' hp'
    hcfg hlen' hc' hcv hfu hal htl hmcl hel hdl hd har hft hws1 hscr hm_out

private def EbPhase1Inv (_F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (npairs p : BitVec 64) (m : Mem 64) : Prop :=
  npairs.toNat ≤ h.scratch_cap.toNat ∧ npairs.toNat % 2 = 0 ∧
  p.toNat ≤ h.arena_len.toNat ∧
  (p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs vs0.arena h.arena_len.toNat) ∧
  ∃ scr : List (BitVec 32), scr.length = h.scratch_cap.toNat ∧
    (∀ j, 2 * j + 1 < npairs.toNat →
      (scr[2 * j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (scr[2 * j + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(scr[2 * j]?.getD 0#32).toNat, (scr[2 * j + 1]?.getD 0#32).toNat])) ∧
    (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs (vs0.set .scratch_buf scr) ⋆ R) m

private def EbPhase2Inv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (scr_end : List (BitVec 32)) (npairs : BitVec 64)
    (R : Mem 64 → Prop) (bi : BitVec 64) (m : Mem 64) : Prop :=
  bi.toNat ≤ npairs.toNat ∧ bi.toNat % 2 = 0 ∧
  ∃ h' : FullHdr, ∃ vs' : ArrVals,
    h0.CfgEq h' ∧ ArrLensOk h' congExtractBinsArrs vs' ∧ CongDenseCore F0 F_cur h' vs' ∧
    h'.cur_vars = h0.cur_vars ∧ h'.fuel = h0.fuel ∧ h'.arena_len = h0.arena_len ∧
    h'.tmp_len = h0.tmp_len ∧ h'.min_clr_len = h0.min_clr_len ∧
    h'.extend_len = h0.extend_len ∧ h'.delayed_len = h0.delayed_len ∧ h'.d = h0.d ∧
    vs'.arena = vs0.arena ∧ vs'.frame_trail = vs0.frame_trail ∧ vs'.scratch_buf = scr_end ∧
    vs'.glue_used[23]? = vs0.glue_used[23]? ∧
    (Eq (h'.At hp) ⋆ ArrSet h' congExtractBinsArrs vs' ⋆ R) m

private theorem eb_load32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base idx : BitVec 64} {xs : List (BitVec 32)} {a : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 32 → Expr Val Cont rs}
    (ha : a.val = base + idx * 4) (hi : idx.toNat < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hi)) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_array (t := i32) (by decide)
    (ha.trans (by dsimp only [Ty.bytes, Ty.size]; congr 1
                  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_comm]))
    hi hm hk

private theorem eb_load8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base idx : BitVec 64} {xs : List (BitVec 8)} {a : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 8 → Expr Val Cont rs}
    (ha : a.val = base + idx) (hi : idx.toNat < xs.length)
    (hm : (array (t := i8) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hi)) m) :
    wp Γ Q X (.load i8 a k) m :=
  wp_load_array (t := i8) (by decide)
    (ha.trans (by rw [show (Ty.bits 8).bytes = 1 from rfl, Nat.one_mul]; congr 1
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]))
    hi hm hk

private theorem eb_store32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base idx : BitVec 64} {xs : List (BitVec 32)} {v : Arg Val i32} {a : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (ha : a.val = base + idx * 4) (hi : idx.toNat < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set idx.toNat v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m :=
  wp_store_array (t := i32) (by decide)
    (ha.trans (by dsimp only [Ty.bytes, Ty.size]; congr 1
                  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_comm]))
    hi hm hk

private theorem eb_watchSlice_binPrefix {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat} :
    ∀ {bn p rem : Nat}, bn ≤ rem →
      (∀ j < bn, (wstk[p + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) →
      WatchSliceOk F_cur cv alen ar wstk lit p rem →
      (∀ k < bn, ∃ w0, wstk[p + k]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧
        w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) ∧
      WatchSliceOk F_cur cv alen ar wstk lit (p + bn) (rem - bn) := by
  intro bn
  induction bn with
  | zero =>
    intro p rem _ _ hsl
    refine ⟨fun k hk => absurd hk (Nat.not_lt_zero _), ?_⟩
    simpa using hsl
  | succ bn ih =>
    intro p rem hle hbin hsl
    have hb0 := hbin 0 (Nat.zero_lt_succ _)
    cases hsl with
    | empty => omega
    | large hw _ h0 _ _ _ =>
      rw [Nat.add_zero] at hb0
      rw [hw, Option.getD_some] at hb0
      exact absurd h0 hb0
    | bin hw hnf hne hlt hent hrest =>
      have ⟨hpref, htail⟩ := ih (p := p + 1) (by omega)
        (fun j hj => by rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hbin (j + 1) (by omega)) hrest
      refine ⟨fun k hk => ?_, ?_⟩
      · cases k with
        | zero => exact ⟨_, by simpa using hw, hnf, hne, hlt, hent⟩
        | succ k' =>
          obtain ⟨w', hw', hprops⟩ := hpref k' (by omega)
          exact ⟨w', by rw [show p + (k' + 1) = p + 1 + k' by omega]; exact hw', hprops⟩
      · rw [show p + (bn + 1) = p + 1 + bn by omega, Nat.add_sub_add_right]
        exact htail

private theorem eb_denseWatchSlice_binPrefix {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat} :
    ∀ {bn p rem : Nat}, bn ≤ rem →
      (∀ j < bn, (wstk[p + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) →
      DenseWatchSliceOk F_cur cv alen ar wstk lit p rem →
      (∀ k < bn, ∃ w0, wstk[p + k]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧
        w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) ∧
      DenseWatchSliceOk F_cur cv alen ar wstk lit (p + bn) (rem - bn) := by
  intro bn
  induction bn with
  | zero =>
    intro p rem _ _ hsl
    refine ⟨fun k hk => absurd hk (Nat.not_lt_zero _), ?_⟩
    simpa using hsl
  | succ bn ih =>
    intro p rem hle hbin hsl
    have hb0 := hbin 0 (Nat.zero_lt_succ _)
    cases hsl with
    | empty => omega
    | occ hw _ h0 _ _ _ _ =>
      rw [Nat.add_zero] at hb0
      rw [hw, Option.getD_some] at hb0
      exact absurd h0 hb0
    | bin hw hnf hne hlt hent hrest =>
      have ⟨hpref, htail⟩ := ih (p := p + 1) (by omega)
        (fun j hj => by rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hbin (j + 1) (by omega)) hrest
      refine ⟨fun k hk => ?_, ?_⟩
      · cases k with
        | zero => exact ⟨_, by simpa using hw, hnf, hne, hlt, hent⟩
        | succ k' =>
          obtain ⟨w', hw', hprops⟩ := hpref k' (by omega)
          exact ⟨w', by rw [show p + (k' + 1) = p + 1 + k' by omega]; exact hw', hprops⟩
      · rw [show p + (bn + 1) = p + 1 + bn by omega, Nat.add_sub_add_right]
        exact htail

private theorem eb_watchSlice_relocate {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit : Nat} :
    ∀ {p rem : Nat},
      (∀ k < rem, wstk'[p + k]? = wstk[p + k]?) →
      WatchSliceOk F_cur cv alen ar wstk lit p rem →
      WatchSliceOk F_cur cv alen ar wstk' lit p rem := by
  intro p rem hcp hsl
  induction hsl with
  | empty => exact .empty
  | @bin p rem w0 hw hnf hne hlt hent _ ih =>
    exact .bin (by rw [← hw]; exact hcp 0 (by omega)) hnf hne hlt hent
      (ih fun k hk => by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hcp (k + 1) (by omega))
  | @large p rem w0 cref hw hc h0 hlt href _ ih =>
    exact .large (by rw [← hw]; exact hcp 0 (by omega)) (by rw [← hc]; exact hcp 1 (by omega))
      h0 hlt href
      (ih fun k hk => by rw [Nat.add_assoc, Nat.add_comm 2 k]; exact hcp (k + 2) (by omega))

private theorem eb_denseWatchSlice_relocate {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit : Nat} :
    ∀ {p rem : Nat},
      (∀ k < rem, wstk'[p + k]? = wstk[p + k]?) →
      DenseWatchSliceOk F_cur cv alen ar wstk lit p rem →
      DenseWatchSliceOk F_cur cv alen ar wstk' lit p rem := by
  intro p rem hcp hsl
  induction hsl with
  | empty => exact .empty
  | @bin p rem w0 hw hnf hne hlt hent _ ih =>
    exact .bin (by rw [← hw]; exact hcp 0 (by omega)) hnf hne hlt hent
      (ih fun k hk => by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hcp (k + 1) (by omega))
  | @occ p rem w0 cref hw hc h0 h3 hlt href _ ih =>
    exact .occ (by rw [← hw]; exact hcp 0 (by omega)) (by rw [← hc]; exact hcp 1 (by omega))
      h0 h3 hlt href
      (ih fun k hk => by rw [Nat.add_assoc, Nat.add_comm 2 k]; exact hcp (k + 2) (by omega))

private theorem eb_watchSlice_prepend_bins {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk' : List (BitVec 32)} {lit : Nat} :
    ∀ {n p rem : Nat},
      (∀ j < n, ∃ w0, wstk'[p + j]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧
        w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) →
      WatchSliceOk F_cur cv alen ar wstk' lit (p + n) rem →
      WatchSliceOk F_cur cv alen ar wstk' lit p (rem + n) := by
  intro n
  induction n with
  | zero => intro p rem _ hsl; simpa using hsl
  | succ n ih =>
    intro p rem hbins hsl
    obtain ⟨w0, hw0, hnf, hne, hlt, hent⟩ := hbins 0 (Nat.zero_lt_succ _)
    have hsl' := ih (p := p + 1) (rem := rem)
      (fun j hj => by rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hbins (j + 1) (by omega))
      (by rw [← show p + (n + 1) = p + 1 + n by omega]; exact hsl)
    rw [show rem + (n + 1) = rem + n + 1 by omega]
    exact .bin (by simpa using hw0) hnf hne hlt hent hsl'

private theorem eb_denseWatchSlice_prepend_bins {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk' : List (BitVec 32)} {lit : Nat} :
    ∀ {n p rem : Nat},
      (∀ j < n, ∃ w0, wstk'[p + j]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧
        w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) →
      DenseWatchSliceOk F_cur cv alen ar wstk' lit (p + n) rem →
      DenseWatchSliceOk F_cur cv alen ar wstk' lit p (rem + n) := by
  intro n
  induction n with
  | zero => intro p rem _ hsl; simpa using hsl
  | succ n ih =>
    intro p rem hbins hsl
    obtain ⟨w0, hw0, hnf, hne, hlt, hent⟩ := hbins 0 (Nat.zero_lt_succ _)
    have hsl' := ih (p := p + 1) (rem := rem)
      (fun j hj => by rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hbins (j + 1) (by omega))
      (by rw [← show p + (n + 1) = p + 1 + n by omega]; exact hsl)
    rw [show rem + (n + 1) = rem + n + 1 by omega]
    exact .bin (by simpa using hw0) hnf hne hlt hent hsl'

private theorem eb_modeWatchesInv_of_sortBinaryWatches {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {wstk' : List (BitVec 32)}
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hlay' : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec wstk')
    (hsort : ∀ l < 2 * h.cur_vars.toNat,
      let off := watchOff vs.watch_vec l
      let sz := watchSize vs.watch_vec l
      ∃ bn ≤ sz,
        (∀ j < bn,
          (vs.watch_stk[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
          ∃ k < bn, wstk'[off + j]? = vs.watch_stk[off + k]?) ∧
        (∀ j, bn ≤ j → j < sz → wstk'[off + j]? = vs.watch_stk[off + j]?)) :
    ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec wstk' := by
  by_cases hd0 : h.dense_mode = 0#64
  · simp only [ModeWatchesInv, hd0, ↓reduceIte] at hwt ⊢
    refine ⟨hlay', fun l hl => ?_⟩
    obtain ⟨bn, hbn, hpref, htail⟩ := hsort l hl
    have ⟨hbins, hsl_tail⟩ := eb_watchSlice_binPrefix hbn
      (fun j hj => (hpref j hj).1) (hwt.slices l hl)
    have hsl_tail' := eb_watchSlice_relocate (wstk' := wstk')
      (fun k hk => by
        rw [Nat.add_assoc]
        exact htail (bn + k) (by omega) (by omega))
      hsl_tail
    rw [← Nat.sub_add_cancel hbn]
    refine eb_watchSlice_prepend_bins (fun j hj => ?_) hsl_tail'
    obtain ⟨k, hk, heq⟩ := (hpref j hj).2
    obtain ⟨w0, hw0, hprops⟩ := hbins k hk
    exact ⟨w0, heq.trans hw0, hprops⟩
  · simp only [ModeWatchesInv, hd0, ↓reduceIte] at hwt ⊢
    refine ⟨hlay', fun l hl => ?_⟩
    obtain ⟨bn, hbn, hpref, htail⟩ := hsort l hl
    have ⟨hbins, hsl_tail⟩ := eb_denseWatchSlice_binPrefix hbn
      (fun j hj => (hpref j hj).1) (hwt.slices l hl)
    have hsl_tail' := eb_denseWatchSlice_relocate (wstk' := wstk')
      (fun k hk => by
        rw [Nat.add_assoc]
        exact htail (bn + k) (by omega) (by omega))
      hsl_tail
    rw [← Nat.sub_add_cancel hbn]
    refine eb_denseWatchSlice_prepend_bins (fun j hj => ?_) hsl_tail'
    obtain ⟨k, hk, heq⟩ := (hpref j hj).2
    obtain ⟨w0, hw0, hprops⟩ := hbins k hk
    exact ⟨w0, heq.trans hw0, hprops⟩

private theorem eb_core_with_wstk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {wstk' : List (BitVec 32)}
    (hc : CongDenseCore F0 F_cur h vs) (hlen : ArrLensOk h congExtractBinsArrs vs)
    (hwl : wstk'.length = h.wcap.toNat)
    (hlay' : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec wstk')
    (hsort : ∀ l < 2 * h.cur_vars.toNat,
      let off := watchOff vs.watch_vec l
      let sz := watchSize vs.watch_vec l
      ∃ bn ≤ sz,
        (∀ j < bn,
          (vs.watch_stk[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
          ∃ k < bn, wstk'[off + j]? = vs.watch_stk[off + k]?) ∧
        (∀ j, bn ≤ j → j < sz → wstk'[off + j]? = vs.watch_stk[off + j]?)) :
    ArrLensOk h congExtractBinsArrs (vs.set .watch_stk wstk') ∧
    CongDenseCore F0 F_cur h (vs.set .watch_stk wstk') := by
  have hlen' : ArrLensOk h congExtractBinsArrs (vs.set .watch_stk wstk') :=
    cg_arrLensOk_set hlen (by change wstk'.length = h.wcap.toNat; exact hwl)
  have hwt' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec wstk' :=
    eb_modeWatchesInv_of_sortBinaryWatches hc.witness.watches hlay' hsort
  have hw' : CoreWitnessInv F0 F_cur h (vs.set .watch_stk wstk') :=
    { ext_sound := hc.witness.ext_sound
      inconsistent_sound := hc.witness.inconsistent_sound
      arena := hc.witness.arena
      watches := hwt'
      cur_level_le := hc.witness.cur_level_le
      trail_lits_lt := hc.witness.trail_lits_lt
      trail_vars_nodup := hc.witness.trail_vars_nodup
      vals_domain := hc.witness.vals_domain
      vals_neg_iff := hc.witness.vals_neg_iff
      trail_vals_true := hc.witness.trail_vals_true
      vals_pos_on_trail := hc.witness.vals_pos_on_trail
      vals_lvl_le := hc.witness.vals_lvl_le
      dec_earliest := hc.witness.dec_earliest
      levels_inhabited := hc.witness.levels_inhabited
      vals_level0_sound := hc.witness.vals_level0_sound
      trail_pos_inv := hc.witness.trail_pos_inv
      vals_level0_rsn_none := hc.witness.vals_level0_rsn_none
      frame_trail_lt := hc.witness.frame_trail_lt
      frame_trail_mono := hc.witness.frame_trail_mono
      frame_trail_before_lt := hc.witness.frame_trail_before_lt
      reason_inv := hc.witness.reason_inv
      reason_lit_mem := hc.witness.reason_lit_mem
      srch_ok := hc.witness.srch_ok }
  exact ⟨hlen', { hc with witness := hw' }⟩

@[reducible] private noncomputable def eb_phase2_expr (hp scr npairs : BitVec 64) :
    Expr Val Cont [i64] :=
  .call (as := [i64]) (bs := []) "kissat_sort_binary_watches" (Arg.var hp, ()) fun _ =>
  .let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm 1, ()) } fun p =>
  .let_ { sig := [i64, i64], code := .lshr i64,
          args := (Arg.var npairs, Arg.var p.fst, ()) } fun p =>
  .call (as := [i64, i64]) (bs := []) "kissat_congruence_sort_lex_pairs"
    (Arg.var scr, Arg.var p.fst, ()) fun _ =>
  .group (sig := [[i64]])
    (fun _ => .cons (fun _ =>
      .group (sig := [[i64]]) (fun _ => .cons (fun r => .ret (Arg.var r.fst, ())) .nil)
        fun Js =>
        .let_ { sig := [i64, i64], code := .add i64,
                args := (Arg.var hp, Arg.imm 1024, ()) } fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool (by decide),
                args := (Arg.var ld, Arg.imm 0, ()) } fun p =>
        .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 20, ()))
          (.jump Js.fst (Arg.imm 1, ()))) .nil)
    fun Js =>
    .group (sig := [[i64]])
      (fun Js_1 => .cons (fun bi =>
        .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                args := (Arg.var bi.fst, Arg.var npairs, ()) } fun p =>
        .jnz (Arg.var p.fst)
          (.let_ { sig := [i64, i64], code := .mul i64,
                   args := (Arg.var bi.fst, Arg.imm 4, ()) } fun p2 =>
           .let_ { sig := [i64, i64], code := .add i64,
                   args := (Arg.var scr, Arg.var p2.fst, ()) } fun p3 =>
           .load i32 (Arg.var p3.fst) fun ld =>
           .let_ { sig := [i64, i64], code := .add i64,
                   args := (Arg.var bi.fst, Arg.imm 1, ()) } fun p4 =>
           .let_ { sig := [i64, i64], code := .mul i64,
                   args := (Arg.var p4.fst, Arg.imm 4, ()) } fun p5 =>
           .let_ { sig := [i64, i64], code := .add i64,
                   args := (Arg.var scr, Arg.var p5.fst, ()) } fun p6 =>
           .load i32 (Arg.var p6.fst) fun ld1 =>
           .let_ { sig := [i64, i64], code := .add i64,
                   args := (Arg.var bi.fst, Arg.imm 2, ()) } fun bi' =>
           .group (sig := [[]])
             (fun _ => .cons (fun _ => .jump Js_1.fst (Arg.var bi'.fst, ())) .nil) fun Js_2 =>
             .call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_has_binary"
               (Arg.var hp, Arg.var ld, Arg.var ld1, ()) fun p7 =>
             .jnz (Arg.var p7.fst) (.jump Js_2.fst ())
               (.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
                  (Arg.var hp, Arg.var ld, Arg.var ld1, ()) fun st =>
                .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
                        args := (Arg.var st.fst, Arg.imm 20, ()) } fun p9 =>
                .jnz (Arg.var p9.fst) (.ret (Arg.imm 20, ()))
                  (.let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
                           args := (Arg.var st.fst, Arg.imm 2, ()) } fun p10 =>
                   .jnz (Arg.var p10.fst)
                     (.let_ { sig := [i64, i64], code := .add i64,
                              args := (Arg.var hp, Arg.imm 760, ()) } fun p11 =>
                      .store (.imm (t := i64) 1) (Arg.var p11.fst)
                        (.let_ { sig := [i64, i64], code := .add i64,
                                 args := (Arg.var hp, Arg.imm 1136, ()) } fun p12 =>
                         .store (.imm (t := i64) 1) (Arg.var p12.fst)
                           (.jump Js.fst (Arg.var bi'.fst, ()))))
                     (.jump Js_2.fst ()))))
          (.jump Js.fst (Arg.var bi.fst, ()))) .nil)
      fun Js => .jump Js.fst (Arg.imm 0, ())

private theorem eb_phase2_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {vs vsl : ArrVals} {scr_l : List (BitVec 32)}
    {npairs : BitVec 64} {R : Mem 64 → Prop} {mp : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hHasBin : Γ.Has "kissat_has_binary" hasBinarySpec)
    (hSortBin : Γ.Has "kissat_sort_binary_watches" sortBinaryWatchesSpec)
    (hSortLex : Γ.Has "kissat_congruence_sort_lex_pairs" congSortLexPairsSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hlenl : ArrLensOk h congExtractBinsArrs vsl) (hcl : CongDenseCore F0 F_cur h vsl)
    (hvs_l_ar : vsl.arena = vs.arena) (hvs_l_ft : vsl.frame_trail = vs.frame_trail)
    (hvs_l_gu : vsl.glue_used[23]? = vs.glue_used[23]?)
    (hscrl_l : scr_l.length = h.scratch_cap.toNat) (hvs_l_scr : vsl.scratch_buf = scr_l)
    (hnp_le : npairs.toNat ≤ h.scratch_cap.toNat) (hnp_ev : npairs.toNat % 2 = 0)
    (hpairs : ∀ j, 2 * j + 1 < npairs.toNat →
      (scr_l[2 * j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (scr_l[2 * j + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(scr_l[2 * j]?.getD 0#32).toNat, (scr_l[2 * j + 1]?.getD 0#32).toNat]))
    (hmp : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vsl ⋆ R) mp)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h.CfgEq h' → ArrLensOk h' congExtractBinsArrs vs' → CongDenseCore F0 F_cur h' vs' →
      h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
      h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
      h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
      vs'.arena = vs.arena → vs'.frame_trail = vs.frame_trail →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' congExtractBinsArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (eb_phase2_expr hp h.scratch_buf npairs) mp := by
  have hscc := hcl.caps.scratch_cap_lt
  unfold dimacsBound at hscc
  have hmp_wb : (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vsl ⋆
      (ArrSet h (congExtractBinsArrs.filter (· ∉ watchBaseArrs)) vsl ⋆ R)) mp := by
    rw [eb_carve_watchBase] at hmp; exact sep_cast hmp (by ac_rfl)
  have hlay_l : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vsl.watch_vec vsl.watch_stk := by
    have hwt := hcl.witness.watches; unfold ModeWatchesInv at hwt; split at hwt <;> exact hwt.layout
  dsimp only [eb_phase2_expr]
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hSortBin
  refine ⟨h, vsl, _, cg_watchHdrBounds_of_denseHdr hcl.bounds,
    fun t ht => hlenl t (by revert t ht; decide), hlay_l, hmp_wb,
    fun wstk' m_w hwl' hlay' hsort hm_w => ?_⟩
  let vsw := vsl.set .watch_stk wstk'
  have ⟨hlenw, hcw⟩ := eb_core_with_wstk hcl hlenl hwl' hlay' hsort
  have hm_w' : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vsw ⋆ R) m_w := by
    have hrem : ArrSet h (congExtractBinsArrs.filter (· ∉ watchBaseArrs)) vsw =
        ArrSet h (congExtractBinsArrs.filter (· ∉ watchBaseArrs)) vsl :=
      ArrSet.congr_vals fun t ht => by
        have hna := (List.mem_filter.mp ht).2
        simp only [decide_eq_true_eq] at hna
        have hne : t ≠ .watch_stk := fun he => hna (he ▸ (by decide))
        exact ArrVals.get_set_ne _ hne wstk'
    rw [eb_carve_watchBase h vsw, hrem]; exact sep_cast hm_w (by ac_rfl)
  have hvs_w_scr : vsw.scratch_buf = scr_l := hvs_l_scr
  have hm_w_sav : (array (t := i32) h.scratch_buf scr_l ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vsw.arena ⋆ array (t := i8) h.values vsw.values ⋆
        ArrSet h (congExtractBinsArrs.filter (· ∉ [.scratch_buf, .arena, .values])) vsw ⋆
        R)) m_w := by
    have hm := hm_w'
    rw [eb_carve_scr_arena_vals, hvs_w_scr] at hm
    exact sep_cast hm (by ac_rfl)
  let P_lex : BitVec 32 → BitVec 32 → Prop := fun x y =>
    x.toNat < 2 * h.cur_vars.toNat ∧ y.toNat < 2 * h.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [x.toNat, y.toNat])
  have hP_sym : ∀ x y, P_lex x y → P_lex y x := fun x y ⟨hx, hy, hent⟩ =>
    ⟨hy, hx, cg_entails_perm_clause
      (fun _ hl => by simp at hl ⊢; rcases hl with rfl | rfl <;> simp) hent⟩
  have hnp_half : (npairs >>> (1 : Nat)).toNat = npairs.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight]; simp [Nat.shiftRight_eq_div_pow]
  dsimp only
  rw [wp_let_sext_eq, wp_let_lshr_eq]
  dsimp only [Arg.val, vals, cast_eq, lift2, i64, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  repeat (first | refine ⟨by decide, ?_⟩ | rw [ite_eq_right_iff]; intro _)
  rw [show (BitVec.signExtend 64 1).toNat % 64 = 1 from by decide]
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hSortLex
  refine ⟨P_lex, scr_l, _, hP_sym, by rw [hnp_half]; omega, by omega,
    fun j hj => hpairs j (by
      change j < (npairs >>> (1 : Nat)).toNat at hj; rw [hnp_half] at hj; omega),
    hm_w_sav, fun scr_s m_s hscr_sl hpairs_s _ hm_s => ?_⟩
  dsimp only
  let vss := vsw.set .scratch_buf scr_s
  have ⟨hlens, hcs⟩ := eb_core_with_scr hcw hlenw (hscr_sl.trans hscrl_l)
  have hvss_ar : vss.arena = vs.arena := hvs_l_ar
  have hvss_ft : vss.frame_trail = vs.frame_trail := hvs_l_ft
  have hvss_gu : vss.glue_used[23]? = vs.glue_used[23]? := hvs_l_gu
  have hm_s' : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vss ⋆ R) m_s := by
    have hm : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf scr_s ⋆
        array (t := i32) h.arena vsw.arena ⋆ array (t := i8) h.values vsw.values ⋆
        ArrSet h (congExtractBinsArrs.filter (· ∉ [.scratch_buf, .arena, .values])) vsw) ⋆
        R) m_s := sep_cast hm_s (by ac_rfl)
    rwa [eb_merge_scr h vsw scr_s] at hm
  sym =>
    fstep
    ftactic =>
      refine LeanQbe.T.wp_loop_inv (ts := [i64])
        (fun (bi, ()) m2 => EbPhase2Inv F0 F_cur hp h vs scr_s npairs R bi m2)
        (fun (bi, ()) _ => npairs.toNat - bi.toNat)
        (fun J2 hJ2 => by
          sym =>
            fsteps
            ftactic => exact ⟨Nat.zero_le _, by decide, h, vss, rfl, hlens, hcs,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hvss_ar, hvss_ft, rfl, hvss_gu, hm_s'⟩)
        (fun J2 (bi, ()) m2 ⟨hbi_le, hbi_ev, h', vs', hcfg', hlen', hc', hcv', hfu', hal', htl',
          hmcl', hel', hdl', hd', har', hft', hscr', hgu', hm2⟩ ih2 => ?_)
      have hmxc' := hc'.bounds.max_vars_lt; have hscc' := hc'.caps.scratch_cap_lt
      unfold dimacsBound at hmxc' hscc'
      have hscr'l : vs'.scratch_buf.length = h'.scratch_cap.toNat := hlen' .scratch_buf (by decide)
      change vs'.scratch_buf.length = h'.scratch_cap.toNat at hscr'l
      have hscr_cap_eq : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg'
      have hscr_buf_eq : h'.scratch_buf = h.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg'
      have hm2_sav : (array (t := i32) h.scratch_buf vs'.scratch_buf ⋆
          array (t := i32) h'.arena vs'.arena ⋆ array (t := i8) h'.values vs'.values ⋆
          (Eq (h'.At hp) ⋆ ArrSet h' (congExtractBinsArrs.filter
            (· ∉ [.scratch_buf, .arena, .values])) vs' ⋆ R)) m2 := by
        have hm := hm2; rw [eb_carve_scr_arena_vals, hscr_buf_eq] at hm
        exact sep_cast hm (by ac_rfl)
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic => {
        have hbi_lt : bi.toNat < npairs.toNat := by assumption
        have hbi_ev_lt : bi.toNat + 1 < npairs.toNat := by omega
        have hbi0 : bi.toNat < vs'.scratch_buf.length := by rw [hscr'l, hscr_cap_eq]; omega
        have hbi1 : (bi + 1#64).toNat < vs'.scratch_buf.length := by
          have : (bi + 1#64).toNat = bi.toNat + 1 := by bv_omega
          rw [hscr'l, hscr_cap_eq]; omega
        have hbi2 : (bi + 2#64).toNat = bi.toNat + 2 := by bv_omega
        let k_idx := bi.toNat / 2
        have hk_pair := hpairs_s k_idx (by dsimp only [k_idx]; rw [hnp_half]; omega)
        have h2k : bi.toNat = 2 * k_idx := by omega
        have hbi_p1 : bi.toNat + 1 < vs'.scratch_buf.length := by bv_omega
        have h2k1 : bi.toNat + 1 = 2 * k_idx + 1 := by omega
        let la := vs'.scratch_buf[bi.toNat]'hbi0
        let lb := vs'.scratch_buf[bi.toNat + 1]'hbi_p1
        have hla_eq : la = scr_s[2 * k_idx]?.getD 0#32 := by
          rw [List.getElem?_eq_getElem (by rw [← hscr']; omega), Option.getD_some]
          exact Option.some.inj (by simp only [la, ← List.getElem?_eq_getElem, h2k, hscr'])
        have hlb_eq : lb = scr_s[2 * k_idx + 1]?.getD 0#32 := by
          rw [List.getElem?_eq_getElem (by rw [← hscr']; omega), Option.getD_some]
          exact Option.some.inj (by simp only [lb, ← List.getElem?_eq_getElem, h2k1, hscr'])
        have hla_lt : la.toNat < 2 * h'.cur_vars.toNat := by
          rw [hcv', hla_eq]; exact hk_pair.1
        have hlb_lt : lb.toNat < 2 * h'.cur_vars.toNat := by
          rw [hcv', hlb_eq]; exact hk_pair.2.1
        have hbin_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [la.toNat, lb.toNat]) := by
          rw [hla_eq, hlb_eq]; exact hk_pair.2.2
        rintro ⟨Js_2, ⟨⟩⟩ ⟨hJs_2, _⟩
        refine eb_call_hasBin hHasBin (cg_watchHdrBounds_of_denseHdr hc'.bounds) hlen'
          hc'.witness.watches hm2 fun ok _ => ?_
        refine ⟨fun _ => hJs_2 () m2 (by
          dsimp only [wp, vals, Arg.val]
          exact ih2 (bi + 2#64, ()) m2 (by dsimp only; rw [hbi2]; omega)
            ⟨by rw [hbi2]; omega, by rw [hbi2]; omega, h', vs', hcfg', hlen', hc',
              hcv', hfu', hal', htl', hmcl', hel', hdl', hd', har', hft', hscr', hgu', hm2⟩),
          fun _ => ?_⟩
        refine eb_call_addBin hAddBin hc' hlen' hbin_ent hm2
          fun r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
            vs'' m'' hp'' hcfg'' hlen'' hc''
            hcv'' hfu'' hal'' htl'' hmcl'' hel'' hdl'' hd'' har'' hft'' hws1'' hscr'' hm'' => ?_
        have hgu'' : vs''.glue_used[23]? = vs.glue_used[23]? := hp''.glue_used_23_eq.trans hgu'
        rw [wp_let_cmp_eq _ _ rfl]
        refine ⟨fun hc => ?_, fun _ => ?_⟩
        · exact hQ 20#64 _ vs'' m'' (FullHdr.CfgEq.trans hcfg' hcfg'') hlen'' hc''
            (hcv''.trans hcv') (hfu''.trans hfu') (hal''.trans hal') (htl''.trans htl')
            (hmcl''.trans hmcl') (hel''.trans hel') (hdl''.trans hdl') (hd''.trans hd')
            (har''.trans har') (hft''.trans hft') (Or.inr rfl)
            (fun _ => (hp''.on_20 (of_decide_eq_true hc)).1)
            hgu'' hm''
        rw [wp_let_cmp_eq _ _ rfl]
        refine ⟨fun hc => ?_, fun _ => ?_⟩
        · obtain ⟨hcfg_r, hlen_r, hc_r⟩ := eb_set_oom_ant_dense hc'' hlen''
          let h_r := ((addBinHdr h' te' unass' unfl' wlen' wu' nb' oom' inc'
            qsi' qss' qf' ql' hl').set_oom 1#64).set_ant_sz 1#64
          sym =>
            fsteps
            · ftactic => {
                rename_i m_s hm_s
                rw [ArrSet.congr_hdr (h := addBinHdr h' te' unass' unfl' wlen' wu' nb' oom' inc'
                  qsi' qss' qf' ql' hl') (h' := h_r) rfl] at hm_s
                change (Eq (h_r.At hp) ⋆ (ArrSet h_r congExtractBinsArrs vs'' ⋆ R)) m_s at hm_s
                exact hQ 20#64 h_r vs'' m_s (hcfg''.trans hcfg') hlen_r hc_r
                  (hcv''.trans hcv') (hfu''.trans hfu') (hal''.trans hal') (htl''.trans htl')
                  (hmcl''.trans hmcl') (hel''.trans hel') (hdl''.trans hdl') (hd''.trans hd')
                  (har''.trans har') (hft''.trans hft') (Or.inr rfl)
                  (fun _ => cg_unsat_of_inconsistent hc_r.witness (by assumption))
                  hgu'' (sep_cast hm_s (by ac_rfl))
              }
            · ftactic => {
                rename_i m_s hm_s
                rw [ArrSet.congr_hdr (h := addBinHdr h' te' unass' unfl' wlen' wu' nb' oom' inc'
                  qsi' qss' qf' ql' hl') (h' := h_r) rfl] at hm_s
                change (Eq (h_r.At hp) ⋆ (ArrSet h_r congExtractBinsArrs vs'' ⋆ R)) m_s at hm_s
                exact hQ 1#64 h_r vs'' m_s (hcfg''.trans hcfg') hlen_r hc_r
                  (hcv''.trans hcv') (hfu''.trans hfu') (hal''.trans hal') (htl''.trans htl')
                  (hmcl''.trans hmcl') (hel''.trans hel') (hdl''.trans hdl') (hd''.trans hd')
                  (har''.trans har') (hft''.trans hft') (Or.inl rfl)
                  (fun h20 => absurd h20 (by decide)) hgu'' (sep_cast hm_s (by ac_rfl))
              }
        · exact hJs_2 () m'' (ih2 (bi + 2#64, ()) m'' (by dsimp only; rw [hbi2]; omega)
            ⟨by rw [hbi2]; omega, by rw [hbi2]; omega, _, vs'',
              FullHdr.CfgEq.trans hcfg' hcfg'', hlen'', hc'',
              hcv''.trans hcv', hfu''.trans hfu', hal''.trans hal', htl''.trans htl',
              hmcl''.trans hmcl', hel''.trans hel', hdl''.trans hdl', hd''.trans hd',
              har''.trans har', hft''.trans hft', hscr''.trans hscr', hgu'', hm''⟩)
          }
        · ftactic => {
          clear hm2_sav
          sym =>
            fsteps
            · ftactic => {
                exact hQ 20#64 h' vs' m2 hcfg' hlen' hc' hcv' hfu' hal' htl' hmcl' hel' hdl' hd'
                  har' hft' (Or.inr rfl)
                  (fun _ => cg_unsat_of_inconsistent hc'.witness (by assumption)) hgu' hm2
              }
            · ftactic => {
                exact hQ 1#64 h' vs' m2 hcfg' hlen' hc' hcv' hfu' hal' htl' hmcl' hel' hdl' hd' har'
                  hft' (Or.inl rfl) (fun h20 => absurd h20 (by decide)) hgu' hm2
              }
          }

/-- FrameCalc WP proof of `kissat_congruence_extract_binaries`. -/
public theorem kissat_congruence_extract_binaries_wp (Γ : Env)
    (hCountBins : Γ.Has "kissat_congruence_count_binaries" congCountBinsSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hMatch : Γ.Has "kissat_congruence_match_binary" congMatchBinarySpec)
    (hHasBin : Γ.Has "kissat_has_binary" hasBinarySpec)
    (hSortBin : Γ.Has "kissat_sort_binary_watches" sortBinaryWatchesSpec)
    (hSortLex : Γ.Has "kissat_congruence_sort_lex_pairs" congSortLexPairsSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec) :
    ∀ args m Q X, congExtractBinariesSpec args m Q X →
      Func.wp Γ kissat_congruence_extract_binaries_body args m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m0 Q X ⟨F0, F_cur, h, vs, R, hlen, hcore, hm0, hQ⟩
  unfold Func.wp kissat_congruence_extract_binaries_body
  have hmx := hcore.bounds.max_vars_lt; have hsc := hcore.caps.scratch_cap_lt
  have hac := hcore.bounds.arena_cap_lt
  unfold dimacsBound at hmx hsc hac
  have hcv_le := hcore.bounds.cur_vars_le; have hal_le := hcore.bounds.arena_len_le
  have hscrl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have harl : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hvalsl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  change vs.scratch_buf.length = h.scratch_cap.toNat at hscrl
  change vs.arena.length = h.arena_cap.toNat at harl
  change vs.values.length = 2 * h.max_vars.toNat at hvalsl
  sym =>
    fsteps_nogrp
    · ftactic => {
        exact hQ 20#64 h vs m0 rfl hlen hcore rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (Or.inr rfl) (fun _ => cg_unsat_of_inconsistent hcore.witness (by assumption)) rfl hm0
      }
    · ftactic => {
  have hm0_cb : (Eq (h.At hp) ⋆ ArrSet h congCountBinsArrs vs ⋆
      (ArrSet h (congExtractBinsArrs.filter (· ∉ congCountBinsArrs)) vs ⋆ R)) m0 := by
    rw [eb_carve_countBins] at hm0; exact sep_cast hm0 (by ac_rfl)
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hCountBins
  refine ⟨h, vs, _, cg_watchHdrBounds_of_denseHdr hcore.bounds,
    fun t ht => hlen t (congCountBinsArrs_sub_extractBins ht),
    cg_watchBounds_of_dense hcore.bounds hcore.witness, hm0_cb, fun ws1' m1 hws1' hm1 => ?_⟩
  let vs1 := vs.set .work_stk1 ws1'
  have ⟨hlen1, hc1⟩ := eb_core_with_ws1 hcore hlen hws1'
  have hscr1l : vs1.scratch_buf.length = h.scratch_cap.toNat := hlen1 .scratch_buf (by decide)
  have har1l : vs1.arena.length = h.arena_cap.toNat := hlen1 .arena (by decide)
  have hvals1l : vs1.values.length = 2 * h.max_vars.toNat := hlen1 .values (by decide)
  change vs1.scratch_buf.length = h.scratch_cap.toNat at hscr1l
  change vs1.arena.length = h.arena_cap.toNat at har1l
  change vs1.values.length = 2 * h.max_vars.toNat at hvals1l
  have hvs1_ar : vs1.arena = vs.arena := rfl
  have hm1_eb : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs1 ⋆ R) m1 := by
    rw [← eb_merge_ws1 h vs ws1']; exact sep_cast hm1 (by ac_rfl)
  have harena_ok : ArenaOk h vs1.arena := cg_arenaOk_of_dense hc1.bounds har1l
  have href0 : (0#64 : BitVec 64).toNat = h.arena_len.toNat ∨
      (0#64 : BitVec 64).toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat := by
    by_cases hpos : 0 < h.arena_len.toNat
    · exact Or.inr (cg_arenaClauseRefs_zero_mem hc1.witness.arena hpos)
    · exact Or.inl (by change 0 = h.arena_len.toNat; omega)
  clear hm0 hm0_cb hm1
  sym =>
    fsteps_nogrp
    ftactic => {
  refine LeanQbe.T.wp_loop_inv (ts := [i64, i64, i64])
    (fun (npairs, p, _ticks, ()) mp => EbPhase1Inv F0 F_cur hp h vs1 R npairs p mp)
    (fun (_npairs, p, _ticks, ()) _ => h.arena_len.toNat - p.toNat)
    (fun J1 hJ1 => by
      sym =>
        fsteps
        ftactic =>
          refine ⟨Nat.zero_le _, by decide,
            Nat.zero_le _, href0, vs1.scratch_buf, hscr1l, fun _ h => by simp at h, ?_⟩
          change (Eq (h.toBytes.At hp) ⋆ ArrSet h congExtractBinsArrs
            (vs1.set .scratch_buf vs1.scratch_buf) ⋆ R) m1
          rw [show vs1.set .scratch_buf vs1.scratch_buf = vs1 by ext a <;> cases a <;> rfl]
          exact hm1_eb)
    (fun J1 (npairs, p, ticks, ()) mp ⟨hnp_le, hnp_ev, hp_le, hp_ref, scr_l, hscrl_l, hpairs, hmp⟩
      ih1 => ?_)
  let vsl := vs1.set .scratch_buf scr_l
  have ⟨hlenl, hcl⟩ := eb_core_with_scr hc1 hlen1 hscrl_l
  have hvs_l_ar : vsl.arena = vs.arena := rfl
  have hvsl_ar_l : vsl.arena.length = h.arena_cap.toNat := har1l
  have hvsl_vals_l : vsl.values.length = 2 * h.max_vars.toNat := hvals1l
  rw [Blocks.get_here]
  rintro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  have hExit : J () mp := by
    apply hJ () mp
    dsimp only
    exact eb_phase2_wp hHasBin hSortBin hSortLex hAddBin hlenl hcl hvs_l_ar rfl rfl hscrl_l rfl
      hnp_le hnp_ev hpairs hmp hQ
  clear hJ
  rw [wp_let_cmp_eq _ _ rfl]
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · have hp_lt : p.toNat < h.arena_len.toNat := by
      dsimp only [Arg.val, vals, cast_eq, lift2, liftCmp, CmpOp.evalBits,
        i64, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hc
      rw [BitVec.ult, decide_eq_true_eq] at hc; exact hc
    have hcr_mem : p.toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat :=
      hp_ref.elim (fun heq => by omega) id
    have hcr_mem_l : p.toNat ∈ arenaClauseRefs vsl.arena h.arena_len.toNat := by
      rw [hvs_l_ar]; exact hcr_mem
    have hwf := hcl.witness.arena.refs_wf p.toNat hcr_mem_l
    have hwf_ge : p.toNat + 6 ≤ arenaNextOff vsl.arena h.arena_len.toNat p.toNat := by
      have h1 : 3 ≤ arenaClauseSize vsl.arena p.toNat := hwf.2.1
      have h2 : p.toNat + 3 + arenaClauseSize vsl.arena p.toNat ≤
          arenaNextOff vsl.arena h.arena_len.toNat p.toNat := hwf.2.2.1
      omega
    have hwf_le : arenaNextOff vsl.arena h.arena_len.toNat p.toNat ≤ h.arena_len.toNat :=
      hwf.2.2.2.1
    have hp0 : p.toNat < vsl.arena.length := by omega
    have hp2_nat : (p + 2#64).toNat = p.toNat + 2 := by bv_omega
    have hp2' : p.toNat + 2 < vsl.arena.length := by omega
    have hp2 : (p + 2#64).toNat < vsl.arena.length := by omega
    have hmp_sav : (array (t := i32) h.scratch_buf scr_l ⋆ array (t := i32) h.arena vsl.arena ⋆
        array (t := i8) h.values vsl.values ⋆ (Eq (h.At hp) ⋆
          ArrSet h (congExtractBinsArrs.filter (· ∉ [.scratch_buf, .arena, .values])) vsl ⋆
          R)) mp := by
      have hm := hmp; rw [eb_carve_scr_arena_vals] at hm; exact sep_cast hm (by ac_rfl)
    rw [wp_let_cmp_eq _ _ rfl]
    refine ⟨fun hc => ?_, fun _ => ?_⟩
    · {
    have htk_lt : ticks.toNat < tick_lim.toNat := by
      dsimp only [Arg.val, vals, cast_eq, lift2, liftCmp, CmpOp.evalBits,
        i64, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hc
      rw [BitVec.ult, decide_eq_true_eq] at hc; exact hc
    have hmp_ar : (array (t := i32) h.arena vsl.arena ⋆
        (array (t := i32) h.scratch_buf scr_l ⋆ array (t := i8) h.values vsl.values ⋆
          (Eq (h.At hp) ⋆ ArrSet h (congExtractBinsArrs.filter
            (· ∉ [.scratch_buf, .arena, .values])) vsl ⋆ R))) mp :=
      sep_cast hmp_sav (by ac_rfl)
    step_eb
    refine eb_load32 rfl hp0 hmp_ar ?_
    step_eb
    refine eb_load32 rfl hp2 hmp_ar ?_
    step_eb
    let hdr := vsl.arena[p.toNat]'hp0
    let sz := vsl.arena[(p + 2#64).toNat]'hp2
    refine eb_call_next hNext (cg_arenaOk_of_dense hcl.bounds hvsl_ar_l) hmp ?_
    let np := (BitVec.ofNat 32 (arenaNextOff vsl.arena h.arena_len.toNat p.toNat)).setWidth 64
    have hp32_eq : (p.setWidth 32).toNat = p.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hnp_nat : np.toNat = arenaNextOff vsl.arena h.arena_len.toNat p.toNat := by
      dsimp only [np]
      have h32 : arenaNextOff vsl.arena h.arena_len.toNat p.toNat < 2 ^ 32 := by omega
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32,
        Nat.mod_eq_of_lt (by omega)]
    have hdec : h.arena_len.toNat - np.toNat < h.arena_len.toNat - p.toNat := by
      rw [hnp_nat]; omega
    have hnp_ref : np.toNat = h.arena_len.toNat ∨
        np.toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat := by
      rw [hnp_nat, hvs1_ar, ← hvs_l_ar]
      exact cg_arenaClauseRefs_next_or_end hcl.witness.arena hcr_mem_l
    step_eb
    refine LeanQbe.T.wp_join_group (ts := [i64, i64])
      (fun (npairs', _ticks', ()) mn => EbPhase1Inv F0 F_cur hp h vs1 R npairs' np mn)
      (fun _ ⟨npairs', _ticks', ⟨⟩⟩ mn hmn => by
        rw [Blocks.get_here]
        dsimp only [wp, vals, Arg.val]
        have hnp_arg : BitVec.setWidth 64 (BitVec.ofNat 32
            (arenaNextOff vsl.arena h.arena_len.toNat (BitVec.setWidth 32 p, ()).fst.toNat)) =
            np := by
          change BitVec.setWidth 64 (BitVec.ofNat 32
            (arenaNextOff vsl.arena h.arena_len.toNat (p.setWidth 32).toNat)) = np
          rw [hp32_eq]
        rw [hnp_arg]
        exact ih1 (npairs', np, _ticks', ()) mn (by dsimp only; exact hdec) hmn) ?_
    intro Jnxt hJnxt
    refine ⟨fun hc => ?_, fun _ => ?_⟩
    · have hhdr0 : (vsl.arena[p.toNat]?.getD 0#32 &&& (524288#32 ||| 4194304#32)) = 0#32 := by
        dsimp only [Arg.val, vals, cast_eq, lift2, liftCmp, CmpOp.evalBits,
          i32, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hc
        rw [List.getElem?_eq_getElem hp0, Option.getD_some]
        simpa using hc
      rw [wp_let_cmp_eq _ _ rfl]
      refine ⟨fun hc => ?_, fun _ => ?_⟩
      · {
      have hsz3 : vsl.arena[p.toNat + 2]?.getD 0#32 = 3#32 := by
        dsimp only [Arg.val, vals, cast_eq, lift2, liftCmp, CmpOp.evalBits,
          i32, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hc
        rw [← hp2_nat, List.getElem?_eq_getElem hp2, Option.getD_some]
        simpa using hc
      have ⟨hp6, hcl3⟩ := eb_clause3_lits hcl hlenl hcr_mem_l hhdr0 hsz3
      have ⟨hl0_lt, hl1_lt, hl2_lt, hent3⟩ := hcl3 hp6
      have hp3 : (p + 3#64).toNat < vsl.arena.length := by bv_omega
      have hp4 : (p + 4#64).toNat < vsl.arena.length := by bv_omega
      have hp5 : (p + 5#64).toNat < vsl.arena.length := by bv_omega
      step_eb
      refine eb_load32 rfl hp3 hmp_ar ?_
      step_eb
      refine eb_load32 rfl hp4 hmp_ar ?_
      step_eb
      refine eb_load32 rfl hp5 hmp_ar ?_
      let l0 := vsl.arena[(p + 3#64).toNat]'hp3
      let l1 := vsl.arena[(p + 4#64).toNat]'hp4
      let l2 := vsl.arena[(p + 5#64).toNat]'hp5
      have hl0_eq : l0 = vsl.arena[p.toNat + 3]'(by omega) :=
        Option.some.inj (by simp only [l0, ← List.getElem?_eq_getElem, show (p + 3#64).toNat =
          p.toNat + 3 by bv_omega])
      have hl1_eq : l1 = vsl.arena[p.toNat + 4]'(by omega) :=
        Option.some.inj (by simp only [l1, ← List.getElem?_eq_getElem, show (p + 4#64).toNat =
          p.toNat + 4 by bv_omega])
      have hl2_eq : l2 = vsl.arena[p.toNat + 5]'(by omega) :=
        Option.some.inj (by simp only [l2, ← List.getElem?_eq_getElem, show (p + 5#64).toNat =
          p.toNat + 5 by bv_omega])
      rw [← hl0_eq] at hl0_lt hent3; rw [← hl1_eq] at hl1_lt hent3; rw [← hl2_eq] at hl2_lt hent3
      have hv0 : (l0.setWidth 64).toNat < vsl.values.length := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
      have hv1 : (l1.setWidth 64).toNat < vsl.values.length := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
      have hv2 : (l2.setWidth 64).toNat < vsl.values.length := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
      have hmp_val : (array (t := i8) h.values vsl.values ⋆
          (array (t := i32) h.scratch_buf scr_l ⋆ array (t := i32) h.arena vsl.arena ⋆
            (Eq (h.At hp) ⋆ ArrSet h (congExtractBinsArrs.filter
              (· ∉ [.scratch_buf, .arena, .values])) vsl ⋆ R))) mp :=
        sep_cast hmp_sav (by ac_rfl)
      rintro ⟨Js, ⟨⟩⟩ ⟨hJs, _⟩
      have hJs_exit : Js (npairs, ticks + 1#64, ()) mp := hJs (npairs, ticks + 1#64, ()) mp (by
        dsimp only [wp, vals, Arg.val]
        exact hJnxt (npairs, ticks + 1#64, ()) mp
          ⟨hnp_le, hnp_ev, by rw [hnp_nat]; omega, hnp_ref, scr_l, hscrl_l, hpairs, hmp⟩)
      step_eb
      refine eb_load8 rfl hv0 hmp_val ?_
      step_eb
      refine ⟨fun _ => ?_, fun _ => hJs_exit⟩
      step_eb
      refine eb_load8 rfl hv1 hmp_val ?_
      step_eb
      refine ⟨fun _ => ?_, fun _ => hJs_exit⟩
      step_eb
      refine eb_load8 rfl hv2 hmp_val ?_
      step_eb
      refine ⟨fun _ => ?_, fun _ => hJs_exit⟩
      let Jf : Tup Val [i32, i32, .bool] → Mem 64 → Prop := fun (ba, bb, found, ()) ma =>
        ma = mp ∧ (found = true → ba.toNat < 2 * h.cur_vars.toNat ∧
          bb.toNat < 2 * h.cur_vars.toNat ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [ba.toNat, bb.toNat]))
      refine LeanQbe.T.wp_join_group (ts := [i32, i32, .bool]) Jf ?_ ?_
      · rintro _ ⟨ba, bb, found, ⟨⟩⟩ ma ⟨hma_eq, hfound⟩; subst ma
        rintro ⟨Js_1, ⟨⟩⟩ ⟨hJs_1, _⟩
        refine ⟨fun hc => ?_, fun _ => ?_⟩
        · have ⟨hba, hbb, hbin_ent⟩ := hfound hc
          refine eb_call_hasBin hHasBin (cg_watchHdrBounds_of_denseHdr hcl.bounds) hlenl
            hcl.witness.watches hmp fun ok _ => ?_
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · exact hJs_1 (npairs, ticks + 1#64, ()) mp hJs_exit
          · step_eb
            have hnp_p1 : (npairs + 1#64).toNat = npairs.toNat + 1 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
            have hnp_p2 : (npairs + 2#64).toNat = npairs.toNat + 2 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
            rintro ⟨Js_p, ⟨⟩⟩ ⟨hJs_p, _⟩
            refine ⟨fun hc => ?_, fun _ => ?_⟩
            · have hfit_r : (npairs + 2#64).toNat ≤ h.scratch_cap.toNat := by
                dsimp only [Arg.val, vals, cast_eq, lift2, liftCmp, CmpOp.evalBits,
                  i64, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hc
                rw [BitVec.ule, decide_eq_true_eq] at hc; exact hc
              have hfit : npairs.toNat + 2 ≤ h.scratch_cap.toNat := by
                rw [hnp_p2] at hfit_r; exact hfit_r
              have hnp0 : npairs.toNat < scr_l.length := by omega
              have hset_len : (scr_l.set npairs.toNat ba).length = scr_l.length := List.length_set
              have hnp1 : (npairs + 1#64).toNat < (scr_l.set npairs.toNat ba).length := by omega
              have hmp_scr : (array (t := i32) h.scratch_buf scr_l ⋆
                  (array (t := i32) h.arena vsl.arena ⋆ array (t := i8) h.values vsl.values ⋆
                    (Eq (h.At hp) ⋆ ArrSet h (congExtractBinsArrs.filter
                      (· ∉ [.scratch_buf, .arena, .values])) vsl ⋆ R))) mp :=
                sep_cast hmp_sav (by ac_rfl)
              refine eb_store32 rfl hnp0 hmp_scr fun m1' hm1' => ?_
              step_eb
              refine eb_store32 rfl hnp1 hm1' fun m hm => ?_
              step_eb
              let scr_l' := (scr_l.set npairs.toNat ba).set (npairs.toNat + 1) bb
              have hm_p' : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs
                  (vs1.set .scratch_buf scr_l') ⋆ R) m := by
                have : (vs1.set .scratch_buf scr_l') = vsl.set .scratch_buf scr_l' := by
                  ext a <;> cases a <;> rfl
                rw [this, ← eb_merge_scr h vsl scr_l']
                dsimp only [scr_l']
                dsimp only [Arg.val] at hm
                rw [show (npairs + 1).toNat = npairs.toNat + 1 from hnp_p1] at hm
                exact sep_cast hm (by ac_rfl)
              exact hJs_p (npairs + 2#64, ()) m
                (hJs_1 (npairs + 2#64, ticks + 1#64 + 2#64, ()) m
                  (hJs (npairs + 2#64, ticks + 1#64 + 2#64, ()) m
                    (hJnxt (npairs + 2#64, ticks + 1#64 + 2#64, ()) m
                      ⟨by rw [hnp_p2]; exact hfit, by rw [hnp_p2]; omega, by rw [hnp_nat]; omega,
                        hnp_ref, scr_l', by simp [scr_l', hscrl_l], fun j hj =>
                          eb_pairs_push hscrl_l hfit hnp_ev hba hbb hbin_ent hpairs j
                            (by rw [hnp_p2] at hj; exact hj), hm_p'⟩)))
            · exact hJs_p (npairs, ()) mp
                (hJs_1 (npairs, ticks + 1#64 + 2#64, ()) mp
                  (hJs (npairs, ticks + 1#64 + 2#64, ()) mp
                    (hJnxt (npairs, ticks + 1#64 + 2#64, ()) mp
                      ⟨hnp_le, hnp_ev, by rw [hnp_nat]; omega, hnp_ref,
                        scr_l, hscrl_l, hpairs, hmp⟩)))
        · exact hJs_1 (npairs, ticks + 1#64, ()) mp hJs_exit
      · intro Jm hJm
        refine eb_call_match hMatch (cg_watchHdrBounds_of_denseHdr hcl.bounds) hlenl
          hcl.witness.watches hl0_lt hmp fun ok1 hok1 => ?_
        refine ⟨fun hc => ?_, fun _ => ?_⟩
        · refine hJm (l1, l2, true, ()) mp ⟨rfl, fun _ => ⟨hl1_lt, hl2_lt, ?_⟩⟩
          exact eb_resolve_pair (eb_entails3_rot1 hent3) (hok1 hc)
        · rintro ⟨Js2, ⟨⟩⟩ ⟨hJs2, _⟩
          refine eb_call_match hMatch (cg_watchHdrBounds_of_denseHdr hcl.bounds) hlenl
            hcl.witness.watches hl1_lt hmp fun ok2 hok2 => ?_
          refine ⟨fun hc => ?_, fun _ => ?_⟩
          · refine hJs2 (l0, l2, true, ()) mp (hJm (l0, l2, true, ()) mp
              ⟨rfl, fun _ => ⟨hl0_lt, hl2_lt, ?_⟩⟩)
            exact eb_resolve_pair (eb_entails3_swap23 hent3) (hok2 hc)
          · rintro ⟨Js3, ⟨⟩⟩ ⟨hJs3, _⟩
            refine eb_call_match hMatch (cg_watchHdrBounds_of_denseHdr hcl.bounds) hlenl
              hcl.witness.watches hl2_lt hmp fun ok3 hok3 => ?_
            refine ⟨fun hc => ?_, fun _ => ?_⟩
            · refine hJs3 (l0, l1, true, ()) mp (hJs2 (l0, l1, true, ()) mp
                (hJm (l0, l1, true, ()) mp ⟨rfl, fun _ => ⟨hl0_lt, hl1_lt, ?_⟩⟩))
              exact eb_resolve_pair hent3 (hok3 hc)
            · exact hJs3 (0#32, 0#32, false, ()) mp (hJs2 (0#32, 0#32, false, ()) mp
                (hJm (0#32, 0#32, false, ()) mp ⟨rfl, fun hf => Bool.noConfusion hf⟩))
      }
      · exact hJnxt (npairs, ticks + 1#64, ()) mp
          ⟨hnp_le, hnp_ev, by rw [hnp_nat]; omega, hnp_ref, scr_l, hscrl_l, hpairs, hmp⟩
    · exact hJnxt (npairs, ticks + 1#64, ()) mp
        ⟨hnp_le, hnp_ev, by rw [hnp_nat]; omega, hnp_ref, scr_l, hscrl_l, hpairs, hmp⟩
    }
    · exact hExit
  · exact hExit
  }
  }

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
