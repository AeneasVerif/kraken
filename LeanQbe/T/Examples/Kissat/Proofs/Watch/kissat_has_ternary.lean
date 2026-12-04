/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_ternary
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Src.Watch
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_has_ternary`
(`Proofs.Watch.kissat_has_ternary`)

Verifies `Src.Watch.kissat_has_ternary_body` against
`Spec.Watch.hasTernarySpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

private abbrev HtMem (hp : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (wvec ar wstk : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_stk wstk ⋆ R

fc_unfold HtMem

private theorem htMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h hasTernaryArrs vs ⋆ R) m) :
    HtMem hp h vs.values vs.watch_vec vs.arena vs.watch_stk R m := by
  simpa only [HtMem, hasTernaryArrs, ArrSet, ArrSet.sepL, arrAtom, List.map, sep_emp,
    sep_assoc] using hm

private theorem modeWatchesInv_to_watches {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (h : ModeWatchesInv F_cur cv al wl dm ar wvec wstk) :
    WatchesInv F_cur cv al wl ar wvec wstk := by
  by_cases hdm : dm = 0#64 <;> simp only [ModeWatchesInv, hdm, ↓reduceIte] at h
  · exact h
  · exact ⟨h.layout, fun l hl => denseWatchSliceOk_to_watchSliceOk (h.slices l hl)⟩

private theorem ht_sext8_eq_zero {x : BitVec 8}
    (h : BitVec.signExtend 32 x = 0#32) : x = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg (fun z : BitVec 32 => z.setWidth 8) h
  have h1 : (BitVec.signExtend 32 x).setWidth 8 = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, BitVec.getLsbD_signExtend,
      show i < 32 by omega, ↓reduceIte, Bool.true_and]
  rw [h1] at this
  simpa using congrArg BitVec.toNat this

private theorem ht_take_succ {α : Type} :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length),
      xs.take (i + 1) = xs.take i ++ [xs[i]'hi]
  | [], _, hi => nomatch hi
  | _ :: _, 0, _ => by simp
  | x :: xs, i + 1, hi => by
    simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
    congr 1; exact ht_take_succ xs (Nat.lt_of_succ_lt_succ hi)

private theorem ht_or_and_ne_zero (x y k : BitVec 32) (h : (x ||| y) &&& k ≠ 0#32) :
    x &&& k ≠ 0#32 ∨ y &&& k ≠ 0#32 := by
  by_cases hx : x &&& k = 0#32 <;> by_cases hy : y &&& k = 0#32
  · exfalso; apply h
    have hd : (x ||| y) &&& k = (x &&& k) ||| (y &&& k) := BitVec.eq_of_getLsbD_eq fun i hi => by
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases k.getLsbD i <;> rfl
    rw [hd, hx, hy, BitVec.or_zero]
  · exact Or.inr hy
  · exact Or.inl hx
  · exact Or.inl hx

private theorem ht_hit_flags (lit a b cl : BitVec 32) :
    let exp1 : BitVec 32 := if lit = a then 1#32 else 0#32
    let exp2 : BitVec 32 := if lit = b then exp1 ||| 2#32 else exp1
    let exp3 : BitVec 32 := if lit = cl then exp2 ||| 4#32 else exp2
    ((exp3 &&& 1#32) ≠ 0#32 → lit.toNat = a.toNat) ∧
    ((exp3 &&& 2#32) ≠ 0#32 → lit.toNat = b.toNat) ∧
    ((exp3 &&& 4#32) ≠ 0#32 → lit.toNat = cl.toNat) := by
  dsimp only
  by_cases ha : lit = a <;> by_cases hb : lit = b <;> by_cases hc : lit = cl
  all_goals
    (first | rw [ite_eq_left_of_eq_true _ _ (eq_true ha)] |
             rw [ite_eq_right_of_eq_false _ _ (eq_false ha)])
    (first | rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] |
             rw [ite_eq_right_of_eq_false _ _ (eq_false hb)])
    (first | rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] |
             rw [ite_eq_right_of_eq_false _ _ (eq_false hc)])
    refine ⟨?_, ?_, ?_⟩
  all_goals
    intro h
    first
    | exact congrArg BitVec.toNat (by assumption)
    | (exfalso; apply h; decide)

private def HtClauseInv (vals : List (BitVec 8)) (ar : List (BitVec 32))
    (a b cl : BitVec 32) (cr sz : Nat) (dist : Bool) (st : Nat × BitVec 32 × Nat) : Prop :=
  let (nf, mask, i) := st
  nf ≤ 3 ∧ i ≤ sz ∧
  (dist = true →
    (∀ k < i, (vals[(ar[cr + 3 + k]?.getD 0#32).toNat]?.getD 0#8) ≠ 1#8) ∧
    nf = (((arenaClauseLits ar cr).take i).filter (fun l => vals[l]?.getD 0#8 == 0#8)).length ∧
    ((mask &&& 1#32) ≠ 0#32 → a.toNat ∈ ((arenaClauseLits ar cr).take i).filter
      (fun l => vals[l]?.getD 0#8 == 0#8)) ∧
    ((mask &&& 2#32) ≠ 0#32 → b.toNat ∈ ((arenaClauseLits ar cr).take i).filter
      (fun l => vals[l]?.getD 0#8 == 0#8)) ∧
    ((mask &&& 4#32) ≠ 0#32 → cl.toNat ∈ ((arenaClauseLits ar cr).take i).filter
      (fun l => vals[l]?.getD 0#8 == 0#8)))

private theorem ht_lits_take_succ {ar : List (BitVec 32)} {cr i : Nat}
    (hbd : cr + 3 + arenaClauseSize ar cr ≤ ar.length)
    (hi : i < arenaClauseSize ar cr) :
    (arenaClauseLits ar cr).take (i + 1) =
      (arenaClauseLits ar cr).take i ++ [(ar[cr + 3 + i]'(by omega)).toNat] := by
  have hlen : (arenaClauseLits ar cr).length = arenaClauseSize ar cr := by
    unfold arenaClauseLits
    simp only [List.length_map, List.length_take, List.length_drop]; omega
  have hget : (arenaClauseLits ar cr)[i]'(by rw [hlen]; exact hi) =
      (ar[cr + 3 + i]'(by omega)).toNat := by
    unfold arenaClauseLits
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
  rw [← hget]; exact ht_take_succ (arenaClauseLits ar cr) (by rw [hlen]; exact hi)

private theorem ht_clause_step_skip {vals : List (BitVec 8)} {ar : List (BitVec 32)}
    {a b cl : BitVec 32} {cr sz i nf : Nat}
    {mask : BitVec 32} {dist : Bool} (hsz : sz = arenaClauseSize ar cr)
    (hbd : cr + 3 + sz ≤ ar.length) (hi : i < sz)
    (hinv : HtClauseInv vals ar a b cl cr sz dist (nf, mask, i))
    {v : BitVec 8}
    (hv_eq : v = vals[(ar[cr + 3 + i]'(by omega)).toNat]?.getD 0#8)
    (hne1 : v ≠ 1#8) (hne0 : v ≠ 0#8) :
    HtClauseInv vals ar a b cl cr sz dist (nf, mask, i + 1) := by
  refine ⟨hinv.1, by omega, fun hd => ?_⟩
  obtain ⟨hnosat, hnf, ha, hb, hc⟩ := hinv.2.2 hd
  have htk := ht_lits_take_succ (ar := ar) (cr := cr) (i := i) (hsz ▸ hbd) (hsz ▸ hi)
  have hfilt : ((arenaClauseLits ar cr).take (i + 1)).filter
      (fun l => vals[l]?.getD 0#8 == 0#8) =
      ((arenaClauseLits ar cr).take i).filter
      (fun l => vals[l]?.getD 0#8 == 0#8) := by
    rw [htk, List.filter_append, List.filter_cons]
    simp [hv_eq ▸ beq_false_of_ne hne0]
  refine ⟨fun k hk => ?_, hfilt ▸ hnf, hfilt ▸ ha, hfilt ▸ hb, hfilt ▸ hc⟩
  by_cases hki : k = i
  · subst hki
    have h_ak : ar[cr + 3 + k]?.getD 0#32 = ar[cr + 3 + k]'(by omega) := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [h_ak, ← hv_eq]; exact hne1
  · exact hnosat k (by omega)

private theorem ht_clause_step_unassigned {vals : List (BitVec 8)} {ar : List (BitVec 32)}
    {a b cl : BitVec 32} {cr sz i nf : Nat}
    {mask hit : BitVec 32} {dist : Bool} (hsz : sz = arenaClauseSize ar cr)
    (hbd : cr + 3 + sz ≤ ar.length) (hi : i < sz) (hnf3 : nf + 1 ≤ 3)
    (hinv : HtClauseInv vals ar a b cl cr sz dist (nf, mask, i))
    (hv0 : vals[(ar[cr + 3 + i]'(by omega)).toNat]?.getD 0#8 = 0#8)
    (hh1 : (hit &&& 1#32) ≠ 0#32 → (ar[cr + 3 + i]'(by omega)).toNat = a.toNat)
    (hh2 : (hit &&& 2#32) ≠ 0#32 → (ar[cr + 3 + i]'(by omega)).toNat = b.toNat)
    (hh4 : (hit &&& 4#32) ≠ 0#32 → (ar[cr + 3 + i]'(by omega)).toNat = cl.toNat) :
    HtClauseInv vals ar a b cl cr sz dist (nf + 1, mask ||| hit, i + 1) := by
  refine ⟨hnf3, by omega, fun hd => ?_⟩
  obtain ⟨hnosat, hnf, ha, hb, hc⟩ := hinv.2.2 hd
  have htk := ht_lits_take_succ (ar := ar) (cr := cr) (i := i) (hsz ▸ hbd) (hsz ▸ hi)
  let lit := (ar[cr + 3 + i]'(by omega)).toNat
  have hfilt : ((arenaClauseLits ar cr).take (i + 1)).filter
      (fun l => vals[l]?.getD 0#8 == 0#8) =
      ((arenaClauseLits ar cr).take i).filter
        (fun l => vals[l]?.getD 0#8 == 0#8) ++ [lit] := by
    rw [htk, List.filter_append, List.filter_cons]; simp [lit, hv0]
  refine ⟨fun k hk => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hki : k = i
    · subst hki
      have h_ak : ar[cr + 3 + k]?.getD 0#32 = ar[cr + 3 + k]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [h_ak, hv0]; decide
    · exact hnosat k (by omega)
  · rw [hfilt, List.length_append, List.length_singleton, hnf]
  · intro h1; rw [hfilt, List.mem_append, List.mem_singleton]
    rcases ht_or_and_ne_zero mask hit 1#32 h1 with hm | hh
    · exact Or.inl (ha hm)
    · exact Or.inr (hh1 hh).symm
  · intro h2; rw [hfilt, List.mem_append, List.mem_singleton]
    rcases ht_or_and_ne_zero mask hit 2#32 h2 with hm | hh
    · exact Or.inl (hb hm)
    · exact Or.inr (hh2 hh).symm
  · intro h4; rw [hfilt, List.mem_append, List.mem_singleton]
    rcases ht_or_and_ne_zero mask hit 4#32 h4 with hm | hh
    · exact Or.inl (hc hm)
    · exact Or.inr (hh4 hh).symm

private theorem ht_three_elem {u v w x y z : Nat} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ [u, v, w]) (hy : y ∈ [u, v, w]) (hz : z ∈ [u, v, w]) :
    ∀ l ∈ [u, v, w], l = x ∨ l = y ∨ l = z := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz ⊢
  rintro l (rfl | rfl | rfl) <;> rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> omega

private theorem ht_garb_false {ar : List (BitVec 32)} {cr : Nat}
    (hcr : cr < ar.length) (h : ar[cr] &&& 4718592#32 = 0#32) :
    arenaClauseGarb ar cr = false := by
  unfold arenaClauseGarb arenaHdr
  rw [List.getElem?_eq_getElem hcr, Option.getD_some]
  have h5 : ar[cr] &&& 524288#32 = 0#32 := by
    rw [show (524288#32 : BitVec 32) = 4718592#32 &&& 524288#32 by decide,
      ← BitVec.and_assoc, h, BitVec.zero_and]
  simp [h5]

private theorem ht_clauseLits_mem_iff {ar : List (BitVec 32)} {cr l : Nat}
    (hbd : cr + 3 + arenaClauseSize ar cr ≤ ar.length) :
    l ∈ arenaClauseLits ar cr ↔
      ∃ k < arenaClauseSize ar cr, (ar[cr + 3 + k]?.getD 0#32).toNat = l := by
  unfold arenaClauseLits
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    have hkl : k < arenaClauseSize ar cr := by
      simp only [List.length_take, List.length_drop] at hk; omega
    refine ⟨k, hkl, ?_⟩
    rw [List.getElem_take, List.getElem_drop] at hkx
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hkx]
  · rintro ⟨k, hk, hkl⟩
    have hk_d : k < (List.take (arenaClauseSize ar cr) (List.drop (cr + 3) ar)).length := by
      simp only [List.length_take, List.length_drop]; omega
    refine ⟨ar[cr + 3 + k]'(by omega), List.mem_iff_getElem.mpr ⟨k, hk_d, ?_⟩, ?_⟩
    · simp only [List.getElem_take, List.getElem_drop]
    · rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hkl; exact hkl

private theorem ht_clause_post {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {ar : List (BitVec 32)} {a b cl : BitVec 32} {cr sz : Nat}
    (hac : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hvs : WatchLevel0ValsSound F_cur h.cur_vars.toNat vals)
    (hcr : cr ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hng : arenaClauseGarb ar cr = false) (hsz : sz = arenaClauseSize ar cr)
    (hbd : cr + 3 + sz ≤ ar.length) (hdist : a ≠ b ∧ a ≠ cl ∧ b ≠ cl)
    (hinv : HtClauseInv vals ar a b cl cr sz true (3, 7#32, sz)) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat, cl.toNat]) := by
  obtain ⟨hnosat, hnf, ha, hb, hc⟩ := hinv.2.2 rfl
  have hlen : (arenaClauseLits ar cr).length = sz := by
    rw [hsz] at hbd ⊢; unfold arenaClauseLits
    simp only [List.length_map, List.length_take, List.length_drop]
    rw [Nat.min_eq_left (by omega)]
  rw [List.take_of_length_le (Nat.le_of_eq hlen)] at hnf ha hb hc
  have ha' := ha (by decide)
  have hb' := hb (by decide)
  have hc' := hc (by decide)
  let filt := (arenaClauseLits ar cr).filter (fun l => vals[l]?.getD 0#8 == 0#8)
  have hnf' : filt.length = 3 := hnf.symm
  have hsub : ∀ l ∈ filt, l = a.toNat ∨ l = b.toNat ∨ l = cl.toNat := by
    obtain ⟨u, v, w, hfilt⟩ : ∃ u v w, filt = [u, v, w] := by
      cases h0 : filt with
      | nil => simp [h0] at hnf'
      | cons u t1 =>
        cases h1 : t1 with
        | nil => simp [h0, h1] at hnf'
        | cons v t2 =>
          cases h2 : t2 with
          | nil => simp [h0, h1, h2] at hnf'
          | cons w t3 =>
            cases h3 : t3 with
            | nil => exact ⟨u, v, w, rfl⟩
            | cons _ _ => simp [h0, h1, h2, h3] at hnf'
    have ha'' : a.toNat ∈ [u, v, w] := by rw [← hfilt]; exact ha'
    have hb'' : b.toNat ∈ [u, v, w] := by rw [← hfilt]; exact hb'
    have hc'' : cl.toNat ∈ [u, v, w] := by rw [← hfilt]; exact hc'
    intro l hl; rw [hfilt] at hl
    exact ht_three_elem
      (fun e => hdist.1 (BitVec.eq_of_toNat_eq e))
      (fun e => hdist.2.1 (BitVec.eq_of_toNat_eq e))
      (fun e => hdist.2.2 (BitVec.eq_of_toNat_eq e))
      ha'' hb'' hc'' l hl
  refine entails_of_mem_or_false (hac.entails cr hcr hng) fun l hl => ?_
  have hl_lt : l < 2 * h.cur_vars.toNat := hac.lits_lt cr hcr hng l hl
  rcases (ht_clauseLits_mem_iff (hsz ▸ hbd)).mp hl with ⟨k, hk, hlk⟩
  have hns : vals[l]?.getD 0#8 ≠ 1#8 := by rw [← hlk]; exact hnosat k (hsz ▸ hk)
  rcases hvs.domain l hl_lt with h0 | h1 | hff
  · have hl_f : l ∈ filt := List.mem_filter.mpr ⟨hl, by simp [h0]⟩
    rcases hsub l hl_f with rfl | rfl | rfl <;> exact Or.inl (by simp)
  · exact absurd h1 hns
  · exact Or.inr (hvs.false_sound l hl_lt hff)

private theorem ht_lit_hit_wp (Γ : Env) (Q : Post [.bool]) (X : XPost) (m0 : Mem 64)
    (Jst : Cont [i32, i32]) (Jc2 : Cont [i32, i32, i64])
    (lit a b cl mask nf32 : BitVec 32) (qnext : BitVec 64) (dist : Bool)
    (hJc2 : Jc2 (nf32, 8#32, qnext, ()) m0)
    (hJst : ∀ hit : BitVec 32,
      ((hit &&& 1#32) ≠ 0#32 → lit.toNat = a.toNat) →
      ((hit &&& 2#32) ≠ 0#32 → lit.toNat = b.toNat) →
      ((hit &&& 4#32) ≠ 0#32 → lit.toNat = cl.toNat) →
      Jst (nf32, mask ||| hit, ()) m0) :
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun _Js =>
        Blocks.cons (fun p_1 =>
          Expr.group (sig := [[i32]]) (fun _Js =>
            Blocks.cons (fun p_2 =>
              Expr.group (sig := [[i32]]) (fun _Js =>
                Blocks.cons (fun p =>
                  Expr.group (sig := [[]]) (fun _Js =>
                    Blocks.cons (fun _ =>
                      Expr.let_ ⟨OpCode.or i32, (Arg.var mask, Arg.var p.fst, ())⟩ fun p =>
                        Expr.jump Jst (Arg.var nf32, Arg.var p.fst, ()))
                    Blocks.nil)
                  (fun Js =>
                    Expr.let_ ⟨OpCode.cmp .eq i32, (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.jnz (Arg.var dist)
                          (Expr.jump Jc2 (Arg.var nf32, Arg.imm 8, Arg.var qnext, ()))
                          (Expr.jump Js.fst ()))
                        (Expr.jump Js.fst ())))
                Blocks.nil)
              (fun Js =>
                Expr.let_ ⟨OpCode.cmp .eq i32, (Arg.var lit, Arg.var cl, ())⟩ fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.let_ ⟨OpCode.or i32, (Arg.var p_2.fst, Arg.imm 4, ())⟩ fun p =>
                      Expr.jump Js.fst (Arg.var p.fst, ()))
                    (Expr.jump Js.fst (Arg.var p_2.fst, ()))))
            Blocks.nil)
          (fun Js =>
            Expr.let_ ⟨OpCode.cmp .eq i32, (Arg.var lit, Arg.var b, ())⟩ fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.let_ ⟨OpCode.or i32, (Arg.var p_1.fst, Arg.imm 2, ())⟩ fun p =>
                  Expr.jump Js.fst (Arg.var p.fst, ()))
                (Expr.jump Js.fst (Arg.var p_1.fst, ()))))
        Blocks.nil)
        (fun Js =>
          Expr.let_ ⟨OpCode.cmp .eq i32, (Arg.var lit, Arg.var a, ())⟩ fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.jump Js.fst (Arg.imm 1, ()))
              (Expr.jump Js.fst (Arg.imm 0, ()))))
      m0 := by
  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
    (fun h1 => (h1, ())) (fun h1 => h1 = if lit = a then 1#32 else 0#32) ?_ ?_
  · intro _ h1 hh1
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
          (fun h2 => (h2, ())) (fun h2 => h2 = if lit = b then h1 ||| 2#32 else h1) ?_ ?_
        · intro _ h2 hh2
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                (fun h3 => (h3, ()))
                (fun h3 => h3 = if lit = cl then h2 ||| 4#32 else h2) ?_ ?_
              · intro _ h3 hh3
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_state_pure (ts := []) (α := Unit)
                      (fun _ => ()) (fun _ => True) ?_ ?_
                    · intro _ _ _
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hfl := ht_hit_flags lit a b cl
                          dsimp only at hfl
                          rw [← hh1, ← hh2, ← hh3] at hfl
                          exact hfl.1
                        · ftactic =>
                            have hfl := ht_hit_flags lit a b cl
                            dsimp only at hfl
                            rw [← hh1, ← hh2, ← hh3] at hfl
                            exact hfl.2.1
                        · ftactic =>
                            have hfl := ht_hit_flags lit a b cl
                            dsimp only at hfl
                            rw [← hh1, ← hh2, ← hh3] at hfl
                            exact hfl.2.2
                    · intro J6 hJ6
                      sym =>
                        fsteps_nogrp
                        · ftactic => first | exact hJc2 | exact hJ6 () trivial
                        · ftactic => first | exact hJc2 | exact hJ6 () trivial
              · intro J5 hJ5
                sym =>
                  fsteps_nogrp
                  · ftactic => exact (ite_eq_left_of_eq_true _ _ (eq_true ‹_›)).symm
                  · ftactic => exact (ite_eq_right_of_eq_false _ _ (eq_false ‹_›)).symm
        · intro J4 hJ4
          sym =>
            fsteps_nogrp
            · ftactic => exact (ite_eq_left_of_eq_true _ _ (eq_true ‹_›)).symm
            · ftactic => exact (ite_eq_right_of_eq_false _ _ (eq_false ‹_›)).symm
  · intro J3 hJ3
    sym =>
      fsteps_nogrp
      · ftactic => exact (ite_eq_left_of_eq_true _ _ (eq_true ‹_›)).symm
      · ftactic => exact (ite_eq_right_of_eq_false _ _ (eq_false ‹_›)).symm

/-- FrameCalc WP soundness proof for `kissat_has_ternary` against
`Spec.Watch.hasTernarySpec`. -/
public theorem kissat_has_ternary_wp (Γ : Env) :
    ∀ a m Q X, hasTernarySpec a m Q X →
      Func.wp Γ kissat_has_ternary_body a m Q X := by
  rintro ⟨hp, a, b, cl, ⟨⟩⟩ m0 Q X ⟨h, F_cur, vs, R, hb, hlen, hac, hnd, hmw, hvs, ha_lt, hm0, hQ⟩
  have hmem0 := htMem_of_arrSet hm0
  clear hm0
  have hmx := hb.hdr.max_vars_lt; have hwc := hb.hdr.wcap_lt; have hac_lt := hb.arena_cap_lt
  unfold dimacsBound at hmx hwc hac_lt
  have hcv := hb.hdr.cur_vars_le; have hwle := hb.hdr.wlen_le; have hale := hb.arena_len_le
  have hv := hlen .values (by decide)
  have hwv := hlen .watch_vec (by decide)
  have har := hlen .arena (by decide)
  have hwl := hlen .watch_stk (by decide)
  change vs.values.length = 2 * h.max_vars.toNat at hv
  change vs.watch_vec.length = 4 * h.max_vars.toNat at hwv
  change vs.arena.length = h.arena_cap.toNat at har
  change vs.watch_stk.length = h.wcap.toNat at hwl
  have hwat := modeWatchesInv_to_watches hmw
  have ha_v : a.toNat < vs.values.length := by omega
  have ha_w1 : 2 * a.toNat + 1 < vs.watch_vec.length := by omega
  dsimp only [Func.wp, kissat_has_ternary_body]
  sym =>
    fsteps_nogrp
    · ftactic => intro hft; cases hft
    · ftactic => {
  refine wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
    (fun st => (st.1, st.2, ()))
    (fun st => st.1.toNat < 2 * h.cur_vars.toNat ∧
      st.2 = vs.watch_vec[2 * st.1.toNat + 1]?.getD 0#32) ?_ ?_
  · intro _ ⟨scan1, min1⟩ ⟨hsc1_lt, hmin1⟩
    dsimp only at hsc1_lt hmin1
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
          (fun st => (st.1, st.2, ()))
          (fun st => st.1.toNat < 2 * h.cur_vars.toNat ∧
            st.2 = vs.watch_vec[2 * st.1.toNat + 1]?.getD 0#32) ?_ ?_
        · intro _ ⟨scan, mn⟩ ⟨hsc_lt, hmin⟩
          dsimp only at hsc_lt hmin
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic => intro h; cases h
            · ftactic => {
          have hsc_w0 : 2 * scan.toNat < vs.watch_vec.length := by omega
          have hsc_w1 : 2 * scan.toNat + 1 < vs.watch_vec.length := by omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_state_pure (ts := [.bool]) (α := Bool) (fun d => (d, ()))
                  (fun d => d = true ↔ a ≠ b ∧ a ≠ cl ∧ b ≠ cl) ?_ ?_
                · intro _ dist hdist_iff
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join_state_pure (ts := [i64]) (α := Nat)
                          (fun p => (BitVec.ofNat 64 p, ())) (fun _ => True) ?_ ?_
                        · intro _ _ _; rw [Blocks.get_here]
                          sym => fsteps; ftactic => intro h; cases h
                        · intro Js hJs
                          have hbd_sc := hwat.layout.bounds scan.toNat hsc_lt
                          let off : Nat := watchOff vs.watch_vec scan.toNat
                          let mnN : Nat := watchSize vs.watch_vec scan.toNat
                          have hoff_eq : off = vs.watch_vec[2 * scan.toNat].toNat := by
                            unfold off watchOff
                            rw [List.getElem?_eq_getElem hsc_w0, Option.getD_some]
                          have hmn_eq : mnN = mn.toNat := by
                            unfold mnN watchSize
                            rw [hmin, List.getElem?_eq_getElem hsc_w1, Option.getD_some]
                          sym => fsteps_nogrp; ftactic => {
                          refine wp_while_state_pure (ts := [i64]) (α := Nat)
                            (fun p => (BitVec.ofNat 64 p, ())) (fun p => off + mnN - p)
                            (fun p => off ≤ p ∧ p ≤ off + mnN ∧
                              WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
                                vs.watch_stk scan.toNat p (off + mnN - p)) ?_ ?_
                          · intro Js_1 hJs1
                            sym =>
                              fsteps
                              ftactic =>
                                rw [show BitVec.setWidth 64 vs.watch_vec[2 * scan.toNat] =
                                    BitVec.ofNat 64 off from by
                                  apply BitVec.eq_of_toNat_eq
                                  rw [wt_bv32_setWidth64, wt_bv64_ofNat (by omega), ← hoff_eq]]
                                exact hJs1 off ⟨Nat.le_refl _, by omega, by
                                  simpa only [Nat.add_sub_cancel_left] using
                                    hwat.slices scan.toNat hsc_lt⟩
                          · intro Js_1 p ⟨hp_ge, hp_le, hsl⟩ ih
                            rw [Blocks.get_here]; dsimp only
                            have hlt_w : p < vs.watch_stk.length ∨ p = off + mnN := by omega
                            have hp1_n : (BitVec.ofNat 64 p).toNat + BitVec.toNat (1 : BitVec 64) =
                                p + 1 := by
                              rw [wt_bv64_ofNat (by omega),
                                show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
                            have hp2_n : (BitVec.ofNat 64 p + 1).toNat +
                                BitVec.toNat (1 : BitVec 64) = p + 2 := by
                              rw [BitVec.toNat_add, wt_bv64_ofNat (by omega),
                                show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            sym =>
                              fsteps_nogrp
                              · ftactic => rw [hp1_n]; omega
                              · ftactic =>
                                  rw [hp1_n]
                                  generalize hrem_eq : off + mnN - p = rem at hsl
                                  cases hsl with
                                  | empty => omega
                                  | bin _ hflag _ _ _ hrest =>
                                    exact ⟨by omega, by omega, by
                                      rw [show off + mnN - (p + 1) = off + mnN - p - 1 by omega,
                                        hrem_eq]
                                      exact hrest⟩
                                  | large h0 _ hflag _ _ _ =>
                                    rw [List.getElem?_eq_getElem (by omega)] at h0
                                    simp only [Option.some.injEq] at h0
                                    exfalso; apply ‹¬vs.watch_stk[p] &&& 0x80000000#32 = 0#32›
                                    rw [h0]; exact hflag
                              · ftactic =>
                                  generalize hrem_eq : off + mnN - p = rem at hsl
                                  cases hsl with
                                  | empty => omega
                                  | bin h0 hflag _ _ _ _ =>
                                    rw [List.getElem?_eq_getElem (by omega)] at h0
                                    simp only [Option.some.injEq] at h0
                                    exfalso; apply hflag; rwa [← h0]
                                  | large _ _ _ _ _ _ => omega
                              · ftactic => {
                                  generalize hrem_eq : off + mnN - p = rem at hsl
                                  cases hsl with
                                  | empty => omega
                                  | bin h0 hflag _ _ _ _ =>
                                    rw [List.getElem?_eq_getElem (by omega)] at h0
                                    simp only [Option.some.injEq] at h0
                                    exfalso; apply hflag; rwa [← h0]
                                  | large h0 h1 hflag hcr_lt hcr_mem hrest =>
                                    rename_i rem' w0' cr
                                    have h1' : vs.watch_stk[p + 1] = cr := by
                                      rw [List.getElem?_eq_getElem (by omega)] at h1
                                      exact Option.some.inj h1
                                    have hcr_wf := hac.refs_wf cr.toNat hcr_mem
                                    have hcr_ar : cr.toNat < vs.arena.length := by omega
                                    have hcr2_ar : cr.toNat + 2 < vs.arena.length := by omega
                                    have h_s2_lt : off + mnN - ((BitVec.ofNat 64 p + 1).toNat +
                                        BitVec.toNat (1 : BitVec 64)) < off + mnN - p := by
                                      rw [hp2_n]; omega
                                    have h_s2_inv : off ≤ (BitVec.ofNat 64 p + 1).toNat +
                                          BitVec.toNat (1 : BitVec 64) ∧
                                        (BitVec.ofNat 64 p + 1).toNat +
                                          BitVec.toNat (1 : BitVec 64) ≤ off + mnN ∧
                                        WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
                                          vs.arena vs.watch_stk scan.toNat
                                          ((BitVec.ofNat 64 p + 1).toNat +
                                            BitVec.toNat (1 : BitVec 64))
                                          (off + mnN - ((BitVec.ofNat 64 p + 1).toNat +
                                            BitVec.toNat (1 : BitVec 64))) := by
                                      rw [hp2_n]; exact ⟨by omega, by omega, by
                                        rw [show off + mnN - (p + 2) = rem' by omega]; exact hrest⟩
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact h_s2_lt
                                      · ftactic => exact h_s2_inv
                                      · ftactic => exact h_s2_lt
                                      · ftactic => exact h_s2_inv
                                      · ftactic => {
                                    let sz : Nat := vs.arena[cr.toNat + 2].toNat
                                    have hsz_eq : sz = arenaClauseSize vs.arena cr.toNat := by
                                      unfold arenaClauseSize
                                      rw [List.getElem?_eq_getElem hcr2_ar, Option.getD_some]
                                    have hbd_ar : cr.toNat + 3 + sz ≤ vs.arena.length := by omega
                                    have hhc_ar : vs.arena[cr.toNat] &&& 4718592#32 = 0#32 := by
                                      have hp1_l : vs.watch_stk[p + 1].toNat < vs.arena.length := by
                                        rw [h1']; exact hcr_ar
                                      have he := ‹(vs.arena[vs.watch_stk[p + 1].toNat]'hp1_l) &&&
                                        4718592#32 = 0#32›
                                      have hopt : vs.arena[vs.watch_stk[p + 1].toNat]? =
                                          vs.arena[cr.toNat]? := by rw [h1']
                                      rw [List.getElem?_eq_getElem hp1_l,
                                        List.getElem?_eq_getElem hcr_ar] at hopt
                                      exact (Option.some.inj hopt) ▸ he
                                    have hng : arenaClauseGarb vs.arena cr.toNat = false :=
                                      ht_garb_false hcr_ar hhc_ar
                                    have hend_eq : (BitVec.setWidth 64 cr + 3#64 +
                                        BitVec.setWidth 64 vs.arena[cr.toNat + 2]).toNat =
                                        cr.toNat + 3 + sz := by
                                      rw [BitVec.toNat_add, BitVec.toNat_add, wt_bv32_setWidth64,
                                        wt_bv32_setWidth64,
                                        show (3#64 : BitVec 64).toNat = 3 from rfl,
                                        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                                    refine wp_join_state_pure (ts := [i32, i32, i64])
                                      (α := BitVec 32 × BitVec 32 × Nat)
                                      (fun s => (s.1, s.2.1, BitVec.ofNat 64 s.2.2, ()))
                                      (fun s => s.1 = 3#32 → s.2.1 = 7#32 → dist = true →
                                        (cnfOfClauses F_cur).EntailsClause
                                          (cnfClause [a.toNat, b.toNat, cl.toNat])) ?_ ?_
                                    · intro _ ⟨nf, mask, q⟩ hpost
                                      dsimp only at hpost; rw [Blocks.get_here]; dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            intro _ hab hacl hbcl
                                            exact hpost (by assumption) (by assumption)
                                              (hdist_iff.mpr ⟨hab, hacl, hbcl⟩)
                                        · ftactic => exact h_s2_lt
                                        · ftactic => exact h_s2_inv
                                        · ftactic => exact h_s2_lt
                                        · ftactic => exact h_s2_inv
                                    · intro Jc2 hJc2; sym => fsteps_nogrp; ftactic => {
                                      refine wp_while_state_pure (ts := [i32, i32, i64])
                                        (α := Nat × BitVec 32 × Nat)
                                        (fun s => (BitVec.ofNat 32 s.1, s.2.1,
                                          BitVec.ofNat 64 (cr.toNat + 3 + s.2.2), ()))
                                        (fun s => sz - s.2.2)
                                        (fun s => HtClauseInv vs.values vs.arena a b cl
                                          cr.toNat sz dist s) ?_ ?_
                                      · intro Js_2 hJs2; sym => fsteps; ftactic =>
                                          rw [h1', show BitVec.setWidth 64 cr + 3 =
                                              BitVec.ofNat 64 (cr.toNat + 3 + 0) from by
                                            apply BitVec.eq_of_toNat_eq
                                            rw [BitVec.toNat_add, wt_bv32_setWidth64,
                                              show BitVec.toNat (3 : BitVec 64) = 3 from rfl,
                                              Nat.mod_eq_of_lt (by omega),
                                              wt_bv64_ofNat (by omega)]]
                                          exact hJs2 (0, 0#32, 0) ⟨Nat.zero_le _, Nat.zero_le _,
                                            fun _ => ⟨fun _ hk => by omega, by simp,
                                              fun h => absurd h (by decide),
                                              fun h => absurd h (by decide),
                                              fun h => absurd h (by decide)⟩⟩
                                      · intro Js_2 ⟨nf, mask, i⟩ hinv ih2
                                        rw [Blocks.get_here]; dsimp only
                                        have hi_le : i ≤ sz := hinv.2.1
                                        have hidx_ar :
                                            cr.toNat + 3 + i < vs.arena.length ∨ i = sz := by omega
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => {
  have hp1_ar2 : vs.watch_stk[p + 1].toNat + 2 < vs.arena.length := by rw [h1']; exact hcr2_ar
  have hi_lt : i < sz := by
    have hc_lt := ‹vs.watch_stk[p + 1].toNat + 3 +
      (vs.arena[vs.watch_stk[p + 1].toNat + 2]'hp1_ar2).toNat > cr.toNat + 3 + i›
    simp only [h1'] at hc_lt; omega
  have hi_ar : i + cr.toNat + 3 < vs.arena.length := by omega
  have hcri_ar : cr.toNat + 3 + i < vs.arena.length := by omega
  let lit := vs.arena[i + cr.toNat + 3]
  have hlit_eq : lit = vs.arena[cr.toNat + 3 + i] := by
    have ho : vs.arena[i + cr.toNat + 3]? = vs.arena[cr.toNat + 3 + i]? := by
      rw [show i + cr.toNat + 3 = cr.toNat + 3 + i by omega]
    rw [List.getElem?_eq_getElem hi_ar, List.getElem?_eq_getElem hcri_ar] at ho
    exact Option.some.inj ho
  have hlit_mem : lit.toNat ∈ arenaClauseLits vs.arena cr.toNat :=
    (ht_clauseLits_mem_iff (hsz_eq ▸ hbd_ar)).mpr ⟨i, hsz_eq ▸ hi_lt, by
      rw [List.getElem?_eq_getElem hcri_ar, Option.getD_some, ← hlit_eq]⟩
  have hlit_v : lit.toNat < vs.values.length := by
    have := hac.lits_lt cr.toNat hcr_mem hng _ hlit_mem; omega
  have hi1_n : BitVec.ofNat 64 (cr.toNat + 3 + i) + 1 =
      BitVec.ofNat 64 (cr.toNat + 3 + (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, wt_bv64_ofNat (by omega), wt_bv64_ofNat (by omega),
      show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [hi1_n]
        exact hJc2 (BitVec.ofNat 32 nf, 8#32, cr.toNat + 3 + (i + 1)) fun _ hmk => by
          dsimp only at hmk; exact absurd hmk (by decide)
    · ftactic =>
        refine wp_join_state_pure (ts := [i32, i32]) (α := Nat × BitVec 32)
          (fun s => (BitVec.ofNat 32 s.1, s.2, ()))
          (fun s => HtClauseInv vs.values vs.arena a b cl cr.toNat sz dist (s.1, s.2, i + 1))
          ?_ ?_
        · intro _ ⟨nf', msk'⟩ hinv'; rw [Blocks.get_here]; dsimp only
          sym => fsteps_nogrp; ftactic =>
            rw [hi1_n]; exact ih2 (nf', msk', i + 1) (by dsimp only; omega) hinv'
        · intro Jst hJst
          sym =>
            fsteps_nogrp
            · ftactic =>
                rw [hi1_n]
                exact hJc2 (BitVec.ofNat 32 nf + 1, 8#32, cr.toNat + 3 + (i + 1)) fun _ hmk => by
                  dsimp only at hmk; exact absurd hmk (by decide)
            · ftactic =>
                have hv0 : vs.values[lit.toNat] = 0#8 := ht_sext8_eq_zero ‹_›
                have hnf3 : nf + 1 ≤ 3 := by
                  have hnf_l := hinv.1
                  have hnl : ¬BitVec.toNat (3 : BitVec 32) <
                      (nf + BitVec.toNat (1 : BitVec 32)) % 2 ^ 32 := by assumption
                  rw [show BitVec.toNat (3 : BitVec 32) = 3 from rfl,
                    show BitVec.toNat (1 : BitVec 32) = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)] at hnl
                  omega
                have hv_eq : vs.values[(vs.arena[cr.toNat + 3 + i]'hcri_ar).toNat]?.getD 0#8 =
                    0#8 := by
                  rw [← hlit_eq, List.getElem?_eq_getElem hlit_v, Option.getD_some]; exact hv0
                have hnf1 : BitVec.ofNat 32 nf + 1 = BitVec.ofNat 32 (nf + 1) := by
                  apply BitVec.eq_of_toNat_eq
                  have hnf_l := hinv.1
                  rw [BitVec.toNat_add, wt_bv32_ofNat (by omega), wt_bv32_ofNat (by omega),
                    show BitVec.toNat (1 : BitVec 32) = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
                rw [hi1_n, hnf1]
                refine ht_lit_hit_wp Γ Q X m0 Jst Jc2 lit a b cl mask
                  (BitVec.ofNat 32 (nf + 1)) (BitVec.ofNat 64 (cr.toNat + 3 + (i + 1))) dist
                  (hJc2 (BitVec.ofNat 32 (nf + 1), 8#32, cr.toNat + 3 + (i + 1)) fun _ hmk => by
                    dsimp only at hmk; exact absurd hmk (by decide))
                  fun hit h1 h2 h4 =>
                    hJst (nf + 1, mask ||| hit)
                      (ht_clause_step_unassigned hsz_eq hbd_ar hi_lt hnf3 hinv hv_eq
                        (fun hx => by rw [← hlit_eq]; exact h1 hx)
                        (fun hx => by rw [← hlit_eq]; exact h2 hx)
                        (fun hx => by rw [← hlit_eq]; exact h4 hx))
            · ftactic =>
                have hv_eq : vs.values[lit.toNat] =
                    vs.values[(vs.arena[cr.toNat + 3 + i]'hcri_ar).toNat]?.getD 0#8 := by
                  rw [← hlit_eq, List.getElem?_eq_getElem hlit_v, Option.getD_some]
                have hne1 : vs.values[lit.toNat] ≠ 1#8 := by
                  intro h1v
                  have hs : (0#32).slt (BitVec.signExtend 32
                      vs.values[vs.arena[i + cr.toNat + 3].toNat]) = false := by assumption
                  change (0#32).slt (BitVec.signExtend 32 vs.values[lit.toNat]) = false at hs
                  rw [h1v] at hs; revert hs; decide
                have hne0 : vs.values[lit.toNat] ≠ 0#8 := by
                  intro h0v
                  have hnz : BitVec.signExtend 32
                      vs.values[vs.arena[i + cr.toNat + 3].toNat] ≠ 0#32 := by assumption
                  apply hnz
                  change BitVec.signExtend 32 vs.values[lit.toNat] = 0#32
                  rw [h0v]; rfl
                exact hJst (nf, mask)
                  (ht_clause_step_skip hsz_eq hbd_ar hi_lt hinv hv_eq hne1 hne0) }
                                          · ftactic =>
                                              have hp1_ar2 : vs.watch_stk[p + 1].toNat + 2 <
                                                  vs.arena.length := by rw [h1']; exact hcr2_ar
                                              have hi_eq : i = sz := by
                                                have h_ex := ‹vs.watch_stk[p + 1].toNat + 3 +
                                                  (vs.arena[vs.watch_stk[p + 1].toNat + 2]'hp1_ar2
                                                    ).toNat ≤ cr.toNat + 3 + i›
                                                simp only [h1'] at h_ex; omega
                                              subst hi_eq
                                              refine hJc2 (BitVec.ofNat 32 nf, mask,
                                                  cr.toNat + 3 + sz) fun hnf hmk hd => ?_
                                              have hnf3 : nf = 3 := by
                                                have := hinv.1
                                                have hn := congrArg BitVec.toNat hnf
                                                rw [wt_bv32_ofNat (by omega)] at hn; exact hn
                                              subst hnf3 hmk hd
                                              exact ht_clause_post hac hvs hcr_mem hng hsz_eq hbd_ar
                                                (hdist_iff.mp rfl) hinv } } }
                              · ftactic => try trivial }
                · intro Jd hJd
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨fun _ => ⟨‹a ≠ b›, ‹a ≠ cl›, ‹b ≠ cl›⟩, fun _ => rfl⟩
                    · ftactic =>
                        exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, h⟩ => absurd ‹b = cl› h⟩
                    · ftactic =>
                        exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => absurd ‹a = cl› h⟩
                    · ftactic =>
                        exact ⟨fun h => Bool.noConfusion h, fun ⟨h, _, _⟩ => absurd ‹a = b› h⟩ }
        · intro Jc hJc
          sym =>
            fsteps_nogrp
            · ftactic => intro h; cases h
            · ftactic =>
                refine wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
                  (fun st => (st.1, st.2, ()))
                  (fun st => st.1.toNat < 2 * h.cur_vars.toNat ∧
                    st.2 = vs.watch_vec[2 * st.1.toNat + 1]?.getD 0#32) ?_ ?_
                · intro _ ⟨sc', mn'⟩ hm'
                  rw [Blocks.get_here]; dsimp only
                  sym => fsteps; exact hJc (sc', mn') hm'
                · intro Jc' hJc'
                  have hcl_lt : cl.toNat < 2 * h.cur_vars.toNat := by assumption
                  have hcl_w1 : 2 * cl.toNat + 1 < vs.watch_vec.length := by omega
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact hJc' (cl, vs.watch_vec[2 * cl.toNat + 1]'hcl_w1)
                          ⟨hcl_lt, by rw [List.getElem?_eq_getElem hcl_w1, Option.getD_some]⟩
                    · ftactic => exact hJc' (scan1, min1) ⟨hsc1_lt, hmin1⟩
            · ftactic => exact hJc (scan1, min1) ⟨hsc1_lt, hmin1⟩
  · intro Jb hJb
    sym =>
      fsteps_nogrp
      · ftactic => intro h; cases h
      · ftactic =>
          refine wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
            (fun st => (st.1, st.2, ()))
            (fun st => st.1.toNat < 2 * h.cur_vars.toNat ∧
              st.2 = vs.watch_vec[2 * st.1.toNat + 1]?.getD 0#32) ?_ ?_
          · intro _ ⟨sc', mn'⟩ hm'
            rw [Blocks.get_here]; dsimp only
            sym => fsteps; exact hJb (sc', mn') hm'
          · intro Jb' hJb'
            have hb_lt : b.toNat < 2 * h.cur_vars.toNat := by assumption
            have hb_w1 : 2 * b.toNat + 1 < vs.watch_vec.length := by omega
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact hJb' (b, vs.watch_vec[2 * b.toNat + 1]'hb_w1)
                    ⟨hb_lt, by rw [List.getElem?_eq_getElem hb_w1, Option.getD_some]⟩
              · ftactic =>
                  exact hJb' (a, vs.watch_vec[2 * a.toNat + 1]'ha_w1)
                    ⟨ha_lt, by rw [List.getElem?_eq_getElem ha_w1, Option.getD_some]⟩
      · ftactic =>
          exact hJb (a, vs.watch_vec[2 * a.toNat + 1]'ha_w1)
            ⟨ha_lt, by rw [List.getElem?_eq_getElem ha_w1, Option.getD_some]⟩ }

end LeanQbe.T.Examples.Kissat.Proofs.Watch
