/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_impl
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers2
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.ControlComb

/-!
# Soundness Proof of `kissat_vivify_simplify` (`Proofs.Vivify.kissat_vivify_simplify`)

Zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`framecalc.check = true`, `framecalc.canonAddr = true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem viv_bv64_word_off (x : BitVec 32) (k : Nat)
    (hk : x.toNat + k < 2 * dimacsBound) :
    ((BitVec.setWidth 64 x + BitVec.ofNat 64 k) * 4#64).toNat / 4 = x.toNat + k := by
  have hbd : x.toNat + k < 2 ^ 62 := by unfold dimacsBound at hk; omega
  have hxlt : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    show 4 % 2 ^ 64 = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem viv_bv64_word_off2 (x y : BitVec 32) (k : Nat)
    (hk : x.toNat + k + y.toNat < 2 * dimacsBound) :
    ((BitVec.setWidth 64 x + BitVec.ofNat 64 k + BitVec.setWidth 64 y) * 4#64).toNat / 4 =
      x.toNat + k + y.toNat := by
  have hbd : x.toNat + k + y.toNat < 2 ^ 62 := by unfold dimacsBound at hk; omega
  have hxlt : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
  have hylt : y.toNat < 2 ^ 64 := Nat.lt_trans y.isLt (by decide)
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    show 4 % 2 ^ 64 = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem viv_bv32_succ_toNat (x : BitVec 32) (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem viv_bv8_eq_zero_of_sext32 {b : BitVec 8}
    (h : BitVec.signExtend 32 b = 0#32) : b = 0#8 := by
  ext i hi
  have := congrArg (fun x : BitVec 32 => x[i]'(by omega)) h
  simpa [BitVec.getElem_signExtend, hi] using this

private theorem viv_bv8_ne_zero_of_sext32_ne {b : BitVec 8}
    (h : BitVec.signExtend 32 b ≠ 0#32) : b ≠ 0#8 :=
  fun hb => h (by subst hb; rfl)

private theorem viv_simplify_shrink_fin
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {cref hdr0 old_sz_bv nsz nh0 nhdr : BitVec 32} {hp : BitVec 64}
    {arL ar_in ar_shrk ar_fin : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]}
    {m3 : Mem 64}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hcfg02 : h0.CfgEq h2) (hl2 : h2.cur_level = 0#64) (hdm2 : h2.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hfr2 : h2.first_reducible = h0.first_reducible)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len) (hoom2 : h2.oom = h0.oom)
    (hbin2 : BinOnlyWatchesInv F_cur h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk →
      BinOnlyWatchesInv F_cur h2.cur_vars.toNat h2.wlen.toNat vs2.watch_vec vs2.watch_stk)
    (har2 : vs2.arena = vs0.arena)
    (hun2 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
    (hgu2 : vs2.glue_used[23]? = vs0.glue_used[23]?)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hgarb2 : arenaClauseGarb vs2.arena cref.toNat = false)
    (hcref2_lt : cref.toNat + 2 < vs2.arena.length)
    (hhdr0 : hdr0 = arenaHdr vs2.arena cref.toNat)
    (hold_bv : old_sz_bv = vs2.arena[cref.toNat + 2]'hcref2_lt)
    (hold_bd : cref.toNat + 3 + old_sz_bv.toNat ≤ h2.arena_len.toNat)
    (har2_bd : h2.arena_len.toNat ≤ vs2.arena.length)
    (hnsz3 : 3 ≤ nsz.toNat) (hnsz_lt : nsz.toNat < old_sz_bv.toNat)
    (har_in_eq : ar_in = (arL.set (cref.toNat + 2) nsz).set (cref.toNat + 1) 2#32)
    (harL_len : arL.length = vs2.arena.length)
    (hin : ∀ j < nsz.toNat,
      arL[cref.toNat + 3 + j]? = (vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat)[j]?)
    (hout : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ q → arL[q]? = vs2.arena[q]?)
    (hkept_len : (vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).length = nsz.toNat)
    (hlits_lt : ∀ l ∈ vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat,
      l.toNat < 2 * h2.cur_vars.toNat)
    (h_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).map BitVec.toNat)))
    (h_nodup : (List.map (· / 2)
      ((vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).map BitVec.toNat)).Nodup)
    (hnh0 : nh0 = if hdr0 &&& 4194304#32 ≠ 0#32 then
      (if (hdr0 &&& 524287#32) ≥ nsz then
        (hdr0 &&& ~~~524287#32) ||| ((nsz - 1#32) &&& 524287#32)
      else hdr0) else hdr0)
    (hnhdr : nhdr = (if hdr0 &&& 8388608#32 = 0#32 then nh0 ||| 8388608#32 else nh0))
    (har_s : ar_shrk = (if hdr0 &&& 8388608#32 = 0#32
      then ar_in.set (cref.toNat + 3 + old_sz_bv.toNat - 1) 4294967295#32 else ar_in))
    (har_s_len : ar_shrk.length = vs2.arena.length)
    (har_fin : ar_fin = ar_shrk.set cref.toNat nhdr)
    (hQ : ∀ r h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m')
    (hm3 : (Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar_fin ⋆
      array (t := i8) h2.values vs2.values ⋆ ArrSet h2 vivSimpRemArrs vs2 ⋆ R) m3) :
    Q (0#64, ()) m3 := by
  have hsz_a2 : arenaClauseSize vs2.arena cref.toNat = old_sz_bv.toNat := by
    unfold arenaClauseSize
    rw [hold_bv, List.getElem?_eq_getElem hcref2_lt, Option.getD_some]
  have harf_eq : ar_fin =
      (if arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
       then ((arL.set (cref.toNat + 2) (BitVec.ofNat 32 nsz.toNat)).set
         (cref.toNat + 1) 2#32).set
         (cref.toNat + 3 + arenaClauseSize vs2.arena cref.toNat - 1) 4294967295#32
       else (arL.set (cref.toNat + 2) (BitVec.ofNat 32 nsz.toNat)).set
         (cref.toNat + 1) 2#32).set cref.toNat nhdr := by
    have hbv : BitVec.ofNat 32 nsz.toNat = nsz := BitVec.eq_of_toNat_eq (by simp)
    rw [har_fin, har_s, har_in_eq, hbv, hsz_a2, ← hhdr0]
  have hbits := viv_bv32_glue_shrk_bits hdr0 nsz
  have hlits_eq : arenaClauseLits ar_fin cref.toNat =
      (vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).map BitVec.toNat := by
    have hsz_f : arenaClauseSize ar_fin cref.toNat = nsz.toNat := by
      unfold arenaClauseSize
      rw [harf_eq, hsz_a2, List.getElem?_set_ne (by omega)]
      split
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by rw [harL_len]; omega)]; simp
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [harL_len]; omega)]; simp
    have hbd_f : cref.toNat + 3 + nsz.toNat ≤ ar_fin.length := by
      rw [har_fin, List.length_set, har_s_len]; omega
    rw [viv_slice_eq_range_map hsz_f hbd_f]
    congr 1
    refine List.ext_getElem (by simp [hkept_len]) fun j hj _ => ?_
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range]
    have h_in := hin j hj
    have harf_j : ar_fin[cref.toNat + 3 + j]? = arL[cref.toNat + 3 + j]? := by
      rw [harf_eq, hsz_a2, List.getElem?_set_ne (by omega)]
      split
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    rw [harf_j, h_in, List.getElem?_eq_getElem (by rw [hkept_len]; exact hj), Option.getD_some]
  have hlits_lt_f : ∀ l ∈ arenaClauseLits ar_fin cref.toNat, l < 2 * h2.cur_vars.toNat := by
    rw [hlits_eq]; intro l hl; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl; exact hlits_lt x hx
  have hnh0_ite : nh0 =
      (if hdr0 &&& 4194304#32 ≠ 0#32 ∧ hdr0 &&& 524287#32 ≥ nsz then
        (hdr0 &&& ~~~524287#32) ||| ((nsz - 1#32) &&& 524287#32) else hdr0) := by
    rw [hnh0]
    by_cases h1 : hdr0 &&& 4194304#32 ≠ 0#32 <;>
      by_cases h2c : (hdr0 &&& 524287#32) ≥ nsz <;> simp [h1, h2c]
  have hnh1_eq : nhdr = (let nh0' := if hdr0 &&& 4194304#32 ≠ 0#32 ∧
        hdr0 &&& 524287#32 ≥ nsz then
      (hdr0 &&& ~~~524287#32) ||| ((nsz - 1#32) &&& 524287#32) else hdr0;
      if nh0' &&& 8388608#32 = 0#32 then nh0' ||| 8388608#32 else nh0') := by
    by_cases h8 : hdr0 &&& 8388608#32 = 0#32
    · have h8' := hbits.2.2.2.2.2.mpr h8
      rw [hnhdr, hnh0_ite, ite_eq_left_of_eq_true _ _ (eq_true h8)]
      dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true h8')]
    · have h8' : ¬ ((if hdr0 &&& 4194304#32 ≠ 0#32 ∧ hdr0 &&& 524287#32 ≥ nsz then
          (hdr0 &&& ~~~524287#32) ||| ((nsz - 1#32) &&& 524287#32) else hdr0) &&&
          8388608#32 = 0#32) := fun h => h8 (hbits.2.2.2.2.2.mp h)
      rw [hnhdr, hnh0_ite, ite_eq_right_of_eq_false _ _ (eq_false h8)]
      dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false h8')]
  have hscw := viv_simplify_shrink_cw hb2 hlen2 hcw2
    (by rw [har2, hal2]; exact hnd0) hl2 hdm2 href2 hgarb2 hnsz3
    (by rw [hsz_a2]; exact hnsz_lt) harL_len
    (fun q hq => hout q (by rcases hq with h | h; exact Or.inl h; exact Or.inr (by omega)))
    harf_eq
    (by rw [hnh1_eq, ← hhdr0]
        exact ⟨hbits.1, hbits.2.1, hbits.2.2.1, hbits.2.2.2.1, hbits.2.2.2.2.1⟩)
    hlits_lt_f (by rw [hlits_eq]; exact h_nodup) (by rw [hlits_eq]; exact h_ent)
  let vs_f := { vs2 with arena := ar_fin }
  have hvs_rem : ArrSet h2 vivSimpRemArrs vs2 = ArrSet h2 vivSimpRemArrs vs_f := by
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .arena := fun h => by subst h; simp [vivSimpRemArrs] at ha
    cases a <;> first | exact False.elim (hne rfl) | rfl
  have hm_f : (Eq (h2.At hp) ⋆ ArrSet h2 vivSimplifyArrs vs_f ⋆ R) m3 := by
    apply viv_simplify_merge_of_carved; rw [← hvs_rem]; exact hm3
  exact viv_simplify_shrink_post (r := 0#64) hb2 hscw.1 hscw.2.1 hscw.2.2.1 hcfg02
    rfl hl2 hdm2 hcv2 hal2 hfr2 hpr2 hfl2 htl2 hmcl2 hext2
    rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => hoom2)
    (fun h2c => False.elim (by cases h2c)) hbin2
    (by rw [hscw.2.2.2.1, har2, hal2]) hun2
    (fun a ha => by
      have hne : a ≠ .arena := fun h => ha (h ▸ by decide)
      cases a <;> first | exact False.elim (hne rfl) | rfl)
    hgu2 (Or.inl rfl) (fun _ => ⟨hscw.2.2.2.2.1, hscw.2.2.2.2.2⟩) hQ hm_f

private theorem viv_simplify_shrink_wp {Γ : Env}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {cref hdr0 old_sz_bv nsz : BitVec 32} {hp ar_ptr : BitVec 64}
    {arL ar_in : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m_in : Mem 64}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hcfg02 : h0.CfgEq h2) (hl2 : h2.cur_level = 0#64) (hdm2 : h2.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hfr2 : h2.first_reducible = h0.first_reducible)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len) (hoom2 : h2.oom = h0.oom)
    (hbin2 : BinOnlyWatchesInv F_cur h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk →
      BinOnlyWatchesInv F_cur h2.cur_vars.toNat h2.wlen.toNat vs2.watch_vec vs2.watch_stk)
    (har2 : vs2.arena = vs0.arena)
    (hun2 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
    (hgu2 : vs2.glue_used[23]? = vs0.glue_used[23]?)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hgarb2 : arenaClauseGarb vs2.arena cref.toNat = false)
    (hcref_lt : cref.toNat < vs2.arena.length) (hcref2_lt : cref.toNat + 2 < vs2.arena.length)
    (hhdr0 : hdr0 = arenaHdr vs2.arena cref.toNat)
    (hold_bv : old_sz_bv = vs2.arena[cref.toNat + 2]'hcref2_lt)
    (hold_bd : cref.toNat + 3 + old_sz_bv.toNat ≤ h2.arena_len.toNat)
    (har2_bd : h2.arena_len.toNat ≤ vs2.arena.length)
    (hbd2 : cref.toNat + 3 + old_sz_bv.toNat < 2 * dimacsBound)
    (hnsz3 : 3 ≤ nsz.toNat) (hnsz_lt : nsz.toNat < old_sz_bv.toNat)
    (har_in_len : ar_in.length = vs2.arena.length)
    (har_in_eq : ar_in = (arL.set (cref.toNat + 2) nsz).set (cref.toNat + 1) 2#32)
    (harL_len : arL.length = vs2.arena.length)
    (hin : ∀ j < nsz.toNat,
      arL[cref.toNat + 3 + j]? = (vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat)[j]?)
    (hout : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ q → arL[q]? = vs2.arena[q]?)
    (hkept_len : (vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).length = nsz.toNat)
    (hlits_lt : ∀ l ∈ vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat,
      l.toNat < 2 * h2.cur_vars.toNat)
    (h_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).map BitVec.toNat)))
    (h_nodup : (List.map (· / 2)
      ((vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).map BitVec.toNat)).Nodup)
    (har_ptr : h2.arena = ar_ptr)
    (hQ : ∀ r h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m')
    (hm_in : (Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar_in ⋆
      array (t := i8) h2.values vs2.values ⋆ ArrSet h2 vivSimpRemArrs vs2 ⋆ R) m_in) :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun _ => Blocks.cons (fun p =>
          Expr.group (sig := [[i32]])
            (fun _ => Blocks.cons (fun p =>
              Expr.let_
                { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                  args := (Arg.var cref, PUnit.unit) } fun p_1 =>
              Expr.let_
                { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                  args := (Arg.var p_1.fst, Arg.imm 4, PUnit.unit) } fun p_2 =>
              Expr.let_
                { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                  args := (Arg.var ar_ptr, Arg.var p_2.fst, PUnit.unit) } fun p_3 =>
              Expr.store (t := i32) (Arg.var p.fst) (Arg.var p_3.fst)
                (Expr.ret (Arg.imm 0, PUnit.unit))) Blocks.nil)
            fun Js =>
            Expr.let_
              { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.and (Ty.bits 32),
                args := (Arg.var p.fst, Arg.imm 8388608, PUnit.unit) } fun p_1 =>
            Expr.let_
              { sig := [Ty.bits 32, Ty.bits 32],
                code := OpCode.cmp CmpOp.eq (Ty.bits 32) Ty.bool (by decide),
                args := (Arg.var p_1.fst, Arg.imm 0, PUnit.unit) } fun p_2 =>
            Expr.jnz (Arg.var p_2.fst)
              (Expr.let_
                { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                  args := (Arg.var cref, PUnit.unit) } fun p_3 =>
               Expr.let_
                 { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                   args := (Arg.var p_3.fst, Arg.imm 3, PUnit.unit) } fun p_4 =>
               Expr.let_
                 { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                   args := (Arg.var old_sz_bv, PUnit.unit) } fun p_5 =>
               Expr.let_
                 { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                   args := (Arg.var p_4.fst, Arg.var p_5.fst, PUnit.unit) } fun p_6 =>
               Expr.let_
                 { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.sub (Ty.bits 64),
                   args := (Arg.var p_6.fst, Arg.imm 1, PUnit.unit) } fun p_7 =>
               Expr.let_
                 { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                   args := (Arg.var p_7.fst, Arg.imm 4, PUnit.unit) } fun p_8 =>
               Expr.let_
                 { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                   args := (Arg.var ar_ptr, Arg.var p_8.fst, PUnit.unit) } fun p_9 =>
               Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_9.fst)
                 (Expr.let_
                   { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.or (Ty.bits 32),
                     args := (Arg.var p.fst, Arg.imm 8388608, PUnit.unit) } fun p =>
                  Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
              (Expr.jump Js.fst (Arg.var p.fst, PUnit.unit))) Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.and (Ty.bits 32),
            args := (Arg.var hdr0, Arg.imm 4194304, PUnit.unit) } fun p =>
        Expr.let_
          { sig := [Ty.bits 32, Ty.bits 32],
            code := OpCode.cmp CmpOp.ne (Ty.bits 32) Ty.bool (by decide),
            args := (Arg.var p.fst, Arg.imm 0, PUnit.unit) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_
            { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.and (Ty.bits 32),
              args := (Arg.var hdr0, Arg.imm 524287, PUnit.unit) } fun p =>
           Expr.group (sig := [[i32]])
             (fun _ => Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit))
               Blocks.nil) fun Js =>
           Expr.let_
             { sig := [Ty.bits 32, Ty.bits 32],
               code := OpCode.cmp CmpOp.uge (Ty.bits 32) Ty.bool (by decide),
               args := (Arg.var p.fst, Arg.var nsz, PUnit.unit) } fun p =>
           Expr.jnz (Arg.var p.fst)
             (Expr.let_
               { sig := [Ty.bits 32], code := OpCode.not (Ty.bits 32),
                 args := (Arg.imm 524287, PUnit.unit) } fun p =>
              Expr.let_
                { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.and (Ty.bits 32),
                  args := (Arg.var hdr0, Arg.var p.fst, PUnit.unit) } fun p =>
              Expr.let_
                { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.sub (Ty.bits 32),
                  args := (Arg.var nsz, Arg.imm 1, PUnit.unit) } fun p_1 =>
              Expr.let_
                { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.and (Ty.bits 32),
                  args := (Arg.var p_1.fst, Arg.imm 524287, PUnit.unit) } fun p_2 =>
              Expr.let_
                { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.or (Ty.bits 32),
                  args := (Arg.var p.fst, Arg.var p_2.fst, PUnit.unit) } fun p =>
              Expr.jump Js.fst (Arg.var p.fst, PUnit.unit))
             (Expr.jump Js.fst (Arg.var hdr0, PUnit.unit)))
          (Expr.jump Js.fst (Arg.var hdr0, PUnit.unit))) m_in := by
  rw [← har_ptr]
  let nh0_ref := if hdr0 &&& 4194304#32 ≠ 0#32 then
    (if (hdr0 &&& 524287#32) ≥ nsz then
      (hdr0 &&& ~~~524287#32) ||| ((nsz - 1#32) &&& 524287#32)
    else hdr0) else hdr0
  refine wp_join_group (ts := [i32]) (fun (nh0, ()) m1 =>
    m1 = m_in ∧ nh0 = nh0_ref) ?_ ?_
  · intro _ (nh0, ()) m1 ⟨hm1, hnh0⟩
    subst hm1; rw [Blocks.get_here]; dsimp only
    have hshrk_toNat : (((BitVec.setWidth 64 cref + 3#64 +
        BitVec.setWidth 64 old_sz_bv) - 1#64) * 4#64).toNat / 4 =
        cref.toNat + 3 + old_sz_bv.toNat - 1 := by
      have hbd : cref.toNat + 3 + old_sz_bv.toNat < 2 ^ 62 := by unfold dimacsBound at hbd2; omega
      have h1 : cref.toNat < 2 ^ 62 := by omega
      have h2 : old_sz_bv.toNat < 2 ^ 62 := by omega
      simp only [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_add,
        BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have hshrk_len : cref.toNat + 3 + old_sz_bv.toNat - 1 < ar_in.length := by
      rw [har_in_len]; omega
    refine wp_join_group (ts := [i32]) (fun (nhdr, ()) m2 => ∃ ar_shrk,
      nhdr = (if hdr0 &&& 8388608#32 = 0#32
        then nh0 ||| 8388608#32 else nh0) ∧
      ar_shrk = (if hdr0 &&& 8388608#32 = 0#32
        then ar_in.set (cref.toNat + 3 + old_sz_bv.toNat - 1) 4294967295#32 else ar_in) ∧
      ar_shrk.length = vs2.arena.length ∧
      (Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar_shrk ⋆
        array (t := i8) h2.values vs2.values ⋆
        ArrSet h2 vivSimpRemArrs vs2 ⋆ R) m2) ?_ ?_
    · intro _ (nhdr, ()) m2 ⟨ar_shrk, hnhdr, har_s, har_s_len, hm2⟩
      rw [Blocks.get_here]; dsimp only
      have hidx0 : ((BitVec.setWidth 64 cref) * 4#64).toNat / 4 = cref.toNat := by
        simpa using viv_bv64_word_off cref 0 (by omega)
      have hidx3 : ((BitVec.setWidth 64 cref + 3#64) * 4#64).toNat / 4 = cref.toNat + 3 :=
        viv_bv64_word_off cref 3 (by omega)
      have hidx4 : ((BitVec.setWidth 64 cref + 4#64) * 4#64).toNat / 4 = cref.toNat + 4 :=
        viv_bv64_word_off cref 4 (by omega)
      have hlen0 : cref.toNat < ar_shrk.length := by rw [har_s_len]; exact hcref_lt
      have hlen3 : cref.toNat + 3 < ar_shrk.length := by rw [har_s_len]; omega
      have hlen4 : cref.toNat + 4 < ar_shrk.length := by rw [har_s_len]; omega
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m3 ar_fin har_fin hlen_fin hm3
          rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm3
          exact viv_simplify_shrink_fin hb2 hlen2 hcw2 hnd0 hcfg02 hl2 hdm2 hcv2 hal2 hfr2
            hpr2 hfl2 htl2 hmcl2 hext2 hoom2 hbin2 har2 hun2 hgu2 href2 hgarb2 hcref2_lt
            hhdr0 hold_bv hold_bd har2_bd hnsz3 hnsz_lt har_in_eq harL_len hin hout
            hkept_len hlits_lt h_ent h_nodup hnh0 hnhdr har_s har_s_len har_fin hQ hm3
    · intro Js2 hJs2
      dsimp only
      have hsw : hdr0 &&& 8388608#32 = 0#32 ↔ nh0 &&& 8388608#32 = 0#32 := by
        rw [hnh0]; dsimp only [nh0_ref]
        split
        · split
          · simp only [BitVec.and_or_distrib_right, BitVec.and_assoc,
              show (524287#32 &&& 8388608#32) = 0#32 from rfl,
              show (~~~524287#32 &&& 8388608#32) = 8388608#32 from rfl,
              BitVec.and_zero, BitVec.or_zero]
          · exact Iff.rfl
        · exact Iff.rfl
      sym =>
        fsteps_nogrp
        · ftactic =>
            have h8_0 : nh0 &&& 8388608#32 = 0#32 := by assumption
            rename_i m2 pk3 pk3_h hpk3_len hm2
            have h0_eq : hdr0 &&& 8388608#32 = 0#32 := hsw.mpr h8_0
            rw [ite_eq_left_of_eq_true _ _ (eq_true h0_eq)]
            rw [ite_eq_left_of_eq_true _ _ (eq_true h0_eq)]
            refine ⟨pk3, rfl, ?_, ?_, ?_⟩
            · rw [pk3_h]; congr 1; omega
            · rw [pk3_h, List.length_set, har_in_len]
            · rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm2; exact hm2
        · ftactic =>
            have h8_1 : nh0 &&& 8388608#32 ≠ 0#32 := by assumption
            have h1_eq : hdr0 &&& 8388608#32 ≠ 0#32 := fun h => h8_1 (hsw.mp h)
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1_eq)]
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1_eq)]
            exact ⟨ar_in, rfl, rfl, har_in_len, hm_in⟩
  · intro Js hJs
    dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_join_group (ts := [i32]) (fun (nh0, ()) m1 =>
            m1 = m_in ∧ nh0 = nh0_ref) ?_ ?_
          · intro _ (nh0, ()) m1 ⟨hm1, hnh0⟩
            subst hm1; rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              ftactic => exact ⟨rfl, hnh0⟩
          · intro Js2 hJs2
            dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hge_nat : nsz.toNat ≤ (hdr0 &&& 524287#32).toNat := by assumption
                  have hge : (hdr0 &&& 524287#32) ≥ nsz := hge_nat
                  have hred : hdr0 &&& 4194304#32 ≠ 0#32 := by assumption
                  refine ⟨rfl, ?_⟩
                  dsimp only [nh0_ref]
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hred),
                    ite_eq_left_of_eq_true _ _ (eq_true hge)]; rfl
              · ftactic =>
                  have hnge_nat : ¬ nsz.toNat ≤ (hdr0 &&& 524287#32).toNat := by assumption
                  have hnge : ¬ (hdr0 &&& 524287#32) ≥ nsz := hnge_nat
                  have hred : hdr0 &&& 4194304#32 ≠ 0#32 := by assumption
                  refine ⟨rfl, ?_⟩
                  dsimp only [nh0_ref]
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hred),
                    ite_eq_right_of_eq_false _ _ (eq_false hnge)]
      · ftactic =>
          have hnred : hdr0 &&& 4194304#32 = 0#32 := by assumption
          refine ⟨rfl, ?_⟩
          dsimp only [nh0_ref]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h hnred))]

private theorem viv_simplify_loop2_step_wp {Γ : Env}
    {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {cref i2 nsz ld : BitVec 32} {hp ar_ptr val_ptr : BitVec 64} {old_sz : Nat}
    {arL : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mL : Mem 64} {J2 : Post [i32, i32]}
    (hb0 : DenseHdrBounds h0)
    (hval0_len : vs0.values.length = 2 * h0.max_vars.toNat)
    (hlits_lt : ∀ j < old_sz,
      (vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hbd_max : cref.toNat + 3 + old_sz < 2 * dimacsBound)
    (hi2_lt : i2.toNat < old_sz) (hval2 : vs2.values = vs0.values)
    (har2 : vs2.arena = vs0.arena)
    (hnsz_len : nsz.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat i2.toNat).length)
    (harL_len : arL.length = vs2.arena.length)
    (har_i2_len : cref.toNat + i2.toNat + 3 < arL.length)
    (hld_eq : ld = arL[cref.toNat + i2.toNat + 3]'har_i2_len)
    (hin : ∀ j < nsz.toNat,
      arL[cref.toNat + 3 + j]? = (vivSimpKept vs0.arena vs0.values cref.toNat i2.toNat)[j]?)
    (hout : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ q → arL[q]? = vs2.arena[q]?)
    (har_ptr : h2.arena = ar_ptr) (hval_ptr : h2.values = val_ptr)
    (hmL : (Eq (h2.At hp) ⋆ array (t := i32) h2.arena arL ⋆
      array (t := i8) h2.values vs2.values ⋆ ArrSet h2 vivSimpRemArrs vs2 ⋆ R) mL)
    (hJ2 : ∀ nsz' : BitVec 32, ∀ m1,
      (∃ arL' : List (BitVec 32),
        nsz'.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat (i2.toNat + 1)).length ∧
        arL'.length = vs2.arena.length ∧
        (∀ j < nsz'.toNat, arL'[cref.toNat + 3 + j]? =
          (vivSimpKept vs0.arena vs0.values cref.toNat (i2.toNat + 1))[j]?) ∧
        (∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz'.toNat ≤ q →
          arL'[q]? = vs2.arena[q]?) ∧
        (Eq (h2.At hp) ⋆ array (t := i32) h2.arena arL' ⋆
          array (t := i8) h2.values vs2.values ⋆ ArrSet h2 vivSimpRemArrs vs2 ⋆ R) m1) →
      J2 (i2 + 1, nsz', PUnit.unit) m1) :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
          (fun _ => Blocks.cons (fun p =>
            Expr.let_
              { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.add (Ty.bits 32),
                args := (Arg.var i2, Arg.imm 1, PUnit.unit) } fun p_2 =>
            Expr.jump J2 (Arg.var p_2.fst, Arg.var p.fst, PUnit.unit)) Blocks.nil)
          fun Js =>
          Expr.let_
            { sig := [Ty.bits 32], code := OpCode.zext 32 64,
              args := (Arg.var ld, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var val_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
          Expr.load (Ty.bits 8) (Arg.var p.fst) fun ld_1 =>
          Expr.let_
            { sig := [Ty.bits 32], code := OpCode.trunc 32 8,
              args := (Arg.imm 0, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [Ty.bits 8], code := OpCode.sext 8 32,
              args := (Arg.var ld_1, PUnit.unit) } fun p_2 =>
          Expr.let_
            { sig := [Ty.bits 8], code := OpCode.sext 8 32,
              args := (Arg.var p.fst, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [Ty.bits 32, Ty.bits 32],
              code := OpCode.cmp CmpOp.eq (Ty.bits 32) Ty.bool (by decide),
              args := (Arg.var p_2.fst, Arg.var p.fst, PUnit.unit) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_
              { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                args := (Arg.var cref, PUnit.unit) } fun p =>
             Expr.let_
               { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                 args := (Arg.var p.fst, Arg.imm 3, PUnit.unit) } fun p =>
             Expr.let_
               { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                 args := (Arg.var nsz, PUnit.unit) } fun p_3 =>
             Expr.let_
               { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                 args := (Arg.var p.fst, Arg.var p_3.fst, PUnit.unit) } fun p =>
             Expr.let_
               { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                 args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
             Expr.let_
               { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                 args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
             Expr.store (t := i32) (Arg.var ld) (Arg.var p.fst)
               (Expr.let_
                 { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.add (Ty.bits 32),
                   args := (Arg.var nsz, Arg.imm 1, PUnit.unit) } fun p =>
                Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
            (Expr.jump Js.fst (Arg.var nsz, PUnit.unit))) mL := by
  cases hld_eq
  rw [← har_ptr, ← hval_ptr]
  let kept := fun k => vivSimpKept vs0.arena vs0.values cref.toNat k
  have hnsz_le_i2 : nsz.toNat ≤ i2.toNat :=
    hnsz_len ▸ vivSimpKept_length_le vs0.arena vs0.values cref.toNat i2.toNat
  have har0_i2 : cref.toNat + i2.toNat + 3 < vs0.arena.length := by
    rw [← har2, ← harL_len]; exact har_i2_len
  have har_i2_eq : arL[cref.toNat + i2.toNat + 3]'har_i2_len =
      vs0.arena[cref.toNat + i2.toNat + 3]'har0_i2 := by
    have hq := hout (cref.toNat + i2.toNat + 3) (Or.inr (by omega))
    rw [List.getElem?_eq_getElem har_i2_len, har2, List.getElem?_eq_getElem har0_i2] at hq
    exact Option.some.inj hq
  have hlit_lt : (vs0.arena[cref.toNat + 3 + i2.toNat]?.getD 0#32).toNat <
      2 * h0.cur_vars.toNat := hlits_lt i2.toNat hi2_lt
  have hval_bd : (BitVec.setWidth 64 (arL[cref.toNat + i2.toNat + 3]'har_i2_len)).toNat <
      vs2.values.length := by
    rw [har_i2_eq]; simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans (vs0.arena[cref.toNat + i2.toNat + 3]'har0_i2).isLt
      (by decide : 2 ^ 32 < 2 ^ 64))]
    have hget : vs0.arena[cref.toNat + 3 + i2.toNat]?.getD 0#32 =
        vs0.arena[cref.toNat + i2.toNat + 3]'har0_i2 := by
      have : cref.toNat + 3 + i2.toNat = cref.toNat + i2.toNat + 3 := by omega
      rw [this, List.getElem?_eq_getElem har0_i2, Option.getD_some]
    rw [← hget, hval2, hval0_len]; have := hb0.cur_vars_le; omega
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i32]) (fun (nsz', ()) m1 =>
        ∃ arL' : List (BitVec 32),
          nsz'.toNat = (kept (i2.toNat + 1)).length ∧
          arL'.length = vs2.arena.length ∧
          (∀ j < nsz'.toNat, arL'[cref.toNat + 3 + j]? = (kept (i2.toNat + 1))[j]?) ∧
          (∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz'.toNat ≤ q →
            arL'[q]? = vs2.arena[q]?) ∧
          (Eq (h2.At hp) ⋆ array (t := i32) h2.arena arL' ⋆
            array (t := i8) h2.values vs2.values ⋆ ArrSet h2 vivSimpRemArrs vs2 ⋆ R) m1) ?_ ?_
      · intro _ (nsz', ()) m1 hspec
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic => exact hspec
      · intro Js hJs
        dsimp only
        have hnsz_idx : ((BitVec.setWidth 64 cref + 3#64 +
            BitVec.setWidth 64 nsz) * 4#64).toNat / 4 = cref.toNat + 3 + nsz.toNat :=
          viv_bv64_word_off2 cref nsz 3 (by omega)
        have hnsz_len_ar : cref.toNat + 3 + nsz.toNat < arL.length := by
          rw [harL_len, har2]; omega
        have hsucc := vivSimpKept_succ vs0.arena vs0.values cref.toNat i2.toNat
        have hget_lit : vs0.arena[cref.toNat + 3 + i2.toNat]?.getD 0#32 =
            vs0.arena[cref.toNat + i2.toNat + 3]'har0_i2 := by
          have : cref.toNat + 3 + i2.toNat = cref.toNat + i2.toNat + 3 := by omega
          rw [this, List.getElem?_eq_getElem har0_i2, Option.getD_some]
        have hlit_val_lt : (vs0.arena[cref.toNat + i2.toNat + 3]'har0_i2).toNat <
            vs2.values.length := by
          rw [← hget_lit, hval2, hval0_len]; have := hb0.cur_vars_le; omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hc_z : BitVec.signExtend 32
                  (vs2.values[(arL[cref.toNat + i2.toNat + 3]'har_i2_len).toNat]'hval_bd) =
                  0#32 := by assumption
              rename_i m1 pk pk_h hpk_len hm1
              rw [show cref.toNat + nsz.toNat + 3 = cref.toNat + 3 + nsz.toNat by omega] at pk_h
              have hv0 : vs0.values[(vs0.arena[cref.toNat + 3 + i2.toNat]?.getD
                  0#32).toNat]?.getD 0#8 = 0#8 := by
                rw [hget_lit, ← hval2, List.getElem?_eq_getElem hlit_val_lt, Option.getD_some]
                exact viv_bv8_eq_zero_of_sext32 (by simpa [har_i2_eq] using hc_z)
              rw [ite_eq_left_of_eq_true _ _ (eq_true hv0)] at hsucc
              have hnsz1_eq : (nsz + 1).toNat = nsz.toNat + 1 :=
                viv_bv32_succ_toNat nsz (by unfold dimacsBound at hbd_max; omega)
              have harL'_len : pk.length = vs2.arena.length := by
                rw [pk_h, List.length_set, harL_len]
              refine ⟨pk, ?_, harL'_len, ?_, ?_, ?_⟩
              · rw [hnsz1_eq]; dsimp only [kept]; rw [hsucc, List.length_append,
                  List.length_singleton, hnsz_len]
              · intro j hj
                rw [hnsz1_eq] at hj
                dsimp only [kept]; rw [hsucc]
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | rfl
                · rw [pk_h, List.getElem?_set_ne (by omega), hin j hj_lt]
                  have hlt_k : j < (kept i2.toNat).length := hnsz_len ▸ hj_lt
                  rw [List.getElem?_append_left hlt_k]
                · rw [pk_h, List.getElem?_set_self hnsz_len_ar, har_i2_eq, ← hget_lit]
                  have hlen_k : (kept i2.toNat).length = nsz.toNat := hnsz_len.symm
                  dsimp only [kept] at hlen_k
                  rw [List.getElem?_append_right (Nat.le_of_eq hlen_k), hlen_k, Nat.sub_self]; rfl
              · intro q hq
                rw [hnsz1_eq] at hq
                rw [pk_h, List.getElem?_set_ne (by omega)]
                exact hout q (by omega)
              · rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm1; exact hm1
          · ftactic =>
              have hc_nz : BitVec.signExtend 32
                  (vs2.values[(arL[cref.toNat + i2.toNat + 3]'har_i2_len).toNat]'hval_bd) ≠
                  0#32 := by assumption
              have hv_nz : vs0.values[(vs0.arena[cref.toNat + 3 + i2.toNat]?.getD
                  0#32).toNat]?.getD 0#8 ≠ 0#8 := by
                rw [hget_lit, ← hval2, List.getElem?_eq_getElem hlit_val_lt, Option.getD_some]
                exact viv_bv8_ne_zero_of_sext32_ne (by simpa [har_i2_eq] using hc_nz)
              rw [ite_eq_right_of_eq_false _ _ (eq_false hv_nz)] at hsucc
              refine ⟨arL, ?_, harL_len, ?_, hout, hmL⟩
              · dsimp only [kept]; rw [hsucc]; exact hnsz_len
              · intro j hj; dsimp only [kept]; rw [hsucc]; exact hin j hj

private theorem viv_simplify_nsz1_prep_wp {Γ : Env}
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {cref hdr0 old_sz_bv : BitVec 32} {hp ar_ptr : BitVec 64} {old_sz : Nat}
    {arL pk : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m' : Mem 64}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hcfg02 : h0.CfgEq h2) (hl2 : h2.cur_level = 0#64) (hdm2 : h2.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hfr2 : h2.first_reducible = h0.first_reducible)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len)
    (hbin2 : BinOnlyWatchesInv F_cur h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk →
      BinOnlyWatchesInv F_cur h2.cur_vars.toNat h2.wlen.toNat vs2.watch_vec vs2.watch_stk)
    (har2 : vs2.arena = vs0.arena)
    (hun2 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
    (hgu2 : vs2.glue_used[23]? = vs0.glue_used[23]?)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hcref_lt : cref.toNat < vs0.arena.length)
    (hhdr0 : hdr0 = vs0.arena[cref.toNat]'hcref_lt)
    (hcref3_bd : cref.toNat + 3 < vs0.arena.length)
    (hbd_max : cref.toNat + 3 + old_sz < 2 * dimacsBound)
    (harL_len : arL.length = vs2.arena.length)
    (hin0 : arL[cref.toNat + 3]? =
      (vivSimpKept vs0.arena vs0.values cref.toNat old_sz)[0]?)
    (hout1 : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + 1 ≤ q → arL[q]? = vs2.arena[q]?)
    (hlen_k1 : (vivSimpKept vs0.arena vs0.values cref.toNat old_sz).length = 1)
    (hlits_lt : ∀ l ∈ vivSimpKept vs0.arena vs0.values cref.toNat old_sz,
      l.toNat < 2 * h0.cur_vars.toNat)
    (h_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vivSimpKept vs0.arena vs0.values cref.toNat old_sz).map BitVec.toNat)))
    (har_ptr : h2.arena = ar_ptr)
    (hpk : pk = arL.set cref.toNat (hdr0 ||| 524288#32))
    (hQ : ∀ r h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m')
    (hm' : (Eq ((h2.set_arena_garbage
        (h2.arena_garbage + 3#64 + BitVec.setWidth 64 old_sz_bv)).At hp) ⋆
      array (t := i32) h2.arena pk ⋆ array (t := i8) h2.values vs2.values ⋆
      ArrSet h2 vivSimpRemArrs vs2 ⋆ R) m') :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          Expr.group (sig := [[i64]])
            (fun _ => Blocks.cons (fun p => Expr.ret (Arg.var p.fst, PUnit.unit))
              Blocks.nil) fun Js =>
          Expr.let_
            { sig := [Ty.bits 32], code := OpCode.zext 32 64,
              args := (Arg.var cref, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var p.fst, Arg.imm 3, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
              args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
          Expr.load (Ty.bits 32) (Arg.var p.fst) fun ld =>
          Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "kissat_assign_unit"
            (Arg.var hp, Arg.var ld, PUnit.unit) fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, PUnit.unit))
            (Expr.jump Js.fst (Arg.imm 20, PUnit.unit))) Blocks.nil)
        fun Js => vivDecrRedIrredExpr hp hdr0 Js.fst) m' := by
  rw [← har_ptr]
  have hmg_ar := viv_simplify_nsz1_or_2_arena hb2 hlen2 hcw2.arena
    (by rw [har2, hal2]; exact hnd0) href2 harL_len
    (by intro q hq; exact hout1 q (by
      rcases hq with h | h; exact Or.inl h
      have hsz_le : 1 ≤ arenaClauseSize vs2.arena cref.toNat := by
        have := hcw2.arena.refs_wf cref.toNat href2; omega
      exact Or.inr (by omega)))
  have hsrch_g := viv_simplify_nsz1_or_2_srch hb2 hlen2 hcw2.arena
    (by rw [har2, hal2]; exact hnd0) hcw2.srch_ok href2 harL_len
    (by intro q hq; exact hout1 q (by
      rcases hq with h | h; exact Or.inl h
      have hsz_le : 1 ≤ arenaClauseSize vs2.arena cref.toNat := by
        have := hcw2.arena.refs_wf cref.toNat href2; omega
      exact Or.inr (by omega)))
  let ag' := h2.arena_garbage + 3#64 + BitVec.setWidth 64 old_sz_bv
  have h3_eq : ((h2.set_arena_garbage ag').set_num_irred
      h2.num_irred).set_num_redundant h2.num_redundant =
      h2.set_arena_garbage ag' := by cases h2; rfl
  have hcw_g := viv_simplify_nsz1_cw_garb (ag' := ag')
    (ni := h2.num_irred) (nr := h2.num_redundant) hb2 hlen2 hcw2 hl2 hdm2 hmg_ar hsrch_g
  rw [h3_eq] at hcw_g
  let h3 := h2.set_arena_garbage ag'
  let ar_g := arL.set cref.toNat (arenaHdr vs2.arena cref.toNat ||| 524288#32)
  let vs3 := { vs2 with arena := ar_g }
  have hpk_eq : pk = ar_g := by
    rw [hpk, hhdr0]; congr 1
    unfold arenaHdr; rw [har2, List.getElem?_eq_getElem hcref_lt, Option.getD_some]
  have hvs_rem : ArrSet h2 vivSimpRemArrs vs2 = ArrSet h3 vivSimpRemArrs vs3 := by
    rw [ArrSet.congr_hdr (h := h2) (h' := h3) rfl]
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .arena := fun h => by subst h; simp [vivSimpRemArrs] at ha
    cases a <;> first | exact False.elim (hne rfl) | rfl
  have hm3 : (Eq (h3.At hp) ⋆ ArrSet h3 vivSimplifyArrs vs3 ⋆ R) m' := by
    apply viv_simplify_merge_of_carved
    rw [hpk_eq, hvs_rem] at hm'; exact hm'
  have har_g3 : cref.toNat + 3 < ar_g.length := by
    rw [List.length_set, harL_len, har2]; exact hcref3_bd
  have hkept1 : vivSimpKept vs0.arena vs0.values cref.toNat old_sz =
      [ar_g[cref.toNat + 3]'har_g3] := by
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen_k1
    have h0_eq := hin0
    have h0_pk : ar_g[cref.toNat + 3]? = arL[cref.toNat + 3]? :=
      List.getElem?_set_ne (by omega)
    rw [hx] at h0_eq ⊢
    change arL[cref.toNat + 3]? = some x at h0_eq
    rw [List.getElem?_eq_getElem har_g3] at h0_pk
    rw [Option.some.inj (h0_pk.trans h0_eq)]
  have hlit_lt : (ar_g[cref.toNat + 3]'har_g3).toNat < 2 * h3.cur_vars.toNat := by
    have := hlits_lt (ar_g[cref.toNat + 3]'har_g3) (by rw [hkept1]; simp)
    change _ < 2 * h2.cur_vars.toNat; rw [hcv2]; exact this
  have hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(ar_g[cref.toNat + 3]'har_g3).toNat]) := by
    rwa [hkept1, List.map_singleton] at h_ent
  exact viv_simplify_nsz1_wp hUnit (h0 := h0) (h3 := h3) (vs0 := vs0) (vs3 := vs3)
    (hdr0 := hdr0) hcw_g.1 hcw_g.2.1 hcw_g.2.2.1 hcw_g.2.2.2
    hcfg02 hl2 hdm2 hcv2 hal2 hfr2 hpr2 hfl2 htl2 hmcl2 hext2 hbin2
    (by change arenaClauseRefs ar_g h2.arena_len.toNat =
          arenaClauseRefs vs0.arena h0.arena_len.toNat
        rw [hmg_ar.1, har2, hal2])
    (fun a ha => by
      have h1 : vs3.get a = vs2.get a := by
        have hne : a ≠ .arena := fun h => ha (h ▸ by decide)
        cases a <;> first | exact False.elim (hne rfl) | rfl
      rw [h1]; exact hun2 a ha)
    hgu2 har_g3 (by have := hb2.arena_cap_lt; have := hlen2 .arena (by decide); omega)
    hlit_lt hent hQ rfl hm3

private theorem viv_simplify_nsz2_prep_wp {Γ : Env}
    (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {cref hdr0 old_sz_bv l0 l1 : BitVec 32} {hp ar_ptr : BitVec 64} {old_sz : Nat}
    {arL : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mL : Mem 64}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hcfg02 : h0.CfgEq h2) (hl2 : h2.cur_level = 0#64) (hdm2 : h2.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hfr2 : h2.first_reducible = h0.first_reducible)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len)
    (hbin2 : BinOnlyWatchesInv F_cur h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk →
      BinOnlyWatchesInv F_cur h2.cur_vars.toNat h2.wlen.toNat vs2.watch_vec vs2.watch_stk)
    (har2 : vs2.arena = vs0.arena)
    (hun2 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
    (hgu2 : vs2.glue_used[23]? = vs0.glue_used[23]?)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hcref_lt : cref.toNat < vs2.arena.length) (hhdr0 : hdr0 = vs2.arena[cref.toNat]'hcref_lt)
    (harL_len : arL.length = vs2.arena.length)
    (harL3 : cref.toNat + 3 < arL.length) (harL4 : cref.toNat + 4 < arL.length)
    (hl0_eq : l0 = arL[cref.toNat + 3]'harL3) (hl1_eq : l1 = arL[cref.toNat + 4]'harL4)
    (hin0 : arL[cref.toNat + 3]? =
      (vivSimpKept vs0.arena vs0.values cref.toNat old_sz)[0]?)
    (hin1 : arL[cref.toNat + 4]? =
      (vivSimpKept vs0.arena vs0.values cref.toNat old_sz)[1]?)
    (hout2 : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + 2 ≤ q → arL[q]? = vs2.arena[q]?)
    (hlen_k2 : (vivSimpKept vs0.arena vs0.values cref.toNat old_sz).length = 2)
    (hlits_lt : ∀ l ∈ vivSimpKept vs0.arena vs0.values cref.toNat old_sz,
      l.toNat < 2 * h2.cur_vars.toNat)
    (h_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vivSimpKept vs0.arena vs0.values cref.toNat old_sz).map BitVec.toNat)))
    (har_ptr : h2.arena = ar_ptr)
    (hQ : ∀ r h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m')
    (hmL : (Eq (h2.At hp) ⋆ array (t := i32) h2.arena arL ⋆
      array (t := i8) h2.values vs2.values ⋆ ArrSet h2 vivSimpRemArrs vs2 ⋆ R) mL) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause_impl"
          (Arg.var hp, Arg.var l0, Arg.var l1, PUnit.unit) fun p =>
        Expr.let_
          { sig := [Ty.bits 32], code := OpCode.zext 32 64,
            args := (Arg.var cref, PUnit.unit) } fun p_1 =>
        Expr.let_
          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
            args := (Arg.var p_1.fst, Arg.imm 4, PUnit.unit) } fun p_2 =>
        Expr.let_
          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
            args := (Arg.var ar_ptr, Arg.var p_2.fst, PUnit.unit) } fun p_3 =>
        Expr.let_
          { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.or (Ty.bits 32),
            args := (Arg.var hdr0, Arg.imm 524288, PUnit.unit) } fun p_4 =>
        Expr.store (t := i32) (Arg.var p_4.fst) (Arg.var p_3.fst)
          (Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var hp, Arg.imm 472, PUnit.unit) } fun p_5 =>
           Expr.load (Ty.bits 64) (Arg.var p_5.fst) fun ld =>
           Expr.let_
             { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
               args := (Arg.var ld, Arg.imm 3, PUnit.unit) } fun p_6 =>
           Expr.let_
             { sig := [Ty.bits 32], code := OpCode.zext 32 64,
               args := (Arg.var old_sz_bv, PUnit.unit) } fun p_7 =>
           Expr.let_
             { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
               args := (Arg.var p_6.fst, Arg.var p_7.fst, PUnit.unit) } fun p_8 =>
           Expr.let_
             { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
               args := (Arg.var hp, Arg.imm 472, PUnit.unit) } fun p_9 =>
           Expr.store (t := i64) (Arg.var p_8.fst) (Arg.var p_9.fst)
             (Expr.group (sig := [[]])
               (fun _ => Blocks.cons (fun _ =>
                 Expr.let_
                   { sig := [Ty.bits 64, Ty.bits 64],
                     code := OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool (by decide),
                     args := (Arg.var p.fst, Arg.imm 20, PUnit.unit) } fun p_11 =>
                 Expr.jnz (Arg.var p_11.fst) (Expr.ret (Arg.imm 20, PUnit.unit))
                   (Expr.let_
                     { sig := [Ty.bits 64, Ty.bits 64],
                       code := OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool (by decide),
                       args := (Arg.var p.fst, Arg.imm 2, PUnit.unit) } fun p =>
                    Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 2, PUnit.unit))
                      (Expr.ret (Arg.imm 1, PUnit.unit))))
                 Blocks.nil)
               fun Js => vivDecrRedIrredExpr hp hdr0 Js.fst))) mL := by
  rw [← har_ptr]
  have hkept2 : vivSimpKept vs0.arena vs0.values cref.toNat old_sz =
      [arL[cref.toNat + 3]'harL3, arL[cref.toNat + 4]'harL4] := by
    obtain ⟨x, y, hxy⟩ : ∃ x y,
        vivSimpKept vs0.arena vs0.values cref.toNat old_sz = [x, y] := by
      cases hkl : vivSimpKept vs0.arena vs0.values cref.toNat old_sz with
      | nil => simp [hkl] at hlen_k2
      | cons x tl =>
        cases tl with
        | nil => simp [hkl] at hlen_k2
        | cons y tl2 =>
          cases tl2 with
          | nil => exact ⟨x, y, rfl⟩
          | cons _ _ => simp [hkl] at hlen_k2
    have h0_eq := hin0; have h1_eq := hin1
    rw [hxy] at h0_eq h1_eq
    rw [List.getElem?_eq_getElem harL3] at h0_eq
    rw [List.getElem?_eq_getElem harL4] at h1_eq
    rw [hxy, Option.some.inj h0_eq, Option.some.inj h1_eq]
  have hl0_lt : (arL[cref.toNat + 3]'harL3).toNat < 2 * h2.cur_vars.toNat :=
    hlits_lt _ (by rw [hkept2]; simp)
  have hl1_lt : (arL[cref.toNat + 4]'harL4).toNat < 2 * h2.cur_vars.toNat :=
    hlits_lt _ (by rw [hkept2]; simp)
  have hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(arL[cref.toNat + 3]'harL3).toNat,
        (arL[cref.toNat + 4]'harL4).toNat]) := by
    rwa [hkept2, List.map_cons, List.map_singleton] at h_ent
  cases hl0_eq; cases hl1_eq
  exact viv_simplify_nsz2_wp hBin (h0 := h0) (h2 := h2) (vs0 := vs0) (vs2 := vs2)
    (l0 := arL[cref.toNat + 3]'harL3) (l1 := arL[cref.toNat + 4]'harL4)
    (hdr0 := hdr0) (old_sz_bv := old_sz_bv)
    hb2 hlen2 hcw2 (by rw [har2, hal2]; exact hnd0) hcfg02 hl2 hdm2 hcv2 hal2 hfr2 hpr2 hfl2
    htl2 hmcl2 hext2 hbin2
    (by rw [har2, hal2]) hun2 hgu2 href2 hcref_lt
    (by have hcap : arL.length = h2.arena_cap.toNat :=
          harL_len.trans (hlen2 .arena (by decide))
        have := hb2.arena_cap_lt; omega)
    hhdr0 harL_len
    (fun q hq => hout2 q (by
      rcases hq with h | h; exact Or.inl h
      have hsz_le : 2 ≤ arenaClauseSize vs2.arena cref.toNat := by
        have := hcw2.arena.refs_wf cref.toNat href2; omega
      exact Or.inr (by omega)))
    hl0_lt hl1_lt hent hQ rfl hmL

private theorem viv_simp_rem_carve (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivSimpRemArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ ArrSet h vivSimpRemArrs.tail vs) := by
  rfl

private theorem viv_simp_upd_flags {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} {fl1 : List (BitVec 32)}
    (hlen0 : ArrLensOk h0 vivSimplifyArrs vs0)
    (hcw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hfl1 : fl1.length = vs0.flags.length) :
    let vs2 : ArrVals := { vs0 with flags := fl1 }
    ArrLensOk h0 vivSimplifyArrs vs2 ∧
    CoreWitnessInv F0 F_cur h0 vs2 ∧
    (∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a) ∧
    ArrSet h0 vivSimpRemArrs vs2 =
      (array (t := i32) h0.flags fl1 ⋆ ArrSet h0 vivSimpRemArrs.tail vs0) := by
  intro vs2
  refine ⟨fun a ha => ?_, { hcw0 with }, fun a ha => ?_, ?_⟩
  · cases a with
    | flags => exact hfl1.trans (hlen0 .flags (by decide))
    | _ => exact hlen0 _ ha
  · have hne : a ≠ .flags := fun h => ha (h ▸ by decide)
    cases a <;> first | exact False.elim (hne rfl) | rfl
  · change (array (t := i32) h0.flags fl1 ⋆ ArrSet h0 vivSimpRemArrs.tail vs2) = _
    rfl

private noncomputable def vivMarkLitAst
    (fl_s cv_s vals_ptr : Val i64) (v : Val i32) (Jn : Cont []) :
    Expr Val Cont [i64] :=
  Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v, ()) } fun p_v64 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
      args := (Arg.var p_v64.fst, Arg.var cv_s, ()) } fun p_lt =>
  Expr.jnz (Arg.var p_lt.fst)
    (Expr.let_
      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v, ()) } fun p_v64b =>
    Expr.let_
      { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_sh1 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.shl i64,
        args := (Arg.var p_v64b.fst, Arg.var p_sh1.fst, ()) } fun p_vidx =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var vals_ptr, Arg.var p_vidx.fst, ()) } fun p_vptr =>
    Expr.load i8 (Arg.var p_vptr.fst) fun ld_v =>
    Expr.let_
      { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_z8 =>
    Expr.let_
      { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_v, ()) } fun p_v32 =>
    Expr.let_
      { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_z8.fst, ()) } fun p_z32 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
        args := (Arg.var p_v32.fst, Arg.var p_z32.fst, ()) } fun p_vz =>
    Expr.jnz (Arg.var p_vz.fst)
      (Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v, ()) } fun p_f1 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_f1.fst, Arg.imm 4, ()) } fun p_fo1 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var fl_s, Arg.var p_fo1.fst, ()) } fun p_fp1 =>
      Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v, ()) } fun p_f2 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_f2.fst, Arg.imm 4, ()) } fun p_fo2 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var fl_s, Arg.var p_fo2.fst, ()) } fun p_fp2 =>
      Expr.load i32 (Arg.var p_fp2.fst) fun ld_f =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.or i32,
          args := (Arg.var ld_f, Arg.imm 16, ()) } fun p_fn =>
      Expr.store (Arg.var p_fn.fst) (Arg.var p_fp1.fst) (Expr.jump Jn ()))
      (Expr.jump Jn ()))
    (Expr.jump Jn ())

private theorem viv_mark_lit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {fl_ptr cv_s vals_ptr : BitVec 64} {v : BitVec 32} {Jn : Cont []}
    {vals : List (BitVec 8)} {fl : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl ⋆ R) m)
    (hcv_le : cv_s.toNat ≤ fl.length) (_hmv_lt : fl.length < 2 * 2 ^ 28)
    (hvals_len : vals.length = 2 * fl.length)
    (hJn : ∀ fl' m', fl'.length = fl.length →
      (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl' ⋆ R) m' → Jn () m') :
    wp Γ Q X (vivMarkLitAst fl_ptr cv_s vals_ptr v Jn) m := by
  unfold vivMarkLitAst
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine hJn _ _ ?_ (by framecalc)
        assumption
    · ftactic => exact hJn fl m rfl hm
    · ftactic => exact hJn fl m rfl hm

private theorem viv_mark_lit_jmp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {fl_ptr cv_s vals_ptr : BitVec 64} {v : BitVec 32} {J : Cont []}
    {vals : List (BitVec 8)} {fl : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl ⋆ R) m)
    (hcv_le : cv_s.toNat ≤ fl.length) (hmv_lt : fl.length < 2 * 2 ^ 28)
    (hvals_len : vals.length = 2 * fl.length)
    (hJ : ∀ fl' m', fl'.length = fl.length →
      (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl' ⋆ R) m' → J () m') :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ => Expr.jump J ()) Blocks.nil)
        (fun Jn => vivMarkLitAst fl_ptr cv_s vals_ptr v Jn.fst)) m := by
  refine wp_join_group (ts := []) (fun _ m' => ∃ fl', fl'.length = fl.length ∧
    (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl' ⋆ R) m') ?_ ?_
  · rintro _ ⟨⟩ m' ⟨fl', hfl', hm'⟩
    rw [Blocks.get_here]; sym => fsteps_nogrp; ftactic => exact hJ fl' m' hfl' hm'
  · intro _ hJn
    exact viv_mark_lit_wp hm hcv_le hmv_lt hvals_len fun fl' m' hlen' hm' =>
      hJn () m' ⟨fl', hlen', hm'⟩

private theorem viv_simp_flag_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr}
    {vs0 : ArrVals} {ar : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]} {body : Tup Cont [[]] → Expr Val Cont [i64]}
    (hlen0 : ArrLensOk h0 vivSimplifyArrs vs0) (hcw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hm : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆
      array (t := i8) h0.values vs0.values ⋆ ArrSet h0 vivSimpRemArrs vs0 ⋆ R) m)
    (hBody : ∀ (J : Cont []),
      (∀ fl1 m_f, fl1.length = vs0.flags.length →
        (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆ array (t := i8) h0.values vs0.values ⋆
          array (t := i32) h0.flags fl1 ⋆ ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) m_f →
        J () m_f) →
      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆ array (t := i8) h0.values vs0.values ⋆
        array (t := i32) h0.flags vs0.flags ⋆ ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) m →
      wp Γ Q X (body (J, ())) m)
    (hAfter : ∀ fl1 m_f,
      ArrLensOk h0 vivSimplifyArrs { vs0 with flags := fl1 } →
      CoreWitnessInv F0 F_cur h0 { vs0 with flags := fl1 } →
      (∀ a, a ∉ vivSimplifyArrs → ({ vs0 with flags := fl1 } : ArrVals) a = vs0 a) →
      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆ array (t := i8) h0.values vs0.values ⋆
        ArrSet h0 vivSimpRemArrs { vs0 with flags := fl1 } ⋆ R) m_f →
      wp Γ Q X k m_f) :
    wp Γ Q X (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => k) Blocks.nil) body) m := by
  have hmf : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆
      array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.flags vs0.flags ⋆
      ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) m := by
    rw [viv_simp_rem_carve] at hm; simpa only [sep_assoc] using hm
  clear hm
  refine wp_join_group (ts := []) (fun _ m_f => ∃ fl1, fl1.length = vs0.flags.length ∧
    (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆ array (t := i8) h0.values vs0.values ⋆
      array (t := i32) h0.flags fl1 ⋆ ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) m_f) ?_ ?_
  · rintro _ ⟨⟩ m_f ⟨fl1, hfl1_len, hm_f⟩
    rw [Blocks.get_here]
    obtain ⟨hlen2, hcw2, hun2, hrem2⟩ := viv_simp_upd_flags hlen0 hcw0 hfl1_len
    have hm_f2 : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆
        array (t := i8) h0.values vs0.values ⋆
        ArrSet h0 vivSimpRemArrs { vs0 with flags := fl1 } ⋆ R) m_f := by
      rw [hrem2]; simpa only [sep_assoc] using hm_f
    exact hAfter fl1 m_f hlen2 hcw2 hun2 hm_f2
  · intro J hJ
    exact hBody J (fun fl1 m_f hfl1 hm_f => hJ () m_f ⟨fl1, hfl1, hm_f⟩) hmf

private noncomputable def vivSatMarkLoopAst
    (ar_ptr fl_ptr cv_s vals_ptr : Val i64)
    (cref sz_bv : Val i32) (J : Cont []) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]])
    (fun Jlp => Blocks.cons (fun ks =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
          args := (Arg.var ks.fst, Arg.var sz_bv, ()) } fun p_lt =>
      Expr.jnz (Arg.var p_lt.fst)
        (Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cref, ()) } fun p_c64 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var p_c64.fst, Arg.imm 3, ()) } fun p_c3 =>
        Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ks.fst, ()) } fun p_k64 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var p_c3.fst, Arg.var p_k64.fst, ()) } fun p_ck =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_ck.fst, Arg.imm 4, ()) } fun p_off =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var ar_ptr, Arg.var p_off.fst, ()) } fun p_ap =>
        Expr.load i32 (Arg.var p_ap.fst) fun ld_l =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.lshr i32,
            args := (Arg.var ld_l, Arg.imm 1, ()) } fun p_v =>
        Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var ks.fst, Arg.imm 1, ()) } fun p_k1 =>
            Expr.jump Jlp.fst (Arg.var p_k1.fst, ())) Blocks.nil)
          (fun Jn => vivMarkLitAst fl_ptr cv_s vals_ptr p_v.fst Jn.fst))
        (Expr.jump J ())) Blocks.nil)
    (fun Jlp => Expr.jump Jlp.fst (Arg.imm 0, ()))

private theorem viv_sat_mark_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {cref : BitVec 32} {h0 : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {old_sz : Nat} {sz_bv : BitVec 32} {J : Cont []}
    (hsz_eq : sz_bv = BitVec.ofNat 32 old_sz)
    (hold_lt32 : old_sz < 2 ^ 32)
    (hblk_le : cref.toNat + 3 + old_sz ≤ vs0.arena.length)
    (hblk64 : cref.toNat + 3 + old_sz < 2 * dimacsBound)
    (hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (hmv_lt0 : h0.max_vars.toNat < 2 * 2 ^ 28)
    (hval0_len : vs0.values.length = 2 * h0.max_vars.toNat)
    (hfl0_len : vs0.flags.length = h0.max_vars.toNat)
    (hm0f : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
      array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.flags vs0.flags ⋆
      ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) m)
    (hJ : ∀ fl1 m_f, fl1.length = vs0.flags.length →
      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
        array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.flags fl1 ⋆
        ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) m_f →
      J () m_f) :
    wp Γ Q X (vivSatMarkLoopAst h0.arena h0.flags h0.cur_vars h0.values cref sz_bv J) m := by
  unfold vivSatMarkLoopAst
  let MInv : BitVec 32 × List (BitVec 32) → Mem 64 → Prop := fun st mM =>
    st.1.toNat ≤ old_sz ∧ st.2.length = vs0.flags.length ∧
    (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
      array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.flags st.2 ⋆
      ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) mM
  refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
    (fun st => st.1) (fun st => old_sz - st.1.toNat) MInv ?_ ?_
  · intro _ hMLoop
    sym => fsteps_nogrp; ftactic => exact hMLoop (0#32, vs0.flags) m ⟨Nat.zero_le _, rfl, hm0f⟩
  · rintro _ ⟨ks, flM⟩ mM ⟨hks_le, hflM_len, hmM⟩ hMLoop
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hks_c : ks.toNat < sz_bv.toNat := by assumption
          have hks_lt : ks.toNat < old_sz := by
            rw [hsz_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hks_c; exact hks_c
          have hidx_ks := viv_bv64_word_off2 cref ks 3 (by omega)
          have hks_ar : cref.toNat + 3 + ks.toNat < vs0.arena.length := by omega
          have hks1 : (ks + 1#32).toNat = ks.toNat + 1 := viv_bv32_succ_toNat ks (by omega)
          refine wp_join_group (ts := []) (fun _ mJ => ∃ flJ, flJ.length = vs0.flags.length ∧
            (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
              array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.flags flJ ⋆
              ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) mJ) ?_ ?_
          · rintro _ ⟨⟩ mJ ⟨flJ, hflJ_len, hmJ⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hMLoop (ks + 1#32, flJ) mJ
                  (by change old_sz - (ks + 1#32).toNat < old_sz - ks.toNat; rw [hks1]; omega)
                  ⟨by rw [hks1]; omega, hflJ_len, hmJ⟩
          · intro _ hMJ
            exact viv_mark_lit_wp (vals := vs0.values) (fl := flM) (by framecalc)
              (by rw [hflM_len, hfl0_len]; exact hcv_le0)
              (by rw [hflM_len, hfl0_len]; exact hmv_lt0)
              (by rw [hflM_len, hfl0_len]; exact hval0_len)
              fun fl' m' hlen' hm' => hMJ () m' ⟨fl', hlen'.trans hflM_len, by framecalc⟩
      · ftactic => exact hJ flM mM hflM_len hmM

private theorem viv_mark_lit2_jmp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {fl_ptr cv_s vals_ptr : BitVec 64} {v0 v1 : BitVec 32} {J : Cont []}
    {vals : List (BitVec 8)} {fl : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl ⋆ R) m)
    (hcv_le : cv_s.toNat ≤ fl.length) (hmv_lt : fl.length < 2 * 2 ^ 28)
    (hvals_len : vals.length = 2 * fl.length)
    (hJ : ∀ fl' m', fl'.length = fl.length →
      (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl' ⋆ R) m' → J () m') :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ => Expr.jump J ()) Blocks.nil)
            (fun Jn => vivMarkLitAst fl_ptr cv_s vals_ptr v1 Jn.fst)) Blocks.nil)
        (fun Ja => vivMarkLitAst fl_ptr cv_s vals_ptr v0 Ja.fst)) m := by
  refine wp_join_group (ts := []) (fun _ m_a => ∃ fl_a, fl_a.length = fl.length ∧
    (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl_a ⋆ R) m_a) ?_ ?_
  · rintro _ ⟨⟩ m_a ⟨fl_a, hfl_a_len, hm_a⟩
    rw [Blocks.get_here]
    exact viv_mark_lit_jmp_wp hm_a (hfl_a_len.symm ▸ hcv_le) (hfl_a_len.symm ▸ hmv_lt)
      (by rw [hfl_a_len]; exact hvals_len) fun fl' m' hlen' hm' =>
        hJ fl' m' (hlen'.trans hfl_a_len) hm'
  · intro _ hAfterV0
    exact viv_mark_lit_wp hm hcv_le hmv_lt hvals_len fun fl' m' hlen' hm' =>
      hAfterV0 () m' ⟨fl', hlen', hm'⟩

private theorem viv_simplify_nsz0_branch
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {cref i2 nsz : BitVec 32} {hp : BitVec 64} {arL : List (BitVec 32)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hb0 : DenseHdrBounds h0) (hlen0 : ArrLensOk h0 vivSimplifyArrs vs0)
    (hcw0 : CoreWitnessInv F0 F_cur h0 vs0) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hl0 : h0.cur_level = 0#64) (hdm0 : h0.dense_mode = 0#64)
    (hal_len0 : h0.arena_len.toNat ≤ vs0.arena.length)
    (href0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hgarb0 : arenaClauseGarb vs0.arena cref.toNat = false)
    (hcref2_lt : cref.toNat + 2 < vs0.arena.length)
    (h2_eq : vs0.arena[cref.toNat + 2]'hcref2_lt =
      BitVec.ofNat 32 (arenaClauseSize vs0.arena cref.toNat))
    (hold_lt32 : arenaClauseSize vs0.arena cref.toNat < 2 ^ 32)
    (hi2_le : i2.toNat ≤ arenaClauseSize vs0.arena cref.toNat)
    (hi2_nlt : ¬ i2.toNat < (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat)
    (hnsz0 : nsz = 0#32)
    (hnsz_len : nsz.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat i2.toNat).length)
    (hne1_all : ∀ j < arenaClauseSize vs0.arena cref.toNat,
      vs0.values[(vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8)
    (harL_len : arL.length = vs0.arena.length)
    (hout : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ q → arL[q]? = vs0.arena[q]?)
    (hQ : ∀ r h' vs' m'', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m'')
    (hm' : (Eq ((h0.set_inconsistent 1#64).At hp) ⋆
      (array (t := i32) h0.arena arL ⋆
        (array (t := i8) h0.values vs0.values ⋆ (ArrSet h0 vivSimpRemArrs vs0 ⋆ R)))) m') :
    Q (20#64, ()) m' := by
  have hi2_eq : i2.toNat = arenaClauseSize vs0.arena cref.toNat := by
    rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hi2_nlt; omega
  have hkp := vivSimpKept_props hcw0 hnd0 hl0 hal_len0 href0 hgarb0 hne1_all
  have hnil : vivSimpKept vs0.arena vs0.values cref.toNat
      (arenaClauseSize vs0.arena cref.toNat) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [← hi2_eq, ← hnsz_len, hnsz0]; rfl
  have hout0 : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + 0 ≤ q → arL[q]? = vs0.arena[q]? :=
    fun q hq => hout q (by simpa [hnsz0] using hq)
  have hvs_rem : ArrSet h0 vivSimpRemArrs vs0 =
      ArrSet (h0.set_inconsistent 1#64) vivSimpRemArrs { vs0 with arena := arL } := by
    rw [ArrSet.congr_hdr (h := h0) (h' := h0.set_inconsistent 1#64) rfl]
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .arena := fun h => by subst h; simp [vivSimpRemArrs] at ha
    cases a <;> first | exact False.elim (hne rfl) | rfl
  have hm_fin : (Eq ((h0.set_inconsistent 1#64).At hp) ⋆
      ArrSet (h0.set_inconsistent 1#64) vivSimplifyArrs { vs0 with arena := arL } ⋆ R) m' := by
    apply viv_simplify_merge_of_carved
    rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm'
    rw [← hvs_rem]; exact hm'
  exact viv_simplify_nsz0_post (h0 := h0) (vs0 := vs0)
    hb0 hlen0 hcw0 hnd0 rfl hl0 hdm0 rfl rfl rfl rfl rfl rfl rfl rfl
    id rfl (fun _ _ => rfl) rfl harL_len hout0 (hkp.2.2.2.2 hnil) hQ hm_fin

private theorem viv_loop1_kept_step
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {cref k i : BitVec 32}
    (hcw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hidx_len2 : cref.toNat + i.toNat + 3 < vs0.arena.length)
    (hlit_elem : (vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2).toNat < vs0.values.length)
    (hlit_lt : (vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hi_lt : i.toNat < arenaClauseSize vs0.arena cref.toNat)
    (hsz_bd : arenaClauseSize vs0.arena cref.toNat < 2 * dimacsBound)
    (hk_len : k.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat i.toNat).length)
    (hc_n1 : (0#32).slt (BitVec.signExtend 32
      (vs0.values[(vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2).toNat]'hlit_elem)) = false) :
    vs0.values[(vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8 ∧
    (i + 1).toNat = i.toNat + 1 ∧
    (BitVec.signExtend 32
        (vs0.values[(vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2).toNat]'hlit_elem) = 0#32 →
      (k + 1).toNat = (vivSimpKept vs0.arena vs0.values cref.toNat (i.toNat + 1)).length) ∧
    (BitVec.signExtend 32
        (vs0.values[(vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2).toNat]'hlit_elem) ≠ 0#32 →
      k.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat (i.toNat + 1)).length) := by
  have heq_idx : cref.toNat + 3 + i.toNat = cref.toNat + i.toNat + 3 := by omega
  have hget : vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32 =
      vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2 := by
    rw [heq_idx, List.getElem?_eq_getElem hidx_len2, Option.getD_some]
  have hv_ne1 :
      vs0.values[(vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8 := by
    rw [hget, List.getElem?_eq_getElem hlit_elem, Option.getD_some]
    have hv_dom := hcw0.vals_domain _ hlit_lt
    rw [hget, List.getElem?_eq_getElem hlit_elem, Option.getD_some] at hv_dom
    rcases viv_bv8_ne_one_of_not_sext32_sgt0 hv_dom (by simp [hc_n1]) with hv0 | hv0 <;> simp [hv0]
  have hk_le_i : k.toNat ≤ i.toNat :=
    hk_len ▸ vivSimpKept_length_le vs0.arena vs0.values cref.toNat i.toNat
  have hk_bound : k.toNat + 1 < 2 ^ 32 := by unfold dimacsBound at hsz_bd; omega
  have hsucc := vivSimpKept_succ vs0.arena vs0.values cref.toNat i.toNat
  refine ⟨hv_ne1, viv_bv32_succ_toNat i (by unfold dimacsBound at hsz_bd; omega),
    fun hsext => ?_, fun hnsext => ?_⟩
  · have hv0 : vs0.values[(vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat]?.getD 0#8 =
        0#8 := by
      rw [hget, List.getElem?_eq_getElem hlit_elem, Option.getD_some]
      exact viv_bv8_eq_zero_of_sext32 hsext
    rw [ite_eq_left_of_eq_true _ _ (eq_true hv0)] at hsucc
    rw [hsucc, List.length_append, List.length_singleton, ← hk_len]
    exact viv_bv32_succ_toNat k hk_bound
  · have hv0 : vs0.values[(vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat]?.getD 0#8 ≠
        0#8 := by
      rw [hget, List.getElem?_eq_getElem hlit_elem, Option.getD_some]
      intro he0; simp [he0] at hnsext
    rw [ite_eq_right_of_eq_false _ _ (eq_false hv0)] at hsucc
    exact hsucc ▸ hk_len

private theorem viv_loop1_step_bounds
    {h0 : FullHdr} {vs0 : ArrVals} {cref i : BitVec 32}
    (hb0 : DenseHdrBounds h0) (hval0_len : vs0.values.length = 2 * h0.max_vars.toNat)
    (hal_len0 : h0.arena_len.toNat ≤ vs0.arena.length)
    (hcref2_lt : cref.toNat + 2 < vs0.arena.length)
    (hcb1 : cref.toNat + 3 + arenaClauseSize vs0.arena cref.toNat ≤ h0.arena_len.toNat)
    (hcb_sz : arenaClauseSize vs0.arena cref.toNat < 2 * dimacsBound)
    (hcb_eq : vs0.arena[cref.toNat + 2]?.getD 0#32 =
      BitVec.ofNat 32 (arenaClauseSize vs0.arena cref.toNat))
    (hcb_lits : ∀ j < arenaClauseSize vs0.arena cref.toNat,
      (vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hc_lt : i.toNat < (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat) :
    let old_sz := arenaClauseSize vs0.arena cref.toNat
    vs0.arena[cref.toNat + 2]'hcref2_lt = BitVec.ofNat 32 old_sz ∧
    old_sz < 2 ^ 32 ∧
    i.toNat < old_sz ∧
    ((BitVec.setWidth 64 cref + 3#64 + BitVec.setWidth 64 i) * 4#64).toNat / 4 =
      cref.toNat + 3 + i.toNat ∧
    cref.toNat + 3 + i.toNat < vs0.arena.length ∧
    (vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
    ∃ (hidx_len2 : cref.toNat + i.toNat + 3 < vs0.arena.length)
      (_ : (vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2).toNat < vs0.values.length),
      (BitVec.setWidth 64 (vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2)).toNat <
        vs0.values.length := by
  intro old_sz
  have h2_eq : vs0.arena[cref.toNat + 2]'hcref2_lt = BitVec.ofNat 32 old_sz := by
    have h := hcb_eq; rwa [List.getElem?_eq_getElem hcref2_lt, Option.getD_some] at h
  have hold_lt32 : old_sz < 2 ^ 32 := by unfold dimacsBound at hcb_sz; omega
  have hi_lt : i.toNat < old_sz := by
    rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hc_lt; exact hc_lt
  have har_idx := viv_bv64_word_off2 cref i 3 (by
    have := hb0.arena_len_le; have := hb0.arena_cap_lt; unfold dimacsBound at *; omega)
  have hidx_len : cref.toNat + 3 + i.toNat < vs0.arena.length := by omega
  have hlit_lt := hcb_lits i.toNat hi_lt
  have hval_lt : (vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat < vs0.values.length := by
    have := hb0.cur_vars_le; omega
  have hidx_len2 : cref.toNat + i.toNat + 3 < vs0.arena.length := by omega
  have hlit_elem : (vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2).toNat < vs0.values.length := by
    have htmp := hval_lt
    have hidx2 : cref.toNat + 3 + i.toNat = cref.toNat + i.toNat + 3 := by omega
    simp only [hidx2, List.getElem?_eq_getElem hidx_len2, Option.getD_some] at htmp
    exact htmp
  refine ⟨h2_eq, hold_lt32, hi_lt, har_idx, hidx_len, hlit_lt, hidx_len2, hlit_elem, ?_⟩
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans
    (vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2).isLt (by decide : 2 ^ 32 < 2 ^ 64))]
  exact hlit_elem

private theorem viv_loop1_exit_kept_lt
    {vs0 : ArrVals} {cref k i : BitVec 32}
    (hcref2_lt : cref.toNat + 2 < vs0.arena.length)
    (hcb_sz : arenaClauseSize vs0.arena cref.toNat < 2 * dimacsBound)
    (hcb_eq : vs0.arena[cref.toNat + 2]?.getD 0#32 =
      BitVec.ofNat 32 (arenaClauseSize vs0.arena cref.toNat))
    (hi_le : i.toNat ≤ arenaClauseSize vs0.arena cref.toNat)
    (hk_len : k.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat i.toNat).length)
    (hne1 : ∀ j < i.toNat,
      vs0.values[(vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8)
    (hi_nlt : ¬ i.toNat < (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat)
    (hk_ne : k ≠ vs0.arena[cref.toNat + 2]'hcref2_lt) :
    let old_sz := arenaClauseSize vs0.arena cref.toNat
    vs0.arena[cref.toNat + 2]'hcref2_lt = BitVec.ofNat 32 old_sz ∧
    old_sz < 2 ^ 32 ∧
    i.toNat = old_sz ∧
    (vivSimpKept vs0.arena vs0.values cref.toNat old_sz).length < old_sz ∧
    ∀ j < old_sz,
      vs0.values[(vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8 := by
  intro old_sz
  have h2_eq : vs0.arena[cref.toNat + 2]'hcref2_lt = BitVec.ofNat 32 old_sz := by
    have h := hcb_eq; rwa [List.getElem?_eq_getElem hcref2_lt, Option.getD_some] at h
  have hold_lt32 : old_sz < 2 ^ 32 := by unfold dimacsBound at hcb_sz; omega
  have hi_eq : i.toNat = old_sz := by
    rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hi_nlt; omega
  have hkept_lt : (vivSimpKept vs0.arena vs0.values cref.toNat old_sz).length < old_sz := by
    have hle := vivSimpKept_length_le vs0.arena vs0.values cref.toNat old_sz
    have hne_n : k.toNat ≠ old_sz := fun heq => hk_ne (by
      rw [h2_eq]; apply BitVec.eq_of_toNat_eq
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32])
    rw [← hi_eq, ← hk_len]
    have hk_le_i : k.toNat ≤ i.toNat :=
      hk_len ▸ vivSimpKept_length_le vs0.arena vs0.values cref.toNat i.toNat
    omega
  exact ⟨h2_eq, hold_lt32, hi_eq, hkept_lt, hi_eq ▸ hne1⟩

private theorem viv_nsz3_facts
    {vs0 : ArrVals} {cref i2 nsz : BitVec 32} {h0 : FullHdr}
    (hb0 : DenseHdrBounds h0) (hcref_lt : cref.toNat < vs0.arena.length)
    (hcref2_lt : cref.toNat + 2 < vs0.arena.length)
    (hcb1 : cref.toNat + 3 + arenaClauseSize vs0.arena cref.toNat ≤ h0.arena_len.toNat)
    (h2_eq : vs0.arena[cref.toNat + 2]'hcref2_lt =
      BitVec.ofNat 32 (arenaClauseSize vs0.arena cref.toNat))
    (hold_lt32 : arenaClauseSize vs0.arena cref.toNat < 2 ^ 32)
    (hkept_lt : (vivSimpKept vs0.arena vs0.values cref.toNat
      (arenaClauseSize vs0.arena cref.toNat)).length < arenaClauseSize vs0.arena cref.toNat)
    (hi2_le : i2.toNat ≤ arenaClauseSize vs0.arena cref.toNat)
    (hi2_nlt : ¬ i2.toNat < (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat)
    (hnsz_len : nsz.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat i2.toNat).length)
    (hnsz0 : nsz ≠ 0#32) (hnsz1 : nsz ≠ 1#32) (hnsz2 : nsz ≠ 2#32) :
    i2.toNat = arenaClauseSize vs0.arena cref.toNat ∧
    (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat = arenaClauseSize vs0.arena cref.toNat ∧
    vs0.arena[cref.toNat]'hcref_lt = arenaHdr vs0.arena cref.toNat ∧
    cref.toNat + 3 + (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat ≤ h0.arena_len.toNat ∧
    cref.toNat + 3 + (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat < 2 * dimacsBound ∧
    3 ≤ nsz.toNat ∧
    nsz.toNat < (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat ∧
    (vivSimpKept vs0.arena vs0.values cref.toNat
      (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat).length = nsz.toNat := by
  have hi2_eq : i2.toNat = arenaClauseSize vs0.arena cref.toNat := by
    rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hi2_nlt; omega
  have hold32 : (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat =
      arenaClauseSize vs0.arena cref.toNat := by
    rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32]
  have hne0 : nsz.toNat ≠ 0 := fun h => hnsz0 (BitVec.eq_of_toNat_eq h)
  have hne1_n : nsz.toNat ≠ 1 := fun h => hnsz1 (BitVec.eq_of_toNat_eq h)
  have hne2 : nsz.toNat ≠ 2 := fun h => hnsz2 (BitVec.eq_of_toNat_eq h)
  refine ⟨hi2_eq, hold32,
    by unfold arenaHdr; rw [List.getElem?_eq_getElem hcref_lt, Option.getD_some],
    hold32 ▸ hcb1,
    by rw [hold32]; have := hb0.arena_len_le; have := hb0.arena_cap_lt
       unfold dimacsBound at *; omega,
    by omega,
    by rw [hold32, hnsz_len, hi2_eq]; exact hkept_lt,
    by rw [hold32, ← hi2_eq, ← hnsz_len]⟩

public theorem kissat_vivify_simplify_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec)
    (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec) :
    ∀ a m Q X, vivSimplifySpec a m Q X → Func.wp Γ kissat_vivify_simplify_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, vs0, R, hb0, hlen0, hcw0, hnd0, hdm0, hl0, href0, hgarb0, hm0, hQ⟩
  have har0_len : vs0.arena.length = h0.arena_cap.toNat := hlen0 .arena (by decide)
  have hval0_len : vs0.values.length = 2 * h0.max_vars.toNat := hlen0 .values (by decide)
  have hfl0_len_top : vs0.flags.length = h0.max_vars.toNat := hlen0 .flags (by decide)
  have hmv_lt0 : h0.max_vars.toNat < 2 * 2 ^ 28 := by
    have := hb0.max_vars_lt; unfold dimacsBound at this; exact this
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hb0.cur_vars_le
  have hal_len0 : h0.arena_len.toNat ≤ vs0.arena.length := by
    have := hb0.arena_len_le; omega
  have hcb := viv_arena_clause_bounds hcw0.arena hal_len0
    (by have := hb0.arena_len_le; have := hb0.arena_cap_lt; unfold dimacsBound at *; omega)
    (by have := hb0.cur_vars_le; have := hb0.max_vars_lt; unfold dimacsBound at *; omega)
    href0 hgarb0
  have hcref_lt : cref.toNat < vs0.arena.length := by have := hcb.1; omega
  have hcref2_lt : cref.toNat + 2 < vs0.arena.length := by have := hcb.1; omega
  have hm0c := viv_simplify_carve_mem hm0
  clear hm0
  unfold Func.wp kissat_vivify_simplify_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let old_sz := arenaClauseSize vs0.arena cref.toNat
      refine wp_loop_inv (ts := [i32, i32])
        (fun (k, i, ()) mL =>
          mL = m ∧ i.toNat ≤ old_sz ∧
          k.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat i.toNat).length ∧
          ∀ j < i.toNat,
            vs0.values[(vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8)
        (fun (_, i, ()) _ => old_sz - i.toNat)
        (fun J hJ => by
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ⟨rfl, Nat.zero_le _, rfl, fun _ hj => by simp at hj⟩)
        (fun J (k, i, ()) mL ⟨hmL, hi_le, hk_len, hne1⟩ hRec => by
          cases hmL
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                obtain ⟨h2_eq, hold_lt32, hi_lt, har_idx, hidx_len, hlit_lt,
                    hidx_len2, hlit_elem, hval_bd⟩ :=
                  viv_loop1_step_bounds hb0 hval0_len hal_len0 hcref2_lt hcb.1 hcb.2.2.1
                    hcb.2.2.2.1 hcb.2.2.2.2.2.2.1 (by assumption)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine viv_simp_flag_branch_wp hlen0 hcw0 hm0c ?_ ?_
                      · intro J hJ hm0f
                        clear hm0c
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact viv_sat_mark_loop_wp h2_eq hold_lt32
                                (by have := hcb.1; omega)
                                (by have := hcb.1; have := hb0.arena_len_le
                                    have := hb0.arena_cap_lt; omega)
                                hcv_le0 hmv_lt0 hval0_len hfl0_len_top hm0f hJ
                          · ftactic => exact hJ vs0.flags m rfl hm0f
                      · intro fl1 m_f hlen2 hcw2 hun2 hm_f2
                        clear hm0c
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i m_es1 pk1 hpk1 _ _ m_es2 hm_es2
                            exact viv_simplify_early_sat_wp (h0 := h0) (h2 := h0) (vs0 := vs0)
                              (vs2 := { vs0 with flags := fl1 }) hb0 hlen2 hcw2 hnd0 rfl hl0 hdm0
                              rfl rfl rfl rfl rfl rfl rfl rfl id rfl hun2 rfl
                              href0 hcref_lt rfl hpk1 hQ hm_es2
                  · ftactic =>
                      obtain ⟨hv_ne1, hi1_eq, hstep0, hstepNe0⟩ :=
                        viv_loop1_kept_step hcw0 hidx_len2 hlit_elem hlit_lt hi_lt hcb.2.2.1
                          hk_len (by assumption)
                      refine wp_join_group (ts := [i32]) (fun (k', ()) m1 =>
                        m1 = m ∧ k'.toNat =
                          (vivSimpKept vs0.arena vs0.values cref.toNat (i.toNat + 1)).length)
                        ?_ ?_
                      · intro _ (k', ()) m1 ⟨hm1, hk'⟩
                        cases hm1; rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              change old_sz - (i + 1).toNat < old_sz - i.toNat
                              rw [hi1_eq]; omega
                          · ftactic =>
                              refine ⟨rfl, by rw [hi1_eq]; exact hi_lt, by rw [hi1_eq]; exact hk',
                                fun j hj => ?_⟩
                              rw [hi1_eq] at hj
                              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | rfl
                              · exact hne1 j hj_lt
                              · exact hv_ne1
                      · intro Js hJs
                        dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact ⟨rfl, hstep0 (by assumption)⟩
                          · ftactic => exact ⟨rfl, hstepNe0 (by assumption)⟩
            · ftactic =>
                exact hQ 0#64 h0 vs0 m rfl hb0 hlen0 hcw0 hnd0 hl0 hdm0
                  rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
                  (fun h2c => False.elim (by cases h2c)) id rfl
                  (fun _ _ => rfl) rfl (Or.inl rfl)
                  (fun h20 => False.elim (by cases h20)) (fun _ => ⟨href0, hgarb0⟩)
                  (viv_simplify_merge_of_carved hm0c)
            · ftactic =>
                obtain ⟨h2_eq, hold_lt32, _, hkept_lt, hne1_all⟩ :=
                  viv_loop1_exit_kept_lt hcref2_lt hcb.2.2.1 hcb.2.2.2.1 hi_le hk_len hne1
                    (by assumption) (by assumption)
                let kept := fun k => vivSimpKept vs0.arena vs0.values cref.toNat k
                refine wp_loop_inv (ts := [i32, i32])
                  (fun (i2, nsz, ()) mL => ∃ arL : List (BitVec 32),
                    i2.toNat ≤ old_sz ∧
                    nsz.toNat = (kept i2.toNat).length ∧
                    arL.length = vs0.arena.length ∧
                    (∀ j < nsz.toNat, arL[cref.toNat + 3 + j]? = (kept i2.toNat)[j]?) ∧
                    (∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ q →
                      arL[q]? = vs0.arena[q]?) ∧
                    (Eq (h0.At hp) ⋆ array (t := i32) h0.arena arL ⋆
                      array (t := i8) h0.values vs0.values ⋆ ArrSet h0 vivSimpRemArrs vs0 ⋆ R) mL)
                  (fun (i2, _, ()) _ => old_sz - i2.toNat)
                  (fun J2 hJ2 => by
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨vs0.arena, Nat.zero_le _, rfl, rfl,
                          fun _ hj => by simp at hj, fun _ _ => rfl, hm0c⟩)
                  (fun J2 (i2, nsz, ()) mL ⟨arL, hi2_le, hnsz_len, harL_len, hin, hout, hmL⟩
                      hRec2 => by
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hc_i2 : i2.toNat < vs0.arena[cref.toNat + 2].toNat := by assumption
                          have hi2_lt : i2.toNat < old_sz := by
                            rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hc_i2
                            exact hc_i2
                          have har_i2_len : cref.toNat + i2.toNat + 3 < arL.length := by
                            have := hcb.1; omega
                          exact viv_simplify_loop2_step_wp (h2 := h0) (vs2 := vs0) (R := R)
                            hb0 hval0_len hcb.2.2.2.2.2.2.1
                            (by have := hcb.1; have := hb0.arena_len_le; have := hb0.arena_cap_lt
                                unfold dimacsBound at *; omega)
                            hi2_lt rfl rfl hnsz_len harL_len har_i2_len rfl hin hout rfl rfl hmL
                            fun nsz' m1 h1 => by
                              rcases h1 with ⟨arL', hnsz', harL', hin', hout', hm1⟩
                              exact hRec2 (i2 + 1, nsz', PUnit.unit) m1
                                (by change old_sz - (i2 + 1).toNat < old_sz - i2.toNat
                                    rw [viv_bv32_succ_toNat i2 (by omega)]; omega)
                                ⟨arL', by rw [viv_bv32_succ_toNat i2 (by omega)]; exact hi2_lt,
                                  by rw [viv_bv32_succ_toNat i2 (by omega)]; exact hnsz', harL',
                                  by rw [viv_bv32_succ_toNat i2 (by omega)]; exact hin', hout', hm1⟩
                      · ftactic =>
                          have hnsz0 : nsz = 0#32 := by
                            first | assumption | exact Classical.not_not.mp (by assumption)
                          rename_i m' hm'
                          exact viv_simplify_nsz0_branch hb0 hlen0 hcw0 hnd0 hl0 hdm0 hal_len0
                            href0 hgarb0 hcref2_lt h2_eq hold_lt32 hi2_le (by assumption) hnsz0
                            hnsz_len hne1_all harL_len hout hQ hm'
                      · ftactic =>
                          have hi2_nlt : ¬ i2.toNat < vs0.arena[cref.toNat + 2].toNat := by
                            assumption
                          have hnsz0 : nsz ≠ 0#32 := by assumption
                          have hnsz1 : nsz = 1#32 := by
                            first | assumption | exact Classical.not_not.mp (by assumption)
                          have hi2_eq : i2.toNat = old_sz := by
                            rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hi2_nlt
                            omega
                          have hkp := vivSimpKept_props hcw0 hnd0 hl0 hal_len0 href0 hgarb0 hne1_all
                          have harL3 : cref.toNat + 3 < arL.length := by have := hcb.1; omega
                          refine viv_simp_flag_branch_wp hlen0 hcw0 hmL ?_ ?_
                          · intro J hJ hmLf
                            clear hmL
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact viv_mark_lit_jmp_wp (vals := vs0.values) (fl := vs0.flags)
                                    (by framecalc using hmLf) (by omega) (by omega) (by omega)
                                    fun fl' m' hlen' hm' => hJ fl' m' hlen' (by framecalc using hm')
                              · ftactic => exact hJ vs0.flags mL rfl hmLf
                          · intro fl1 m_f hlen2 hcw2 hun2 hm_f2
                            clear hmL
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i m_ar pk pk_h hpk_len hm_ar m' hm'
                                rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm'
                                exact viv_simplify_nsz1_prep_wp hUnit (h0 := h0) (h2 := h0)
                                  (vs0 := vs0) (vs2 := { vs0 with flags := fl1 })
                                  (hdr0 := vs0.arena[cref.toNat]'hcref_lt)
                                  (old_sz_bv := vs0.arena[cref.toNat + 2]'hcref2_lt)
                                  (old_sz := old_sz) hb0 hlen2 hcw2 hnd0 rfl hl0 hdm0
                                  rfl rfl rfl rfl rfl rfl rfl rfl id rfl hun2 rfl
                                  href0 hcref_lt rfl
                                  (by have := hcb.1; omega)
                                  (by have := hcb.1; have := hb0.arena_len_le
                                      have := hb0.arena_cap_lt; unfold dimacsBound at *; omega)
                                  harL_len (by rw [← hi2_eq]; exact hin 0 (by rw [hnsz1]; decide))
                                  (fun q hq => hout q (by
                                    rcases hq with h | h; exact Or.inl h
                                    rw [hnsz1]; exact Or.inr h))
                                  (by rw [← hi2_eq, ← hnsz_len, hnsz1]; rfl)
                                  hkp.2.2.2.1 hkp.1 rfl pk_h hQ hm'
                      · ftactic =>
                          have hi2_nlt : ¬ i2.toNat < vs0.arena[cref.toNat + 2].toNat := by
                            assumption
                          have hnsz0 : nsz ≠ 0#32 := by assumption
                          have hnsz1 : nsz ≠ 1#32 := by assumption
                          have hnsz2 : nsz = 2#32 := by
                            first | assumption | exact Classical.not_not.mp (by assumption)
                          have hi2_eq : i2.toNat = old_sz := by
                            rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hi2_nlt
                            omega
                          have hkp := vivSimpKept_props hcw0 hnd0 hl0 hal_len0 href0 hgarb0 hne1_all
                          have harL3 : cref.toNat + 3 < arL.length := by have := hcb.1; omega
                          have harL4 : cref.toNat + 4 < arL.length := by
                            have := hcb.1; have := hcb.2.1; omega
                          refine viv_simp_flag_branch_wp hlen0 hcw0 hmL ?_ ?_
                          · intro J hJ hmLf
                            clear hmL
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact viv_mark_lit2_jmp_wp (vals := vs0.values) (fl := vs0.flags)
                                    (by framecalc using hmLf) (by omega) (by omega) (by omega)
                                    fun fl' m' hlen' hm' =>
                                      hJ fl' m' hlen' (by framecalc using hm')
                              · ftactic => exact hJ vs0.flags mL rfl hmLf
                          · intro fl1 m_f hlen2 hcw2 hun2 hm_f2
                            clear hmL
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact viv_simplify_nsz2_prep_wp hBin (h0 := h0) (h2 := h0)
                                  (vs0 := vs0) (vs2 := { vs0 with flags := fl1 })
                                  (hdr0 := vs0.arena[cref.toNat]'hcref_lt)
                                  (old_sz_bv := vs0.arena[cref.toNat + 2]'hcref2_lt)
                                  (old_sz := old_sz) hb0 hlen2 hcw2 hnd0 rfl hl0 hdm0
                                  rfl rfl rfl rfl rfl rfl rfl rfl id rfl hun2 rfl
                                  href0 hcref_lt rfl harL_len harL3 harL4 rfl rfl
                                  (by rw [← hi2_eq]; exact hin 0 (by rw [hnsz2]; decide))
                                  (by rw [← hi2_eq]; exact hin 1 (by rw [hnsz2]; decide))
                                  (fun q hq => hout q (by
                                    rcases hq with h | h; exact Or.inl h
                                    rw [hnsz2]; exact Or.inr h))
                                  (by rw [← hi2_eq, ← hnsz_len, hnsz2]; rfl)
                                  hkp.2.2.2.1 hkp.1 rfl hQ hm_f2
                      · ftactic =>
                          rename_i m1_old pk1 pk1_h hpk1_len hm1 m' pk2 pk2_h hpk2_len hm'
                          obtain ⟨hi2_eq, hold32, hhdr0_eq, hold_bd, hbd2,
                              hnsz3, hnsz_lt, hkept_len⟩ :=
                            viv_nsz3_facts hb0 hcref_lt hcref2_lt hcb.1 h2_eq hold_lt32 hkept_lt
                              hi2_le (by assumption) hnsz_len
                              (by assumption) (by assumption) (by assumption)
                          have hkp := vivSimpKept_props hcw0 hnd0 hl0 hal_len0 href0 hgarb0 hne1_all
                          rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm'
                          exact viv_simplify_shrink_wp (h0 := h0) (h2 := h0)
                            (vs0 := vs0) (vs2 := vs0) (hdr0 := vs0.arena[cref.toNat]'hcref_lt)
                            (old_sz_bv := vs0.arena[cref.toNat + 2]'hcref2_lt)
                            (arL := arL) hb0 hlen0 hcw0 hnd0 rfl hl0 hdm0 rfl rfl rfl rfl
                            rfl rfl rfl rfl rfl id rfl (fun _ _ => rfl) rfl
                            href0 hgarb0 hcref_lt hcref2_lt hhdr0_eq rfl hold_bd hal_len0
                            hbd2 hnsz3 hnsz_lt
                            (by rw [pk2_h, List.length_set, pk1_h, List.length_set, harL_len])
                            (by rw [pk2_h, pk1_h]) harL_len
                            (fun j hj => by rw [hold32, ← hi2_eq]; exact hin j hj) hout
                            hkept_len (hold32 ▸ hkp.2.2.2.1) (hold32 ▸ hkp.1) (hold32 ▸ hkp.2.1)
                            rfl hQ hm'))

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
