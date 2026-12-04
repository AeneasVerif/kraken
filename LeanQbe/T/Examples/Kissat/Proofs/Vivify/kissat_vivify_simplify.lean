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
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-!
# Soundness Proof of `kissat_vivify_simplify` (`Proofs.Vivify.kissat_vivify_simplify`)

Zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`framecalc.check = true`, `framecalc.canonAddr = true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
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

private theorem viv_simplify_shrink_dw_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {cref old_sz_bv nsz nhdr : BitVec 32}
    {arL ar_fin : List (BitVec 32)}
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2)
    (hdw2 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs2)
    (habs2 : DenseWatchLargeOk h0 vs0 → ∀ l < 2 * h2.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
        (watchSize vs2.watch_vec l), pr.2 ≠ cref)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hsz_a2 : arenaClauseSize vs2.arena cref.toNat = old_sz_bv.toNat)
    (hnsz_lt : nsz.toNat < old_sz_bv.toNat)
    (hout : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ q → arL[q]? = vs2.arena[q]?)
    (harf_eq : ar_fin =
      (if arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
       then ((arL.set (cref.toNat + 2) (BitVec.ofNat 32 nsz.toNat)).set
         (cref.toNat + 1) 2#32).set
         (cref.toNat + 3 + arenaClauseSize vs2.arena cref.toNat - 1) 4294967295#32
       else (arL.set (cref.toNat + 2) (BitVec.ofNat 32 nsz.toNat)).set
         (cref.toNat + 1) 2#32).set cref.toNat nhdr)
    (hrefs_eq : arenaClauseRefs ar_fin h2.arena_len.toNat =
      arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hdw0 : DenseWatchLargeOk h0 vs0) :
    DenseWatchLargeOk h2 { vs2 with arena := ar_fin } := by
  let vs_f := { vs2 with arena := ar_fin }
  refine viv_denseWatchLargeOk_of_abs_upd (hdw2 hdw0) rfl rfl
    hrefs_eq (habs2 hdw0) fun r hr hne => ?_
  have hwf_r := hcw2.arena.refs_wf r hr
  have hwf_c := hcw2.arena.refs_wf cref.toNat href2
  have hdisj := Forward.arenaRefs_disjoint hr href2 hne
  have hno_r := hwf_r.2.2.1
  have hno_c := hwf_c.2.2.1
  have hsz_r : 2 ≤ arenaClauseSize vs2.arena r := by have := hwf_r.2.1; omega
  have hsz_c : 2 ≤ arenaClauseSize vs2.arena cref.toNat := by have := hwf_c.2.1; omega
  have har_r : ∀ k, r ≤ k → k < r + 5 → ar_fin[k]? = vs2.arena[k]? := by
    intro k hk1 hk2
    have hout_r :
        k < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs2.arena cref.toNat ≤ k := by
      rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
    rw [harf_eq, List.getElem?_set_ne (by rcases hout_r with h | h <;> omega)]
    split
    · rw [List.getElem?_set_ne (by rcases hout_r with h | h <;> omega),
        List.getElem?_set_ne (by rcases hout_r with h | h <;> omega),
        List.getElem?_set_ne (by rcases hout_r with h | h <;> omega)]
      exact hout k
        (by rcases hout_r with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
    · rw [List.getElem?_set_ne (by rcases hout_r with h | h <;> omega),
        List.getElem?_set_ne (by rcases hout_r with h | h <;> omega)]
      exact hout k
        (by rcases hout_r with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  exact ⟨by unfold arenaClauseGarb arenaHdr; dsimp only [vs_f]
            exact congrArg (fun x => (x.getD 0#32 &&& 0x00080000#32) != 0#32)
              (har_r r (Nat.le_refl _) (by omega)),
    by dsimp only [vs_f]; rw [har_r (r + 3) (by omega) (by omega)],
    by dsimp only [vs_f]; rw [har_r (r + 4) (by omega) (by omega)]⟩

private theorem viv_simplify_shrink_lits {vs0 : ArrVals} {h2_cv : Nat}
    {cref hdr0 old_sz_bv nsz nhdr : BitVec 32} {arL ar_in ar_shrk ar_fin : List (BitVec 32)}
    (hnsz3 : 3 ≤ nsz.toNat) (hnsz_lt : nsz.toNat < old_sz_bv.toNat)
    (har_in_eq : ar_in = (arL.set (cref.toNat + 2) nsz).set (cref.toNat + 1) 2#32)
    (hin : ∀ j < nsz.toNat,
      arL[cref.toNat + 3 + j]? =
        (vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat)[j]?)
    (hkept_len :
      (vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).length = nsz.toNat)
    (hlits_lt : ∀ l ∈ vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat,
      l.toNat < 2 * h2_cv)
    (h_nodup : (List.map (· / 2)
      ((vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).map BitVec.toNat)).Nodup)
    (har_s : ar_shrk = (if hdr0 &&& 8388608#32 = 0#32
      then ar_in.set (cref.toNat + 3 + old_sz_bv.toNat - 1) 4294967295#32 else ar_in))
    (har_fin : ar_fin = ar_shrk.set cref.toNat nhdr)
    (hlen3 : cref.toNat + 3 < ar_shrk.length) (hlen4 : cref.toNat + 4 < ar_shrk.length)
    (hfin3_lt : cref.toNat + 3 < ar_fin.length) (hfin4_lt : cref.toNat + 4 < ar_fin.length) :
    (ar_fin[cref.toNat + 3]'hfin3_lt).toNat < 2 * h2_cv ∧
    (ar_fin[cref.toNat + 4]'hfin4_lt).toNat < 2 * h2_cv ∧
    ar_fin[cref.toNat + 3]'hfin3_lt ≠ ar_fin[cref.toNat + 4]'hfin4_lt := by
  have har_shrk3 : ar_shrk[cref.toNat + 3]? =
      (vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat)[0]? := by
    have h0 := hin 0 (by omega)
    rw [har_s]; split
    · rw [List.getElem?_set_ne (by omega), har_in_eq,
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), h0]
    · rw [har_in_eq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), h0]
  have har_shrk4 : ar_shrk[cref.toNat + 4]? =
      (vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat)[1]? := by
    have h1 := hin 1 (by omega)
    rw [har_s]; split
    · rw [List.getElem?_set_ne (by omega), har_in_eq,
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), h1]
    · rw [har_in_eq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), h1]
  have hfin_k0 : ar_fin[cref.toNat + 3]? = some (ar_shrk[cref.toNat + 3]'hlen3) := by
    rw [har_fin, List.getElem?_set_ne (by omega), List.getElem?_eq_getElem hlen3]
  have hfin_k1 : ar_fin[cref.toNat + 4]? = some (ar_shrk[cref.toNat + 4]'hlen4) := by
    rw [har_fin, List.getElem?_set_ne (by omega), List.getElem?_eq_getElem hlen4]
  have hl0_mem : ar_shrk[cref.toNat + 3]'hlen3 ∈
      vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat := by
    have hk0 := har_shrk3
    rw [List.getElem?_eq_getElem hlen3, List.getElem?_eq_getElem (by rw [hkept_len]; omega)] at hk0
    rw [Option.some.inj hk0]; exact List.getElem_mem _
  have hl1_mem : ar_shrk[cref.toNat + 4]'hlen4 ∈
      vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat := by
    have hk1 := har_shrk4
    rw [List.getElem?_eq_getElem hlen4, List.getElem?_eq_getElem (by rw [hkept_len]; omega)] at hk1
    rw [Option.some.inj hk1]; exact List.getElem_mem _
  have hne_lits : (ar_shrk[cref.toNat + 3]'hlen3) ≠ (ar_shrk[cref.toNat + 4]'hlen4) := by
    intro heq
    have hk0 := har_shrk3; have hk1 := har_shrk4
    rw [List.getElem?_eq_getElem hlen3, List.getElem?_eq_getElem (by rw [hkept_len]; omega)] at hk0
    rw [List.getElem?_eq_getElem hlen4, List.getElem?_eq_getElem (by rw [hkept_len]; omega)] at hk1
    have hd0 : ((vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).map
        (fun x => x.toNat / 2)).Nodup := by
      rw [List.map_map] at h_nodup; exact h_nodup
    have h01 := (List.pairwise_iff_getElem.mp hd0) 0 1 (by simp [hkept_len]; omega)
      (by simp [hkept_len]; omega) (by omega)
    simp only [List.getElem_map] at h01
    apply h01
    rw [← Option.some.inj hk0, ← Option.some.inj hk1, heq]
  have hfin_eq3 : ar_fin[cref.toNat + 3]'hfin3_lt = ar_shrk[cref.toNat + 3]'hlen3 :=
    Option.some.inj ((List.getElem?_eq_getElem hfin3_lt).symm.trans hfin_k0)
  have hfin_eq4 : ar_fin[cref.toNat + 4]'hfin4_lt = ar_shrk[cref.toNat + 4]'hlen4 :=
    Option.some.inj ((List.getElem?_eq_getElem hfin4_lt).symm.trans hfin_k1)
  refine ⟨by rw [hfin_eq3]; exact hlits_lt _ hl0_mem,
    by rw [hfin_eq4]; exact hlits_lt _ hl1_mem,
    by rw [hfin_eq3, hfin_eq4]; exact hne_lits⟩

private theorem viv_simplify_shrink_wp {Γ : Env}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {cref hdr0 old_sz_bv nsz : BitVec 32} {hp ar_ptr : BitVec 64}
    {arL ar_in : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m_in : Mem 64}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hcfg02 : h0.CfgEq h2) (hl2 : h2.cur_level = 0#64) (hdm2 : h2.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len) (hoom2 : h2.oom = 0#64)
    (hdw2 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs2)
    (habs2 : DenseWatchLargeOk h0 vs0 → ∀ l < 2 * h2.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
        (watchSize vs2.watch_vec l), pr.2 ≠ cref)
    (har2 : vs2.arena = vs0.arena)
    (hun2 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hgarb2 : arenaClauseGarb vs2.arena cref.toNat = false)
    (hcref_ne : cref ≠ 0xFFFFFFFF#32)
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
                (Expr.let_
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
                 Expr.let_
                   { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                     args := (Arg.var cref, PUnit.unit) } fun p =>
                 Expr.let_
                   { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                     args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
                 Expr.let_
                   { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                     args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
                 Expr.let_
                   { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                     args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
                 Expr.load (Ty.bits 32) (Arg.var p.fst) fun ld_1 =>
                 Expr.group (sig := [[]])
                   (fun _ => Blocks.cons (fun _ =>
                     Expr.let_
                       { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                         args := (Arg.var hp, Arg.imm 760, PUnit.unit) } fun p =>
                     Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
                       (Expr.ret (Arg.imm 2, PUnit.unit))) Blocks.nil)
                   fun Js =>
                   Expr.let_
                     { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.and (Ty.bits 32),
                       args := (Arg.var ld_1, Arg.imm 2147483647, PUnit.unit) } fun p =>
                   Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool])
                     "kissat_push_watch"
                     (Arg.var hp, Arg.var ld, Arg.var p.fst, Arg.var cref, Arg.imm 2, PUnit.unit)
                     fun p =>
                   Expr.jnz (Arg.var p.fst)
                     (Expr.let_
                       { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.and (Ty.bits 32),
                         args := (Arg.var ld, Arg.imm 2147483647, PUnit.unit) } fun p =>
                      Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool])
                        "kissat_push_watch"
                        (Arg.var hp, Arg.var ld_1, Arg.var p.fst, Arg.var cref, Arg.imm 2,
                          PUnit.unit) fun p =>
                      Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                        (Expr.jump Js.fst PUnit.unit))
                     (Expr.jump Js.fst PUnit.unit))) Blocks.nil)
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
          have hnh0_eq : nh0 = if hdr0 &&& 4194304#32 ≠ 0#32 then
              (if (hdr0 &&& 524287#32) ≥ nsz then
                (hdr0 &&& ~~~524287#32) ||| ((nsz - 1#32) &&& 524287#32)
              else hdr0) else hdr0 := hnh0
          have hlits_eq : arenaClauseLits ar_fin cref.toNat =
              (vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).map BitVec.toNat := by
            have hsz_f : arenaClauseSize ar_fin cref.toNat = nsz.toNat := by
              unfold arenaClauseSize
              rw [harf_eq, hsz_a2, List.getElem?_set_ne (by omega)]
              split
              · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                  List.getElem?_set_self (by rw [harL_len]; omega)]
                simp
              · rw [List.getElem?_set_ne (by omega),
                  List.getElem?_set_self (by rw [harL_len]; omega)]
                simp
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
            rw [harf_j, h_in, List.getElem?_eq_getElem (by rw [hkept_len]; exact hj),
              Option.getD_some]
          have hlits_lt_f : ∀ l ∈ arenaClauseLits ar_fin cref.toNat,
              l < 2 * h2.cur_vars.toNat := by
            rw [hlits_eq]
            intro l hl
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
            exact hlits_lt x hx
          have hnh0_ite : nh0 =
              (if hdr0 &&& 4194304#32 ≠ 0#32 ∧ hdr0 &&& 524287#32 ≥ nsz then
                (hdr0 &&& ~~~524287#32) ||| ((nsz - 1#32) &&& 524287#32) else hdr0) := by
            rw [hnh0_eq]
            by_cases h1 : hdr0 &&& 4194304#32 ≠ 0#32 <;>
              by_cases h2c : (hdr0 &&& 524287#32) ≥ nsz <;> simp [h1, h2c]
          have hnh1_eq : nhdr = (let nh0' := if hdr0 &&& 4194304#32 ≠ 0#32 ∧
                hdr0 &&& 524287#32 ≥ nsz then
              (hdr0 &&& ~~~524287#32) ||| ((nsz - 1#32) &&& 524287#32) else hdr0;
              if nh0' &&& 8388608#32 = 0#32 then nh0' ||| 8388608#32 else nh0') := by
            by_cases h8 : hdr0 &&& 8388608#32 = 0#32
            · have h8' := hbits.2.2.2.2.2.mpr h8
              rw [hnhdr, hnh0_ite, ite_eq_left_of_eq_true _ _ (eq_true h8)]
              dsimp only
              rw [ite_eq_left_of_eq_true _ _ (eq_true h8')]
            · have h8' : ¬ ((if hdr0 &&& 4194304#32 ≠ 0#32 ∧ hdr0 &&& 524287#32 ≥ nsz then
                  (hdr0 &&& ~~~524287#32) ||| ((nsz - 1#32) &&& 524287#32) else hdr0) &&&
                  8388608#32 = 0#32) := fun h => h8 (hbits.2.2.2.2.2.mp h)
              rw [hnhdr, hnh0_ite, ite_eq_right_of_eq_false _ _ (eq_false h8)]
              dsimp only
              rw [ite_eq_right_of_eq_false _ _ (eq_false h8')]
          have hscw := viv_simplify_shrink_cw hb2 hlen2 hcw2
            (by rw [har2, hal2]; exact hnd0) hl2 hdm2 href2 hgarb2 hnsz3
            (by rw [hsz_a2]; exact hnsz_lt) harL_len
            (fun q hq => hout q (by
              rcases hq with h | h; exact Or.inl h; exact Or.inr (by omega)))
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
            apply viv_simplify_merge_of_carved
            rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm3
            rw [← hvs_rem]; exact hm3
          have hdw_f : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs_f :=
            fun hdw0 => viv_simplify_shrink_dw_ok hcw2 hdw2 habs2 href2 hsz_a2 hnsz_lt hout
              harf_eq hscw.2.2.2.1 hdw0
          have hfin3_lt : cref.toNat + 3 < ar_fin.length := by
            rw [har_fin, List.length_set, har_s_len]; omega
          have hfin4_lt : cref.toNat + 4 < ar_fin.length := by
            rw [har_fin, List.length_set, har_s_len]; omega
          have ⟨hfl0, hfl1, hne_lits⟩ := viv_simplify_shrink_lits hnsz3 hnsz_lt har_in_eq hin
            hkept_len hlits_lt h_nodup har_s har_fin hlen3 hlen4 hfin3_lt hfin4_lt
          exact viv_simplify_shrink_push_wp hPush (X := X) (h0 := h0) (h3 := h2)
            (vs0 := vs0) (vs3 := vs_f)
            (l0 := ar_fin[cref.toNat + 3]'hfin3_lt) (l1 := ar_fin[cref.toNat + 4]'hfin4_lt)
            hb2 hscw.1 hscw.2.1 hscw.2.2.1 hcfg02 hl2 hdm2 hcv2 hal2 hpr2 hfl2
            htl2 hmcl2 hext2 hdw_f hoom2 habs2 hfl0 hfl1
            (by dsimp only [vs_f]; rw [List.getElem?_eq_getElem hfin3_lt, Option.getD_some])
            (by dsimp only [vs_f]; rw [List.getElem?_eq_getElem hfin4_lt, Option.getD_some])
            hne_lits (by rw [hscw.2.2.2.1, har2, hal2])
            (fun a ha => by
              have h1 : vs_f.get a = vs2.get a := by
                have hne : a ≠ .arena := fun h => ha (h ▸ by decide)
                cases a <;> first | exact False.elim (hne rfl) | rfl
              rw [h1]; exact hun2 a ha)
            hcref_ne (by unfold dimacsBound at hbd2; omega) hscw.2.2.2.2.1 hscw.2.2.2.2.2 hQ hm_f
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
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len) (hoom2 : h2.oom = 0#64)
    (hdw2 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs2)
    (har2 : vs2.arena = vs0.arena)
    (hun2 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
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
  have hdw3 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h3 vs3 := by
    intro hdw0
    have hcr_L : cref.toNat < arL.length := by rw [harL_len, har2]; exact hcref_lt
    have h19 : ((arenaHdr vs2.arena cref.toNat ||| 524288#32) &&& 0x00080000#32) ≠ 0#32 :=
      fun h0 => by have hg := congrArg (·.getLsbD 19) h0; simp at hg
    have hgarb_c : arenaClauseGarb ar_g cref.toNat = true := by
      unfold arenaClauseGarb arenaHdr; dsimp only [ar_g]
      rw [List.getElem?_set_self hcr_L, Option.getD_some]; exact bne_iff_ne.mpr h19
    refine viv_denseWatchLargeOk_markGarb_gen (hdw2 hdw0) rfl rfl rfl
      (fun _ => hoom2) hmg_ar.1 (fun _ _ => List.Sublist.refl _) hgarb_c (fun r hr hne => ?_)
    have hwf_r := hcw2.arena.refs_wf r hr
    have hwf_c := hcw2.arena.refs_wf cref.toNat href2
    have hdisj := Forward.arenaRefs_disjoint hr href2 hne
    have hno_r := hwf_r.2.2.1
    have hno_c := hwf_c.2.2.1
    have hsz_r : 2 ≤ arenaClauseSize vs2.arena r := by have := hwf_r.2.1; omega
    have hsz_c : 2 ≤ arenaClauseSize vs2.arena cref.toNat := by have := hwf_c.2.1; omega
    have har_r : ∀ k, r ≤ k → k < r + 5 → ar_g[k]? = vs2.arena[k]? := fun k hk1 hk2 => by
      dsimp only [ar_g]
      rw [List.getElem?_set_ne (by rcases hdisj with h | h; omega; omega)]
      exact hout1 k (by
        rcases hdisj with h | h
        · exact Or.inl (by omega)
        · have hsz1 : 1 ≤ arenaClauseSize vs2.arena cref.toNat := by omega
          exact Or.inr (by omega))
    exact ⟨by unfold arenaClauseGarb arenaHdr; dsimp only [vs3]
              exact congrArg (fun x => (x.getD 0#32 &&& 0x00080000#32) != 0#32)
                (har_r r (Nat.le_refl _) (by omega)),
      by dsimp only [vs3]; rw [har_r (r + 3) (by omega) (by omega)],
      by dsimp only [vs3]; rw [har_r (r + 4) (by omega) (by omega)]⟩
  exact viv_simplify_nsz1_wp hUnit (h0 := h0) (h3 := h3) (vs0 := vs0) (vs3 := vs3)
    (hdr0 := hdr0) hcw_g.1 hcw_g.2.1 hcw_g.2.2.1 hcw_g.2.2.2
    hcfg02 hl2 hdm2 hcv2 hal2 hpr2 hfl2 htl2 hmcl2 hext2 hdw3
    (by change arenaClauseRefs ar_g h2.arena_len.toNat =
          arenaClauseRefs vs0.arena h0.arena_len.toNat
        rw [hmg_ar.1, har2, hal2])
    (fun a ha => by
      have h1 : vs3.get a = vs2.get a := by
        have hne : a ≠ .arena := fun h => ha (h ▸ by decide)
        cases a <;> first | exact False.elim (hne rfl) | rfl
      rw [h1]; exact hun2 a ha)
    har_g3 (by have := hb2.arena_cap_lt; have := hlen2 .arena (by decide); omega)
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
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len)
    (hdw2 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs2)
    (habs2 : DenseWatchLargeOk h0 vs0 → ∀ l < 2 * h2.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
        (watchSize vs2.watch_vec l), pr.2 ≠ cref)
    (har2 : vs2.arena = vs0.arena)
    (hun2 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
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
    hb2 hlen2 hcw2 (by rw [har2, hal2]; exact hnd0) hcfg02 hl2 hdm2 hcv2 hal2 hpr2 hfl2
    htl2 hmcl2 hext2 hdw2 habs2
    (by rw [har2, hal2]) hun2 href2 hcref_lt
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

public theorem kissat_vivify_simplify_wp (Γ : Env)
    (hUnwatch : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec)
    (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) :
    ∀ a m Q X, vivSimplifySpec a m Q X → Func.wp Γ kissat_vivify_simplify_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, vs0, R, hb0, hlen0, hcw0, hnd0, hdm0, hl0, hoom0, href0, hgarb0, hm0, hQ⟩
  have har0_len : vs0.arena.length = h0.arena_cap.toNat := hlen0 .arena (by decide)
  have hval0_len : vs0.values.length = 2 * h0.max_vars.toNat := hlen0 .values (by decide)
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
                have hc_lt : i.toNat < vs0.arena[cref.toNat + 2].toNat := by assumption
                have h2_eq : vs0.arena[cref.toNat + 2] = BitVec.ofNat 32 old_sz := by
                  have h := hcb.2.2.2.1
                  rwa [List.getElem?_eq_getElem hcref2_lt, Option.getD_some] at h
                have hold_lt32 : old_sz < 2 ^ 32 := by
                  have := hcb.2.2.1; unfold dimacsBound at *; omega
                have hi_lt : i.toNat < old_sz := by
                  rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hc_lt
                  exact hc_lt
                have har_idx : ((BitVec.setWidth 64 cref + 3#64 + BitVec.setWidth 64 i) *
                    4#64).toNat / 4 = cref.toNat + 3 + i.toNat :=
                  viv_bv64_word_off2 cref i 3 (by
                    have := hcb.1; have := hb0.arena_len_le; have := hb0.arena_cap_lt
                    unfold dimacsBound at *; omega)
                have hidx_len : cref.toNat + 3 + i.toNat < vs0.arena.length := by
                  have := hcb.1; omega
                have hval_lt : (vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat <
                    vs0.values.length := by
                  have := hcb.2.2.2.2.2.2.1 i.toNat hi_lt
                  have := hb0.cur_vars_le; omega
                have hlit_lt : (vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat <
                    2 * h0.cur_vars.toNat :=
                  hcb.2.2.2.2.2.2.1 i.toNat hi_lt
                have hidx_len2 : cref.toNat + i.toNat + 3 < vs0.arena.length := by omega
                have hlit_elem : (vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2).toNat <
                    vs0.values.length := by
                  have htmp := hval_lt
                  have hidx2 : cref.toNat + 3 + i.toNat = cref.toNat + i.toNat + 3 := by omega
                  simp only [hidx2, List.getElem?_eq_getElem hidx_len2, Option.getD_some] at htmp
                  exact htmp
                have hval_bd : (BitVec.setWidth 64
                    (vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2)).toNat <
                    vs0.values.length := by
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans
                    (vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2).isLt
                    (by decide : 2 ^ 32 < 2 ^ 64))]
                  exact hlit_elem
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hsext : (0#32).slt (BitVec.signExtend 32
                          (vs0.values[(vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2).toNat]'
                            hlit_elem)) = true := by assumption
                      have heq_idx : cref.toNat + 3 + i.toNat = cref.toNat + i.toNat + 3 := by omega
                      have hget : vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32 =
                          vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2 := by
                        rw [heq_idx, List.getElem?_eq_getElem hidx_len2, Option.getD_some]
                      have hv1 : vs0.values[(vs0.arena[cref.toNat + 3 + i.toNat]?.getD
                          0#32).toNat]?.getD 0#8 = 1#8 := by
                        rw [hget, List.getElem?_eq_getElem hlit_elem, Option.getD_some]
                        have hv_dom := hcw0.vals_domain _ hlit_lt
                        rw [hget, List.getElem?_eq_getElem hlit_elem, Option.getD_some] at hv_dom
                        rcases hv_dom with h0v | h0v | h0v
                        · simp [h0v] at hsext
                        · exact h0v
                        · simp [h0v] at hsext
                      have hcref4_lt : cref.toNat + 4 < vs0.arena.length := by
                        have := hcb.1; have := hcb.2.1; omega
                      have hcref_bd : cref.toNat + 4 < 2 * dimacsBound := by
                        have := hcb.1; have := hcb.2.1; have := hb0.arena_len_le
                        have := hb0.arena_cap_lt; unfold dimacsBound at *; omega
                      refine viv_unwatch_two_wp hUnwatch hb0 hlen0 hcw0.arena hcw0.watches
                        hdm0 hoom0 href0 hgarb0 (by omega) hcref4_lt hcref_bd hm0c ?_
                      clear hm0c
                      intro wus2 wv2 ws2 m2 hcfg2 hb2 hlen2 hmw2 hdw_abs2 hm2
                      let h2 := h0.set_wusable wus2
                      let vs2 := { vs0 with watch_vec := wv2, watch_stk := ws2 }
                      have hcw2 : CoreWitnessInv F0 F_cur h2 vs2 :=
                        Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h2) (vs' := vs2)
                          hcw0 hl0 rfl hl0 rfl (fun hinc => hcw0.inconsistent_sound hinc)
                          rfl rfl rfl rfl rfl rfl hcw0.arena hmw2 hcw0.srch_ok
                      exact viv_simplify_early_sat_wp (h0 := h0) (h2 := h2) (vs0 := vs0)
                        (vs2 := vs2) hb2 hlen2 hcw2 hnd0 hcfg2 hl0 hdm0 rfl rfl rfl rfl
                        rfl rfl rfl hoom0 (fun hdw0 => (hdw_abs2 hdw0).1) rfl
                        (fun _ ha => viv_arrVals_set_watches_ne vs0 wv2 ws2 ha)
                        href0 hcref_lt (by omega) rfl hQ rfl hm2
                  · ftactic =>
                      have hc_n1 : (0#32).slt (BitVec.signExtend 32
                          (vs0.values[(vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2).toNat]'
                            hlit_elem)) = false := by assumption
                      have heq_idx : cref.toNat + 3 + i.toNat = cref.toNat + i.toNat + 3 := by omega
                      have hget : vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32 =
                          vs0.arena[cref.toNat + i.toNat + 3]'hidx_len2 := by
                        rw [heq_idx, List.getElem?_eq_getElem hidx_len2, Option.getD_some]
                      have hv_ne1 :
                          vs0.values[(vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat]?.getD
                            0#8 ≠ 1#8 := by
                        rw [hget, List.getElem?_eq_getElem hlit_elem, Option.getD_some]
                        have hv_dom := hcw0.vals_domain _ hlit_lt
                        rw [hget, List.getElem?_eq_getElem hlit_elem, Option.getD_some] at hv_dom
                        rcases viv_bv8_ne_one_of_not_sext32_sgt0 hv_dom (by simp [hc_n1]) with
                          hv0 | hv0 <;> simp [hv0]
                      have hk_lt_232 : k.toNat < 2 ^ 32 := k.isLt
                      have hk_le_i : k.toNat ≤ i.toNat :=
                        hk_len ▸ vivSimpKept_length_le vs0.arena vs0.values cref.toNat i.toNat
                      have hk_bound : k.toNat + 1 < 2 ^ 32 := by
                        have := hcb.2.2.1; unfold dimacsBound at *; omega
                      refine wp_join_group (ts := [i32]) (fun (k', ()) m1 =>
                        m1 = m ∧ k'.toNat =
                          (vivSimpKept vs0.arena vs0.values cref.toNat (i.toNat + 1)).length)
                        ?_ ?_
                      · intro _ (k', ()) m1 ⟨hm1, hk'⟩
                        cases hm1
                        rw [Blocks.get_here]; dsimp only
                        have hi1_eq : (i + 1).toNat = i.toNat + 1 :=
                          viv_bv32_succ_toNat i (by omega)
                        have hi1_le : (i + 1).toNat ≤ old_sz := by
                          rw [hi1_eq]; exact hi_lt
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              change old_sz - (i + 1).toNat < old_sz - i.toNat
                              rw [hi1_eq]; omega
                          · ftactic =>
                              refine ⟨rfl, hi1_le, ?_, fun j hj => ?_⟩
                              · rw [hi1_eq]; exact hk'
                              · rw [hi1_eq] at hj
                                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with
                                  hj_lt | rfl
                                · exact hne1 j hj_lt
                                · exact hv_ne1
                      · intro Js hJs
                        dsimp only
                        have hsucc := vivSimpKept_succ vs0.arena vs0.values cref.toNat i.toNat
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hsext : BitVec.signExtend 32
                                  (vs0.values[(vs0.arena[cref.toNat + i.toNat + 3]'
                                    hidx_len2).toNat]'hlit_elem) = 0#32 := by assumption
                              have hv0 : vs0.values[(vs0.arena[cref.toNat + 3 + i.toNat]?.getD
                                  0#32).toNat]?.getD 0#8 = 0#8 := by
                                rw [hget, List.getElem?_eq_getElem hlit_elem, Option.getD_some]
                                exact viv_bv8_eq_zero_of_sext32 hsext
                              rw [ite_eq_left_of_eq_true _ _ (eq_true hv0)] at hsucc
                              refine ⟨rfl, ?_⟩
                              rw [hsucc, List.length_append, List.length_singleton, ← hk_len]
                              exact viv_bv32_succ_toNat k hk_bound
                          · ftactic =>
                              have hnsext : BitVec.signExtend 32
                                  (vs0.values[(vs0.arena[cref.toNat + i.toNat + 3]'(
                                    by omega)).toNat]'hlit_elem) ≠ 0#32 := by assumption
                              have hv0 : vs0.values[(vs0.arena[cref.toNat + 3 + i.toNat]?.getD
                                  0#32).toNat]?.getD 0#8 ≠ 0#8 := by
                                rw [hget, List.getElem?_eq_getElem hlit_elem, Option.getD_some]
                                intro he0; simp [he0] at hnsext
                              rw [ite_eq_right_of_eq_false _ _ (eq_false hv0)] at hsucc
                              exact ⟨rfl, hsucc ▸ hk_len⟩
            · ftactic =>
                exact hQ 0#64 h0 vs0 m rfl hb0 hlen0 hcw0 hnd0 hl0 hdm0
                  rfl rfl rfl rfl rfl rfl rfl (fun _ => hoom0) id rfl
                  (fun _ _ => rfl) (Or.inl rfl)
                  (fun h20 => False.elim (by cases h20)) (fun _ => ⟨href0, hgarb0⟩)
                  (viv_simplify_merge_of_carved hm0c)
            · ftactic =>
                have hi_nlt : ¬ i.toNat < vs0.arena[cref.toNat + 2].toNat := by assumption
                have hk_ne : k ≠ vs0.arena[cref.toNat + 2] := by assumption
                have h2_eq : vs0.arena[cref.toNat + 2] = BitVec.ofNat 32 old_sz := by
                  have h := hcb.2.2.2.1
                  rwa [List.getElem?_eq_getElem hcref2_lt, Option.getD_some] at h
                have hold_lt32 : old_sz < 2 ^ 32 := by
                  have := hcb.2.2.1; unfold dimacsBound at *; omega
                have hi_eq : i.toNat = old_sz := by
                  rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hi_nlt
                  omega
                have hkept_lt : (vivSimpKept vs0.arena vs0.values cref.toNat old_sz).length <
                    old_sz := by
                  have hle : (vivSimpKept vs0.arena vs0.values cref.toNat old_sz).length ≤ old_sz :=
                    vivSimpKept_length_le vs0.arena vs0.values cref.toNat old_sz
                  have hne_n : k.toNat ≠ old_sz := by
                    intro heq
                    apply hk_ne
                    rw [h2_eq]
                    apply BitVec.eq_of_toNat_eq
                    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32]
                  rw [← hi_eq, ← hk_len]
                  have hk_le_i : k.toNat ≤ i.toNat :=
                    hk_len ▸ vivSimpKept_length_le vs0.arena vs0.values cref.toNat i.toNat
                  omega
                have hne1_all : ∀ j < old_sz,
                    vs0.values[(vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8 :=
                  hi_eq ▸ hne1
                have hcref4_lt : cref.toNat + 4 < vs0.arena.length := by
                  have := hcb.1; have := hcb.2.1; omega
                have hcref_bd : cref.toNat + 4 < 2 * dimacsBound := by
                  have := hcb.1; have := hcb.2.1; have := hb0.arena_len_le
                  have := hb0.arena_cap_lt; unfold dimacsBound at *; omega
                refine viv_unwatch_two_wp hUnwatch hb0 hlen0 hcw0.arena hcw0.watches
                  hdm0 hoom0 href0 hgarb0 (by omega) hcref4_lt hcref_bd hm0c ?_
                clear hm0c
                intro wus2 wv2 ws2 m2 hcfg2 hb2 hlen2 hmw2 hdw_abs2 hm2
                let h2 := h0.set_wusable wus2
                let vs2 := { vs0 with watch_vec := wv2, watch_stk := ws2 }
                have hcw2 : CoreWitnessInv F0 F_cur h2 vs2 :=
                  Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h2) (vs' := vs2)
                    hcw0 hl0 rfl hl0 rfl (fun hinc => hcw0.inconsistent_sound hinc)
                    rfl rfl rfl rfl rfl rfl hcw0.arena hmw2 hcw0.srch_ok
                have hm2c := viv_simplify_carve_mem hm2
                change (Eq (h2.At hp) ⋆ array (t := i32) h2.arena vs2.arena ⋆
                  array (t := i8) h2.values vs2.values ⋆
                  ArrSet h2 vivSimpRemArrs vs2 ⋆ R) m2 at hm2c
                clear hm2
                let kept := fun k => vivSimpKept vs0.arena vs0.values cref.toNat k
                refine wp_loop_inv (ts := [i32, i32])
                  (fun (i2, nsz, ()) mL => ∃ arL : List (BitVec 32),
                    i2.toNat ≤ old_sz ∧
                    nsz.toNat = (kept i2.toNat).length ∧
                    arL.length = vs2.arena.length ∧
                    (∀ j < nsz.toNat, arL[cref.toNat + 3 + j]? = (kept i2.toNat)[j]?) ∧
                    (∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ q →
                      arL[q]? = vs2.arena[q]?) ∧
                    (Eq (h2.At hp) ⋆ array (t := i32) h2.arena arL ⋆
                      array (t := i8) h2.values vs2.values ⋆ ArrSet h2 vivSimpRemArrs vs2 ⋆ R) mL)
                  (fun (i2, _, ()) _ => old_sz - i2.toNat)
                  (fun J2 hJ2 => by
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨vs2.arena, Nat.zero_le _, rfl, rfl,
                          fun _ hj => by simp at hj, fun _ _ => rfl, hm2c⟩)
                  (fun J2 (i2, nsz, ()) mL ⟨arL, hi2_le, hnsz_len, harL_len, hin, hout, hmL⟩
                      hRec2 => by
                    rw [Blocks.get_here]; dsimp only
                    have harL_len0 : arL.length = vs0.arena.length := harL_len
                    have hval2_len : vs2.values.length = vs0.values.length := rfl
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hc_i2 : i2.toNat < vs0.arena[cref.toNat + 2].toNat := by assumption
                          have hi2_lt : i2.toNat < old_sz := by
                            rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hc_i2
                            exact hc_i2
                          have har_i2_len : cref.toNat + i2.toNat + 3 < arL.length := by
                            have := hcb.1; omega
                          exact viv_simplify_loop2_step_wp (h2 := h2) (vs2 := vs2) (R := R)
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
                          have hi2_nlt : ¬ i2.toNat < vs0.arena[cref.toNat + 2].toNat := by
                            assumption
                          have hnsz0 : nsz = 0#32 := by
                            first | assumption | exact Classical.not_not.mp (by assumption)
                          rename_i m' hm'
                          have hi2_eq : i2.toNat = old_sz := by
                            rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hi2_nlt
                            omega
                          have hkp := vivSimpKept_props hcw0 hnd0 hl0 hal_len0 href0 hgarb0 hne1_all
                          have hnil : vivSimpKept vs0.arena vs0.values cref.toNat old_sz = [] := by
                            apply List.eq_nil_of_length_eq_zero
                            rw [← hi2_eq, ← hnsz_len, hnsz0]; rfl
                          have hout0 : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + 0 ≤ q →
                              arL[q]? = vs2.arena[q]? := by
                            intro q hq; exact hout q (by simpa [hnsz0] using hq)
                          have hvs_rem : ArrSet h2 vivSimpRemArrs vs2 =
                              ArrSet (h2.set_inconsistent 1#64) vivSimpRemArrs
                                { vs2 with arena := arL } := by
                            rw [ArrSet.congr_hdr (h := h2) (h' := h2.set_inconsistent 1#64) rfl]
                            refine ArrSet.congr_vals fun a ha => ?_
                            have hne : a ≠ .arena := fun h => by
                              subst h; simp [vivSimpRemArrs] at ha
                            cases a <;> first | exact False.elim (hne rfl) | rfl
                          have hm_fin : (Eq ((h2.set_inconsistent 1#64).At hp) ⋆
                              ArrSet (h2.set_inconsistent 1#64) vivSimplifyArrs
                                { vs2 with arena := arL } ⋆ R) m' := by
                            apply viv_simplify_merge_of_carved
                            rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm'
                            rw [← hvs_rem]; exact hm'
                          exact viv_simplify_nsz0_post (h0 := h0) (vs0 := vs0)
                            hb2 hlen2 hcw2 hnd0 hcfg2 hl0 hdm0 rfl rfl rfl rfl rfl rfl rfl
                            hoom0 (fun hdw0 => (hdw_abs2 hdw0).1) rfl
                            (fun _ ha => viv_arrVals_set_watches_ne vs0 wv2 ws2 ha)
                            harL_len hout0 (hkp.2.2.2.2 hnil) hQ hm_fin
                      · ftactic =>
                          have hi2_nlt : ¬ i2.toNat < vs0.arena[cref.toNat + 2].toNat := by
                            assumption
                          have hnsz0 : nsz ≠ 0#32 := by assumption
                          have hnsz1 : nsz = 1#32 := by
                            first | assumption | exact Classical.not_not.mp (by assumption)
                          rename_i m_ar pk pk_h hpk_len hm_ar m' hm'
                          have hi2_eq : i2.toNat = old_sz := by
                            rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hi2_nlt
                            omega
                          have hkp := vivSimpKept_props hcw0 hnd0 hl0 hal_len0 href0 hgarb0 hne1_all
                          rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm'
                          exact viv_simplify_nsz1_prep_wp hUnit (h0 := h0) (h2 := h2)
                            (vs0 := vs0) (vs2 := vs2) (hdr0 := vs0.arena[cref.toNat]'hcref_lt)
                            (old_sz_bv := vs0.arena[cref.toNat + 2]'hcref2_lt)
                            (old_sz := old_sz) hb2 hlen2 hcw2 hnd0 hcfg2 hl0 hdm0
                            rfl rfl rfl rfl rfl rfl rfl hoom0 (fun hdw0 => (hdw_abs2 hdw0).1) rfl
                            (fun _ ha => viv_arrVals_set_watches_ne vs0 wv2 ws2 ha)
                            href0 hcref_lt rfl
                            (by have := hcb.1; omega)
                            (by have := hcb.1; have := hb0.arena_len_le; have := hb0.arena_cap_lt
                                unfold dimacsBound at *; omega)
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
                          exact viv_simplify_nsz2_prep_wp hBin (h0 := h0) (h2 := h2)
                            (vs0 := vs0) (vs2 := vs2) (hdr0 := vs0.arena[cref.toNat]'hcref_lt)
                            (old_sz_bv := vs0.arena[cref.toNat + 2]'hcref2_lt)
                            (old_sz := old_sz) hb2 hlen2 hcw2 hnd0 hcfg2 hl0 hdm0
                            rfl rfl rfl rfl rfl rfl rfl
                            (fun hdw0 => (hdw_abs2 hdw0).1) (fun hdw0 => (hdw_abs2 hdw0).2) rfl
                            (fun _ ha => viv_arrVals_set_watches_ne vs0 wv2 ws2 ha)
                            href0 hcref_lt rfl harL_len harL3 harL4 rfl rfl
                            (by rw [← hi2_eq]; exact hin 0 (by rw [hnsz2]; decide))
                            (by rw [← hi2_eq]; exact hin 1 (by rw [hnsz2]; decide))
                            (fun q hq => hout q (by
                              rcases hq with h | h; exact Or.inl h
                              rw [hnsz2]; exact Or.inr h))
                            (by rw [← hi2_eq, ← hnsz_len, hnsz2]; rfl)
                            hkp.2.2.2.1 hkp.1 rfl hQ hmL
                      · ftactic =>
                          have hi2_nlt : ¬ i2.toNat < vs0.arena[cref.toNat + 2].toNat := by
                            assumption
                          have hnsz0 : nsz ≠ 0#32 := by assumption
                          have hnsz1 : nsz ≠ 1#32 := by assumption
                          have hnsz2 : nsz ≠ 2#32 := by assumption
                          rename_i m1_old pk1 pk1_h hpk1_len hm1 m' pk2 pk2_h hpk2_len hm'
                          have hi2_eq : i2.toNat = old_sz := by
                            rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hi2_nlt
                            omega
                          have hold32 : (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat = old_sz := by
                            rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32]
                          have hne0 : nsz.toNat ≠ 0 := fun h => hnsz0 (BitVec.eq_of_toNat_eq h)
                          have hne1_n : nsz.toNat ≠ 1 := fun h => hnsz1 (BitVec.eq_of_toNat_eq h)
                          have hne2 : nsz.toNat ≠ 2 := fun h => hnsz2 (BitVec.eq_of_toNat_eq h)
                          have hnsz3 : 3 ≤ nsz.toNat := by omega
                          have hnsz_lt : nsz.toNat < old_sz := by
                            rw [hnsz_len, hi2_eq]; exact hkept_lt
                          have hkp := vivSimpKept_props hcw0 hnd0 hl0 hal_len0 href0 hgarb0 hne1_all
                          have hlen_pk2 : pk2.length = vs2.arena.length := by
                            rw [pk2_h, List.length_set, pk1_h, List.length_set, harL_len]
                          have har_in_eq : pk2 =
                              (arL.set (cref.toNat + 2) nsz).set (cref.toNat + 1) 2#32 := by
                            rw [pk2_h, pk1_h]
                          rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm'
                          exact viv_simplify_shrink_wp hPush (h0 := h0) (h2 := h2)
                            (vs0 := vs0) (vs2 := vs2) (hdr0 := vs0.arena[cref.toNat]'hcref_lt)
                            (old_sz_bv := vs0.arena[cref.toNat + 2]'hcref2_lt)
                            (arL := arL) hb2 hlen2 hcw2 hnd0 hcfg2 hl0 hdm0 rfl rfl rfl rfl
                            rfl rfl rfl hoom0
                            (fun hdw0 => (hdw_abs2 hdw0).1) (fun hdw0 => (hdw_abs2 hdw0).2) rfl
                            (fun _ ha => viv_arrVals_set_watches_ne vs0 wv2 ws2 ha)
                            href0 hgarb0 (by intro heq; apply hcb.2.2.2.2.2.1; rw [heq]; rfl)
                            hcref_lt hcref2_lt
                            (by unfold arenaHdr
                                rw [List.getElem?_eq_getElem hcref_lt, Option.getD_some])
                            rfl
                            (by rw [hold32]; exact hcb.1)
                            hal_len0
                            (by rw [hold32]; have := hcb.1; have := hb0.arena_len_le
                                have := hb0.arena_cap_lt; unfold dimacsBound at *; omega)
                            hnsz3
                            (by rw [hold32]; exact hnsz_lt)
                            hlen_pk2 har_in_eq harL_len
                            (fun j hj => by rw [hold32, ← hi2_eq]; exact hin j hj)
                            hout
                            (by rw [hold32, ← hi2_eq, ← hnsz_len])
                            (by rw [hold32]; exact hkp.2.2.2.1)
                            (by rw [hold32]; exact hkp.1)
                            (by rw [hold32]; exact hkp.2.1)
                            rfl hQ hm'))

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
