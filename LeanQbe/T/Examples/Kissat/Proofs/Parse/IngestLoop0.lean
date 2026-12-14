/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_parse_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.IngestHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.IngestLoops
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Examples.Kissat.Src.Parse
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Loop 0 WP Lemma for `kissat_parse_clause` (`Proofs.Parse.IngestLoop0`)

Proves `ingest_loop0_mark_wp` and `ingest_loop0_wp` (the outer literal-reading, tumble-mapping,
and mark/dedup loop of `Src.Parse.kissat_parse_clause_body`) cleanly in canonical FrameCalc.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Parse

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Parse
open LeanQbe.T.FC.Ext LeanQbe.T.Examples.Kissat.Src.Parse

c0_subexpr! ingestLoop0Sub from kissat_parse_clause_body at [to_group, entry]
c0_subexpr! ingestLoop0MarkSub from ingestLoop0Sub at [body 0, to_jnz, jnzT, to_jnz 3, jnzF]

private theorem mergeArrVals_loop0_eq {vs' vs0 : ArrVals}
    (hoth : ∀ a, a ∉ loop0Arrs → vs'.get a = vs0.get a) :
    mergeArrVals loop0Arrs vs' vs0 = vs' := by
  apply ArrVals.ext
  intro a
  simp only [mergeArrVals, ArrVals.get_ofFn]
  split
  · rfl
  · rename_i hna
    exact (hoth a hna).symm

private theorem mergeArrVals_loop0_preserves {vs0 vs vs' : ArrVals}
    (hoth : ∀ a, a ∉ loop0Arrs → vs.get a = vs0.get a)
    (hvs' : ∀ a, a ∉ loop0Arrs → vs'.get a = vs.get a) :
    ∀ a, a ∉ loop0Arrs → vs'.get a = vs0.get a :=
  fun a ha => (hvs' a ha).trans (hoth a ha)

/-- Combined tumble-and-mark step inside Loop 0 (`Js_2` block + entry in `loop0`). -/
public theorem ingest_loop0_mark_wp
    {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {Js_1 : Tup Cont [[i32, Ty.bool]]}
    {Js_out : Tup Cont [[i32, Ty.bool, Ty.bool]]}
    {hp tmpPtr markPtr valsPtr frameDecPtr : BitVec 64}
    {cnt : BitVec 32} {taut tumFlag : Bool} {e_lit e_var : BitVec 32}
    {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {acc : List Nat} {l : Nat}
    {Rest : Mem 64 → Prop}
    (htmp : tmpPtr = h0.tmp_lits)
    (hmark : markPtr = h0.mark)
    (hvals : valsPtr = h0.values)
    (hfd : frameDecPtr = h0.frame_dec)
    (htum : tumFlag = decide (h0.d.mv.toNat < h0.extend_cap.toNat))
    (helit : e_lit = BitVec.setWidth 32 (BitVec.ofNat 64 l))
    (hevar : e_var = e_lit >>> 1)
    (hl_lt : l < 2 * h0.d.mv.toNat)
    (hcs : IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h vs)
    (hcfg : h0.CfgEq h)
    (hptrs : h.values = h0.values ∧ h.frame_dec = h0.frame_dec ∧ h.watch_vec = h0.watch_vec ∧
      h.mark = h0.mark ∧ h.tmp_lits = h0.tmp_lits)
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h0.values vs.values ⋆
      array (t := i32) h0.frame_dec vs.frame_dec ⋆
      array (t := i32) h0.watch_vec vs.watch_vec ⋆ array (t := i8) h0.mark vs.mark ⋆
      array (t := i32) h0.tmp_lits vs.tmp_lits ⋆ Rest) m)
    (hJs1 : ∀ (h' : FullHdr) (vs' : ArrVals) (cnt' : BitVec 32) (taut' : Bool) (m' : Mem 64),
      IngestClauseState accCnf F_cur h0 vs0 (l :: acc) cnt' taut' h' vs' →
      h0.CfgEq h' →
      (h'.d = h.d ∧ h'.values = h0.values ∧ h'.frame_dec = h0.frame_dec ∧
        h'.watch_vec = h0.watch_vec ∧ h'.mark = h0.mark ∧ h'.tmp_lits = h0.tmp_lits) →
      (∀ a, a ∉ loop0Arrs → vs'.get a = vs.get a) →
      (Eq (h'.At hp) ⋆ array (t := i8) h0.values vs'.values ⋆
        array (t := i32) h0.frame_dec vs'.frame_dec ⋆
        array (t := i32) h0.watch_vec vs'.watch_vec ⋆ array (t := i8) h0.mark vs'.mark ⋆
        array (t := i32) h0.tmp_lits vs'.tmp_lits ⋆ Rest) m' →
      Js_1.fst (cnt', taut', ()) m') :
    wp Γ Q X (ingestLoop0MarkSub hp tmpPtr markPtr valsPtr frameDecPtr tumFlag Js_out Js_1
      cnt taut e_lit e_var) m := by
  subst htmp hmark
  refine wp_join_state
    (α := FullHdr × ArrVals × BitVec 32 × BitVec 32)
    (fun ⟨_, _, ilit, ivar⟩ => (false, ilit, ivar, ()))
    (fun ⟨h', vs', ilit, ivar⟩ m' =>
      IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h' vs' ∧
      h0.CfgEq h' ∧
      (h'.d = h.d ∧ h'.values = h0.values ∧ h'.frame_dec = h0.frame_dec ∧
        h'.watch_vec = h0.watch_vec ∧ h'.mark = h0.mark ∧ h'.tmp_lits = h0.tmp_lits) ∧
      vs'.mark = vs.mark ∧ vs'.tmp_lits = vs.tmp_lits ∧
      (∀ a, a ∉ loop0Arrs → vs'.get a = vs.get a) ∧
      (decide (h0.d.mv.toNat < h0.extend_cap.toNat) = true →
        vs'.frame_dec[l / 2]?.getD 4294967295#32 ≠ 4294967295#32) ∧
      ilit.toNat = tumbleLit (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs'.frame_dec l ∧
      ivar.toNat = ilit.toNat / 2 ∧
      (Eq (h'.At hp) ⋆ array (t := i8) h0.values vs'.values ⋆
        array (t := i32) h0.frame_dec vs'.frame_dec ⋆
        array (t := i32) h0.watch_vec vs'.watch_vec ⋆ array (t := i8) h0.mark vs'.mark ⋆
        array (t := i32) h0.tmp_lits vs'.tmp_lits ⋆ Rest) m')
    ?_ ?_
  · intro J ⟨h', vs', ilit, ivar⟩ m' hInv
    rcases hInv with ⟨hcs', hcfg', hptrs', hvsm, hvst, hoth', hfd_ne, hilit, hivar, hm'⟩
    have hbounds' := hcs'.bounds
    have hlens' := hcs'.lens
    have hmv_eq' : h'.d.mv = h0.d.mv := hcs'.hd_mv
    have hmv_lt_dim : h0.d.mv.toNat < Ref.dimacsBound := hmv_eq' ▸ hbounds'.mv_lt
    have hdim_eq : Ref.dimacsBound = 2 ^ 28 := rfl
    have hmv_max : h0.d.mv.toNat ≤ h'.max_vars.toNat := hmv_eq' ▸ hbounds'.mv_le_max
    have hmrk_len : vs'.mark.length = h'.max_vars.toNat := hlens' .mark (by decide)
    have htmp_len : vs'.tmp_lits.length = h'.max_vars.toNat := hlens' .tmp_lits (by decide)
    have hilit_lt : ilit.toNat < 2 * h0.d.mv.toNat := by
      rw [hilit]
      exact tumbleLit_lt hcs'.htm hl_lt hfd_ne
    have hivar_lt : ivar.toNat < h0.d.mv.toNat := by rw [hivar]; omega
    have hivar_64_lt : (BitVec.setWidth 64 ivar).toNat < vs'.mark.length := by
      rw [hmrk_len]; simp [BitVec.toNat_setWidth]; omega
    have hmrk_get' : vs'.mark[ivar.toNat] = vs'.mark[ivar.toNat]?.getD 0#8 := by
      have hget := List.getElem?_eq_getElem (l := vs'.mark) (i := ivar.toNat)
        (by rw [hmrk_len]; omega)
      rw [← Option.getD_some (a := vs'.mark[ivar.toNat]) (b := 0#8), ← hget]
    sym =>
      fsteps
      · ftactic => {
          exfalso
          have hc_z : BitVec.setWidth 32 vs'.mark[ivar.toNat] = BitVec.ofNat 32 0 := by assumption
          have hc_le : h'.d.mv.toNat ≤ cnt.toNat % 2 ^ 64 := by assumption
          have hmrk_z : vs'.mark[ivar.toNat]?.getD 0#8 = 0#8 := by
            rw [← hmrk_get']
            exact (ing_bv8_zext32_eq_iff _ _).mp hc_z
          have ⟨hcnt_lt, _⟩ :=
            ingest_cs_mark_new hcs' hl_lt hfd_ne hilit hivar hmrk_z
          grind
        }
      · ftactic => {
          have hc_z : BitVec.setWidth 32 vs'.mark[ivar.toNat] = BitVec.ofNat 32 0 := by assumption
          rename_i m1 mrk1 hmrk1 _ hm1 m2 tmp1 htmp1 _ hm2
          have hmrk_z : vs'.mark[ivar.toNat]?.getD 0#8 = 0#8 := by
            rw [← hmrk_get']
            exact (ing_bv8_zext32_eq_iff _ _).mp hc_z
          have hnew := ingest_cs_mark_new hcs' hl_lt hfd_ne hilit hivar hmrk_z
          have hcs'' := hnew.2
          have hmrk_eq : mrk1 = vs'.mark.set ivar.toNat
              (BitVec.setWidth 8 ((ilit &&& 1#32) + 1#32)) := hmrk1
          have hoth'' : ∀ a, a ∉ loop0Arrs →
              ({ vs' with
                mark := vs'.mark.set ivar.toNat
                  (BitVec.setWidth 8 ((ilit &&& 1#32) + 1#32)),
                tmp_lits := vs'.tmp_lits.set cnt.toNat ilit } : ArrVals).get a =
              vs.get a := by
            intro a ha
            have hnm : a ≠ .mark := fun h => ha (by simp [loop0Arrs, h])
            have hnt : a ≠ .tmp_lits := fun h => ha (by simp [loop0Arrs, h])
            have hget_eq : ({ vs' with
                mark := vs'.mark.set ivar.toNat
                  (BitVec.setWidth 8 ((ilit &&& 1#32) + 1#32)),
                tmp_lits := vs'.tmp_lits.set cnt.toNat ilit } : ArrVals).get a =
                vs'.get a := by
              cases a <;> simp only [arrset_simp] <;> first | rfl | exact absurd rfl hnm |
                exact absurd rfl hnt
            exact hget_eq.trans (hoth' a ha)
          refine hJs1 h' _ (cnt + 1#32) taut m2 hcs'' hcfg' hptrs' hoth'' ?_
          rw [hmrk_eq, htmp1] at hm2
          dsimp only
          framecalc
        }
      · ftactic => {
          have hc_nz : ¬ BitVec.setWidth 32 vs'.mark[ivar.toNat] = BitVec.ofNat 32 0 := by
            assumption
          have hc_sm : ¬ BitVec.setWidth 32 vs'.mark[ivar.toNat] =
              BitVec.setWidth 32 (BitVec.setWidth 8 ((ilit &&& 1#32) + 1#32)) := by assumption
          have hmrk_nz : vs'.mark[ivar.toNat]?.getD 0#8 ≠ 0#8 := by
            intro heq; apply hc_nz; rw [hmrk_get', heq]; rfl
          have hne_sm : vs'.mark[ivar.toNat]?.getD 0#8 ≠
              BitVec.setWidth 8 ((ilit &&& 1#32) + 1#32) := by
            intro heq; apply hc_sm; rw [hmrk_get', heq]
          have hcs'' := ingest_cs_mark_dup hcs' hl_lt hfd_ne hilit hivar hmrk_nz (taut' := true)
            (by simp [hne_sm])
          exact hJs1 h' vs' cnt true m' hcs'' hcfg' hptrs' hoth' hm'
        }
      · ftactic => {
          have hc_nz : ¬ BitVec.setWidth 32 vs'.mark[ivar.toNat] = BitVec.ofNat 32 0 := by
            assumption
          have hc_sm : BitVec.setWidth 32 vs'.mark[ivar.toNat] =
              BitVec.setWidth 32 (BitVec.setWidth 8 ((ilit &&& 1#32) + 1#32)) := by assumption
          have hmrk_nz : vs'.mark[ivar.toNat]?.getD 0#8 ≠ 0#8 := by
            intro heq; apply hc_nz; rw [hmrk_get', heq]; rfl
          have heq_sm : vs'.mark[ivar.toNat]?.getD 0#8 =
              BitVec.setWidth 8 ((ilit &&& 1#32) + 1#32) := by
            rw [← hmrk_get']
            exact (ing_bv8_zext32_eq_iff _ _).mp hc_sm
          have hcs'' := ingest_cs_mark_dup hcs' hl_lt hfd_ne hilit hivar hmrk_nz (taut' := taut)
            (by simp [heq_sm])
          exact hJs1 h' vs' cnt taut m' hcs'' hcfg' hptrs' hoth' hm'
        }
  · intro J hJ
    refine ingest_loop0_tumble_wp
      (Rest := array (t := i8) h0.mark vs.mark ⋆ array (t := i32) h0.tmp_lits vs.tmp_lits ⋆ Rest)
      hvals hfd htum helit hevar hl_lt hcs hcfg ⟨hptrs.1, hptrs.2.1, hptrs.2.2.1⟩
      (by framecalc) ?_
    intro h' vs' ilit ivar m' hcs' hcfg' hptrs_t hvsm hvst hoth' hfd_ne hilit hivar hm'
    have hptrs' : h'.d = h.d ∧ h'.values = h0.values ∧ h'.frame_dec = h0.frame_dec ∧
        h'.watch_vec = h0.watch_vec ∧ h'.mark = h0.mark ∧ h'.tmp_lits = h0.tmp_lits :=
      ⟨hptrs_t.1, hptrs_t.2.1, hptrs_t.2.2.1, hptrs_t.2.2.2.1,
       hptrs_t.2.2.2.2.1.trans hptrs.2.2.2.1, hptrs_t.2.2.2.2.2.trans hptrs.2.2.2.2⟩
    refine hJ ⟨h', vs', ilit, ivar⟩ m'
      ⟨hcs', hcfg', hptrs', hvsm, hvst, hoth', hfd_ne, hilit, hivar, ?_⟩
    framecalc

private theorem arrSet_loop0_to_arrays {h h0 : FullHdr} {vs : ArrVals}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hptrs : h.values = h0.values ∧ h.frame_dec = h0.frame_dec ∧
      h.watch_vec = h0.watch_vec ∧ h.mark = h0.mark ∧ h.tmp_lits = h0.tmp_lits)
    (hm : (ArrSet h loop0Arrs vs ⋆ Rest) m) :
    (array (t := i8) h0.values vs.values ⋆ array (t := i32) h0.frame_dec vs.frame_dec ⋆
      array (t := i32) h0.watch_vec vs.watch_vec ⋆ array (t := i8) h0.mark vs.mark ⋆
      array (t := i32) h0.tmp_lits vs.tmp_lits ⋆ Rest) m := by
  rcases hptrs with ⟨hv, hfd, hwv, hmk, htl⟩
  simp only [ArrSet, loop0Arrs, List.map_cons, List.map_nil, ArrSet.sepL, arrset_simp] at hm
  rw [hv, hfd, hwv, hmk, htl] at hm
  framecalc

private theorem arrSet_loop0_of_arrays {h h0 : FullHdr} {vs : ArrVals}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hptrs : h.values = h0.values ∧ h.frame_dec = h0.frame_dec ∧
      h.watch_vec = h0.watch_vec ∧ h.mark = h0.mark ∧ h.tmp_lits = h0.tmp_lits)
    (hm : (array (t := i8) h0.values vs.values ⋆ array (t := i32) h0.frame_dec vs.frame_dec ⋆
      array (t := i32) h0.watch_vec vs.watch_vec ⋆ array (t := i8) h0.mark vs.mark ⋆
      array (t := i32) h0.tmp_lits vs.tmp_lits ⋆ Rest) m) :
    (ArrSet h loop0Arrs vs ⋆ Rest) m := by
  rcases hptrs with ⟨hv, hfd, hwv, hmk, htl⟩
  simp only [ArrSet, loop0Arrs, List.map_cons, List.map_nil, ArrSet.sepL, arrset_simp]
  rw [hv, hfd, hwv, hmk, htl]
  framecalc

private structure Loop0State (accCnf : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (cnf_ptr : BitVec 64) (cnfBytes : List UInt8)
    (i0 : Nat) where
  i : Nat
  acc : List Nat
  cnt : BitVec 32
  taut : Bool
  h : FullHdr
  vs : ArrVals
  hri : IngestReadInv accCnf F_cur h0 vs0 cnf_ptr cnfBytes i0 acc cnt taut i h vs
  hcfg : h0.CfgEq h
  hptrs : h.values = h0.values ∧ h.frame_dec = h0.frame_dec ∧
    h.watch_vec = h0.watch_vec ∧ h.mark = h0.mark ∧ h.tmp_lits = h0.tmp_lits
  hoth : ∀ a, a ∉ loop0Arrs → vs.get a = vs0.get a

private theorem parseClauseAux_err {k mv : Nat} {acc : List (Literal Nat)} {bs : List UInt8}
    (hnl : Dimacs.nextLitPure mv bs = .err) :
    parseClauseAux (k + 1) mv acc bs = none := by
  dsimp only [parseClauseAux]
  rw [Dimacs.parseClauseAux.eq_2,
    show Dimacs.skipWsComments = skipWsComments from rfl,
    show Dimacs.parseNat = parseNat from rfl]
  unfold Dimacs.nextLitPure at hnl
  split <;> rename_i hskip
  · rfl
  · simp only [hskip, beq_self_eq_true, ↓reduceIte] at hnl
    rcases hp : parseNat _ with _ | ⟨v, rest'⟩
    · rfl
    · simp only [hp] at hnl ⊢
      by_cases hcond : decide (1 ≤ v) && decide (v ≤ mv)
      · simp [hcond] at hnl
      · simp [hcond]
  · rename_i b _ hne
    have hbf : (b == 45) = false := beq_false_of_ne hne
    simp only [hskip, hbf, Bool.false_eq_true, ↓reduceIte] at hnl
    rcases hp : parseNat (b :: _) with _ | ⟨_ | v, rest'⟩
    · rfl
    · simp only [hp] at hnl
      simp at hnl
    · simp only [hp] at hnl ⊢
      by_cases hcond : v + 1 ≤ mv
      · have hv1 : decide (1 ≤ v + 1) = true := decide_eq_true (by omega)
        simp [hcond] at hnl
      · simp [hcond]

private theorem loop0_repack_nl {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {h0 st_h : FullHdr} {st_vs vs0 : ArrVals} {R : Mem 64 → Prop} {d' : KissatDimacs}
    {m_nl : Mem 64}
    (hm_nl : (bytes cnf_ptr cnfBytes ⋆ Eq (d'.At hp) ⋆
      (bytes (hp + 32#64) (List.drop 32 st_h.toBytes) ⋆
        array (t := i8) h0.values st_vs.values ⋆ array (t := i32) h0.frame_dec st_vs.frame_dec ⋆
        array (t := i32) h0.watch_vec st_vs.watch_vec ⋆ array (t := i8) h0.mark st_vs.mark ⋆
        array (t := i32) h0.tmp_lits st_vs.tmp_lits ⋆
        ArrSet h0 (List.filter (fun x => decide ¬x ∈ loop0Arrs) parseClauseArrs) vs0 ⋆ R)) m_nl) :
    (bytes cnf_ptr cnfBytes ⋆ Eq ((st_h.set_d d').At hp) ⋆
      array (t := i8) h0.values st_vs.values ⋆ array (t := i32) h0.frame_dec st_vs.frame_dec ⋆
      array (t := i32) h0.watch_vec st_vs.watch_vec ⋆ array (t := i8) h0.mark st_vs.mark ⋆
      array (t := i32) h0.tmp_lits st_vs.tmp_lits ⋆
      ArrSet h0 (List.filter (fun x => decide ¬x ∈ loop0Arrs) parseClauseArrs) vs0 ⋆
      R) m_nl := by
  have hsep := fullHdr_set_d_sep st_h d' hp
  rw [← hsep]
  framecalc

private theorem loop0_merge_out {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {h0 h' : FullHdr} {vs0 st_vs : ArrVals} {R : Mem 64 → Prop} {m_nl : Mem 64}
    (hcfg : h0.CfgEq h')
    (hptrs : h'.values = h0.values ∧ h'.frame_dec = h0.frame_dec ∧ h'.watch_vec = h0.watch_vec ∧
      h'.mark = h0.mark ∧ h'.tmp_lits = h0.tmp_lits)
    (hoth : ∀ a, a ∉ loop0Arrs → st_vs.get a = vs0.get a)
    (hm : (bytes cnf_ptr cnfBytes ⋆ Eq (h'.At hp) ⋆
      array (t := i8) h0.values st_vs.values ⋆ array (t := i32) h0.frame_dec st_vs.frame_dec ⋆
      array (t := i32) h0.watch_vec st_vs.watch_vec ⋆ array (t := i8) h0.mark st_vs.mark ⋆
      array (t := i32) h0.tmp_lits st_vs.tmp_lits ⋆
      ArrSet h0 (List.filter (fun x => decide ¬x ∈ loop0Arrs) parseClauseArrs) vs0 ⋆ R) m_nl) :
    (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' st_vs ⋆ R) m_nl := by
  have hmrg := parseClauseMem_merge_sub loop0Arrs loop0Arrs_sub_parseClause loop0Arrs_nodup hp
    hcfg (vs := vs0) (vs' := st_vs) (Rest := bytes cnf_ptr cnfBytes ⋆ R) (m' := m_nl)
  have h_as := arrSet_loop0_of_arrays (h := h') (h0 := h0) (vs := st_vs) (m := m_nl)
    (Rest := Eq (h'.At hp) ⋆ ArrSet h0 (List.filter (fun x => decide ¬x ∈ loop0Arrs)
      parseClauseArrs) vs0 ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) hptrs (by framecalc)
  rw [← mergeArrVals_loop0_eq hoth]
  have hmrg' := hmrg (by framecalc)
  framecalc

private theorem loop0_err_out {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {i0 : Nat}
    {accCnf : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Js_out : Tup Cont [[i32, Ty.bool, Ty.bool]]}
    (st : Loop0State accCnf F_cur h0 vs0 cnf_ptr cnfBytes i0) {cur' val' : BitVec 64}
    {m_nl : Mem 64}
    (hnl : Dimacs.nextLitPure h0.d.mv.toNat (List.drop st.i cnfBytes) = .err)
    (hm_rep : (bytes cnf_ptr cnfBytes ⋆
      Eq ((st.h.set_d { mv := h0.d.mv, nc := st.h.d.nc, cur := cur', val := val' }).At hp) ⋆
      array (t := i8) h0.values st.vs.values ⋆ array (t := i32) h0.frame_dec st.vs.frame_dec ⋆
      array (t := i32) h0.watch_vec st.vs.watch_vec ⋆ array (t := i8) h0.mark st.vs.mark ⋆
      array (t := i32) h0.tmp_lits st.vs.tmp_lits ⋆
      ArrSet h0 (List.filter (fun x => decide ¬x ∈ loop0Arrs) parseClauseArrs) vs0 ⋆ R) m_nl)
    (hJsOut : ∀ (cnt' : BitVec 32) (taut' err : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      (err = true → ParseClauseHdrPres h0 h' ∧ ParseHdrBounds h' ∧
        ArrLensOk h' parseClauseArrs vs' ∧
        cnt'.toNat ≤ h'.d.mv.toNat ∧
        (∀ k, k < cnt'.toNat → (vs'.tmp_lits[k]?.getD 0#32).toNat / 2 < h'.d.mv.toNat) ∧
        parseClause h0.d.mv.toNat (List.drop i0 cnfBytes) = none ∧
        vs'.glue_used = vs0.glue_used ∧
        (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs' ⋆ R) m') →
      (err = false → ∃ j cl rest acc',
        IngestAfterReadInv accCnf F_cur h0 vs0 cnfBytes i0 j cl rest acc' cnt' taut' h' vs' ∧
        h'.d.cur = cnf_ptr + BitVec.ofNat 64 j ∧
        (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs' ⋆ R) m') →
      Js_out.fst (cnt', taut', err, ()) m') :
    Js_out.fst (st.cnt, st.taut, true, ()) m_nl := by
  let d' : KissatDimacs := { mv := h0.d.mv, nc := st.h.d.nc, cur := cur', val := val' }
  let h' := st.h.set_d d'
  have hcs'_0 := ingest_cs_upd_dcur st.hri.hcs cur' val'
  have hd_eq_mv :
      st.h.set_d { mv := st.h.d.mv, nc := st.h.d.nc, cur := cur', val := val' } = h' := by
    simp only [h', d', st.hri.hcs.hd_mv]
  have hcs' : IngestClauseState accCnf F_cur h0 vs0 st.acc st.cnt st.taut h' st.vs :=
    hd_eq_mv ▸ hcs'_0
  have hcnt_le : st.cnt.toNat ≤ h'.d.mv.toNat := by
    rw [hcs'.hd_mv]; exact hcs'.hcnt_le
  have htmp_div : ∀ k, k < st.cnt.toNat →
      (st.vs.tmp_lits[k]?.getD 0#32).toNat / 2 < h'.d.mv.toNat := by
    intro k hk
    have hlt := (hcs'.htmp_wf k hk).1
    have hle := ingest_cs_cur_vars_le_mv hcs'
    rw [hcs'.hd_mv]
    exact Nat.div_lt_of_lt_mul (by omega)
  have hm_out := loop0_merge_out hcs'.pres.cfg st.hptrs st.hoth hm_rep
  have hpc_none : parseClause h0.d.mv.toNat (List.drop i0 cnfBytes) = none := by
    rw [← st.hri.hpca]
    have hlen : cnfBytes.length - st.i + 1 = (cnfBytes.length - st.i) + 1 := rfl
    rw [hlen]
    exact parseClauseAux_err hnl
  exact hJsOut st.cnt st.taut true h' st.vs m_nl
    (fun _ => ⟨hcs'.pres, hcs'.bounds, hcs'.lens, hcnt_le, htmp_div, hpc_none, hcs'.hgu, hm_out⟩)
    (fun h => absurd h (by simp))

private theorem loop0_end_out {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {i0 j : Nat}
    {accCnf : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {rest : List UInt8} {Js_out : Tup Cont [[i32, Ty.bool, Ty.bool]]}
    (st : Loop0State accCnf F_cur h0 vs0 cnf_ptr cnfBytes i0) {m_nl : Mem 64}
    (hnl : Dimacs.nextLitPure h0.d.mv.toNat (List.drop st.i cnfBytes) = .endClause rest)
    (hj_gt : st.i < j) (hj_le : j ≤ cnfBytes.length) (hdrop : List.drop j cnfBytes = rest)
    (hcvb : CnfVarsLt h0.d.mv.toNat (shiftDownCnf accCnf))
    (hent : (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs0.frame_dec) (shiftDownCnf accCnf)).Entails (cnfOfClauses F_cur))
    (hm_rep : (bytes cnf_ptr cnfBytes ⋆
      Eq ((st.h.set_d {
        mv := h0.d.mv, nc := st.h.d.nc,
        cur := cnf_ptr + BitVec.ofNat 64 j, val := 0#64 }).At hp) ⋆
      array (t := i8) h0.values st.vs.values ⋆ array (t := i32) h0.frame_dec st.vs.frame_dec ⋆
      array (t := i32) h0.watch_vec st.vs.watch_vec ⋆ array (t := i8) h0.mark st.vs.mark ⋆
      array (t := i32) h0.tmp_lits st.vs.tmp_lits ⋆
      ArrSet h0 (List.filter (fun x => decide ¬x ∈ loop0Arrs) parseClauseArrs) vs0 ⋆ R) m_nl)
    (hJsOut : ∀ (cnt' : BitVec 32) (taut' err : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      (err = true → ParseClauseHdrPres h0 h' ∧ ParseHdrBounds h' ∧
        ArrLensOk h' parseClauseArrs vs' ∧
        cnt'.toNat ≤ h'.d.mv.toNat ∧
        (∀ k, k < cnt'.toNat → (vs'.tmp_lits[k]?.getD 0#32).toNat / 2 < h'.d.mv.toNat) ∧
        parseClause h0.d.mv.toNat (List.drop i0 cnfBytes) = none ∧
        vs'.glue_used = vs0.glue_used ∧
        (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs' ⋆ R) m') →
      (err = false → ∃ j cl rest acc',
        IngestAfterReadInv accCnf F_cur h0 vs0 cnfBytes i0 j cl rest acc' cnt' taut' h' vs' ∧
        h'.d.cur = cnf_ptr + BitVec.ofNat 64 j ∧
        (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs' ⋆ R) m') →
      Js_out.fst (cnt', taut', err, ()) m') :
    Js_out.fst (st.cnt, st.taut, false, ()) m_nl := by
  let d' : KissatDimacs :=
    { mv := h0.d.mv, nc := st.h.d.nc, cur := cnf_ptr + BitVec.ofNat 64 j, val := 0#64 }
  let h' := st.h.set_d d'
  have hcs'_0 := ingest_cs_upd_dcur st.hri.hcs (cnf_ptr + BitVec.ofNat 64 j) 0#64
  have hd_eq_mv : st.h.set_d {
      mv := st.h.d.mv, nc := st.h.d.nc,
      cur := cnf_ptr + BitVec.ofNat 64 j, val := 0#64 } = h' := by
    simp only [h', d', st.hri.hcs.hd_mv]
  have hcs' : IngestClauseState accCnf F_cur h0 vs0 st.acc st.cnt st.taut h' st.vs :=
    hd_eq_mv ▸ hcs'_0
  have har := ingest_after_read_unpack st.hri hnl hj_gt hj_le hdrop hcvb hent
  have har' : IngestAfterReadInv accCnf F_cur h0 vs0 cnfBytes i0 j
      (CNF.Clause.ofLiterals (List.map kissatLitToDimacsLiteral st.acc.reverse))
      rest st.acc st.cnt st.taut h' st.vs := { har with hcs := hcs' }
  have hm_out := loop0_merge_out hcs'.pres.cfg st.hptrs st.hoth hm_rep
  exact hJsOut st.cnt st.taut false h' st.vs m_nl (fun h => absurd h (by simp))
    (fun _ => ⟨j, _, rest, st.acc, har', rfl, hm_out⟩)

/-- Outer literal-reading + tumble + mark loop (`Js_1` loop in `kissat_parse_clause_body`). -/
public theorem ingest_loop0_wp
    {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {Js_out : Tup Cont [[i32, Ty.bool, Ty.bool]]}
    {hp tmpPtr markPtr valsPtr frameDecPtr cend cnf_ptr : BitVec 64}
    {tumFlag : Bool} {cnfBytes : List UInt8} {i0 : Nat} {accCnf : CNF Nat}
    {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    (htmp : tmpPtr = h0.tmp_lits) (hmark : markPtr = h0.mark) (hvals : valsPtr = h0.values)
    (hfd : frameDecPtr = h0.frame_dec)
    (htum : tumFlag = decide (h0.d.mv.toNat < h0.extend_cap.toNat))
    (hcend : cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length)
    (hlt64 : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64) (hi0_le : i0 ≤ cnfBytes.length)
    (hd_cur : h0.d.cur = cnf_ptr + BitVec.ofNat 64 i0)
    (hcs0 : IngestClauseState accCnf F_cur h0 vs0 [] 0#32 false h0 vs0)
    (hcvb : CnfVarsLt h0.d.mv.toNat (shiftDownCnf accCnf))
    (hent : (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs0.frame_dec) (shiftDownCnf accCnf)).Entails (cnfOfClauses F_cur))
    (hNextLit : Γ.Has "kissat_next_lit" Dimacs.kissatNextLitSpec)
    (hm : (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h0 vs0 ⋆ R) m)
    (hJsOut : ∀ (cnt' : BitVec 32) (taut' err : Bool) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64),
      (err = true → ParseClauseHdrPres h0 h' ∧ ParseHdrBounds h' ∧
        ArrLensOk h' parseClauseArrs vs' ∧
        cnt'.toNat ≤ h'.d.mv.toNat ∧
        (∀ k, k < cnt'.toNat → (vs'.tmp_lits[k]?.getD 0#32).toNat / 2 < h'.d.mv.toNat) ∧
        parseClause h0.d.mv.toNat (List.drop i0 cnfBytes) = none ∧
        vs'.glue_used = vs0.glue_used ∧
        (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs' ⋆ R) m') →
      (err = false → ∃ j cl rest acc',
        IngestAfterReadInv accCnf F_cur h0 vs0 cnfBytes i0 j cl rest acc' cnt' taut' h' vs' ∧
        h'.d.cur = cnf_ptr + BitVec.ofNat 64 j ∧
        (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs' ⋆ R) m') →
      Js_out.fst (cnt', taut', err, ()) m') :
    wp Γ Q X (ingestLoop0Sub hp cend tmpPtr markPtr valsPtr frameDecPtr tumFlag Js_out) m := by
  have hcarve : (Eq (h0.At hp) ⋆ ArrSet h0 loop0Arrs vs0 ⋆
      (ArrSet h0 (List.filter (fun x => decide ¬x ∈ loop0Arrs) parseClauseArrs) vs0 ⋆
        (bytes cnf_ptr cnfBytes ⋆ R))) m :=
    parseClauseMem_carve_sub loop0Arrs loop0Arrs_sub_parseClause loop0Arrs_nodup
      hp h0 vs0 (bytes cnf_ptr cnfBytes ⋆ R) m (by framecalc)
  have hm0 : (bytes cnf_ptr cnfBytes ⋆ Eq (h0.At hp) ⋆
      array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.frame_dec vs0.frame_dec ⋆
      array (t := i32) h0.watch_vec vs0.watch_vec ⋆ array (t := i8) h0.mark vs0.mark ⋆
      array (t := i32) h0.tmp_lits vs0.tmp_lits ⋆
      ArrSet h0 (List.filter (fun x => decide ¬x ∈ loop0Arrs) parseClauseArrs) vs0 ⋆ R) m := by
    have hcarve' := arrSet_loop0_to_arrays (h := h0) (h0 := h0) (vs := vs0)
      ⟨rfl, rfl, rfl, rfl, rfl⟩ (by framecalc : (ArrSet h0 loop0Arrs vs0 ⋆
        (Eq (h0.At hp) ⋆
          ArrSet h0 (List.filter (fun x => decide ¬x ∈ loop0Arrs) parseClauseArrs) vs0 ⋆
          (bytes cnf_ptr cnfBytes ⋆ R))) m)
    framecalc
  refine wp_while_state
    (α := Loop0State accCnf F_cur h0 vs0 cnf_ptr cnfBytes i0)
    (fun st => (st.cnt, st.taut, ()))
    (fun st => cnfBytes.length - st.i)
    (fun st m' =>
      (bytes cnf_ptr cnfBytes ⋆ Eq (st.h.At hp) ⋆
        array (t := i8) h0.values st.vs.values ⋆ array (t := i32) h0.frame_dec st.vs.frame_dec ⋆
        array (t := i32) h0.watch_vec st.vs.watch_vec ⋆ array (t := i8) h0.mark st.vs.mark ⋆
        array (t := i32) h0.tmp_lits st.vs.tmp_lits ⋆
        ArrSet h0 (List.filter (fun x => decide ¬x ∈ loop0Arrs) parseClauseArrs) vs0 ⋆ R) m')
    ?_ ?_
  · intro J hJ
    dsimp only [wp, Tup.map, Arg.val]
    refine hJ ⟨i0, [], 0#32, false, h0, vs0,
      ⟨hcs0, Nat.le_refl _, hi0_le, hd_cur, ?_⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩,
      fun _ _ => rfl⟩ m hm0
    simp only [parseClause, List.length_drop, List.map_nil]
  · intro J st m' hInv hStep
    refine wp_jnz_bool true rfl (fun _ => ?_) (fun h => absurd h (by simp))
    refine wp_call_of_spec _ _ ?_
    apply hNextLit
    dsimp only [vals, Tup.map, Arg.val]
    let R_nl : Mem 64 → Prop :=
      bytes (hp + 32#64) (List.drop 32 st.h.toBytes) ⋆
        array (t := i8) h0.values st.vs.values ⋆ array (t := i32) h0.frame_dec st.vs.frame_dec ⋆
        array (t := i32) h0.watch_vec st.vs.watch_vec ⋆ array (t := i8) h0.mark st.vs.mark ⋆
        array (t := i32) h0.tmp_lits st.vs.tmp_lits ⋆
        ArrSet h0 (List.filter (fun x => decide ¬x ∈ loop0Arrs) parseClauseArrs) vs0 ⋆ R
    refine ⟨st.h.d, cnf_ptr, cnfBytes, st.i, R_nl,
      st.hri.hd_cur, hcend, hlt64, st.hri.hi_le, ?_, ?_⟩
    · rw [fullHdr_eq_dimacs_sep st.h hp] at hInv
      dsimp only [R_nl]
      framecalc
    · rw [st.hri.hcs.hd_mv]
      cases hnl : Dimacs.nextLitPure h0.d.mv.toNat (List.drop st.i cnfBytes) with
      | err =>
        intro cur' val' m_nl hm_nl
        let d' : KissatDimacs := { mv := h0.d.mv, nc := st.h.d.nc, cur := cur', val := val' }
        have hm_repack := loop0_repack_nl (h0 := h0) (st_h := st.h) (st_vs := st.vs) (vs0 := vs0)
          (R := R) (d' := d') (by dsimp only [R_nl] at hm_nl; exact hm_nl)
        sym =>
          fsteps
          · ftactic => exact loop0_err_out st hnl hm_repack hJsOut
      | endClause rest =>
        intro j m_nl hj_gt hj_le hdrop hm_nl
        let d' : KissatDimacs :=
          { mv := h0.d.mv, nc := st.h.d.nc, cur := cnf_ptr + BitVec.ofNat 64 j, val := 0#64 }
        have hm_repack := loop0_repack_nl (h0 := h0) (st_h := st.h) (st_vs := st.vs) (vs0 := vs0)
          (R := R) (d' := d') (by dsimp only [R_nl] at hm_nl; exact hm_nl)
        sym =>
          fsteps
          · ftactic => exact loop0_end_out st hnl hj_gt hj_le hdrop hcvb hent hm_repack hJsOut
      | lit l rest =>
        intro j m_nl hl_lt_mv hl_dim hj_gt hj_le hdrop hm_nl
        have hl_lt : l < 2 * h0.d.mv.toNat := hl_lt_mv
        let d' : KissatDimacs :=
          { mv := h0.d.mv, nc := st.h.d.nc,
            cur := cnf_ptr + BitVec.ofNat 64 j, val := BitVec.ofNat 64 l }
        let h' := st.h.set_d d'
        have hcs'_0 := ingest_cs_upd_dcur st.hri.hcs
          (cnf_ptr + BitVec.ofNat 64 j) (BitVec.ofNat 64 l)
        have hd_eq_mv : st.h.set_d
            { mv := st.h.d.mv, nc := st.h.d.nc,
              cur := cnf_ptr + BitVec.ofNat 64 j, val := BitVec.ofNat 64 l } = h' := by
          simp only [h', d', st.hri.hcs.hd_mv]
        have hcs' : IngestClauseState accCnf F_cur h0 vs0 st.acc st.cnt st.taut h' st.vs :=
          hd_eq_mv ▸ hcs'_0
        have hbounds := hcs'.bounds
        have hdim_eq : Ref.dimacsBound = 2 ^ 28 := rfl
        have hl_lt28 : l < 2 * 2 ^ 28 := by
          have := hbounds.mv_lt; rw [hdim_eq, hcs'.hd_mv] at this; omega
        have hbv := ing_tumble_bv_aux (n := 0) (l := l) (by decide) hl_lt28
        have hnotuge :
            ¬ (h0.d.mv ≤ BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 l) >>> 1)) := by
          have := hbv.2.2.2.2.2; grind
        sym =>
          fstep; fstep; fstep; fstep; fstep; fstep
          fstep; fstep; fstep; fstep; fstep
          ftactic => {
              refine wp_jnz_false
                (by simp only [Arg.val, BitVec.ule]; exact decide_eq_false hnotuge) ?_
              have hm_repack : (Eq (h'.At hp) ⋆ array (t := i8) h0.values st.vs.values ⋆
                  array (t := i32) h0.frame_dec st.vs.frame_dec ⋆
                  array (t := i32) h0.watch_vec st.vs.watch_vec ⋆
                  array (t := i8) h0.mark st.vs.mark ⋆
                  array (t := i32) h0.tmp_lits st.vs.tmp_lits ⋆
                  (bytes cnf_ptr cnfBytes ⋆
                    ArrSet h0 (List.filter (fun x => decide ¬x ∈ loop0Arrs) parseClauseArrs) vs0 ⋆
                    R)) m_nl := by
                have hsep := fullHdr_set_d_sep st.h d' hp
                dsimp only [R_nl] at hm_nl
                rw [← hsep]
                framecalc
              refine Eq.mp (?_ : _ = _)
                (@ingest_loop0_mark_wp Γ Q X m_nl (J, ()) Js_out
                  hp tmpPtr markPtr valsPtr frameDecPtr st.cnt st.taut tumFlag
                  (BitVec.setWidth 32 (BitVec.ofNat 64 l))
                  (BitVec.setWidth 32 (BitVec.ofNat 64 l) >>> (1#32))
                  accCnf F_cur h0 h' vs0 st.vs st.acc l
                  (bytes cnf_ptr cnfBytes ⋆
                    ArrSet h0 (List.filter (fun x => decide ¬x ∈ loop0Arrs)
                      parseClauseArrs) vs0 ⋆ R)
                  htmp hmark hvals hfd htum rfl
                  (by rw [BitVec.ushiftRight_eq']; rfl)
                  hl_lt hcs' hcs'.pres.cfg st.hptrs hm_repack ?_)
              · congr 2
                repeat (first | rfl | funext _ | congr 1)
              intro h'' vs'' cnt' taut' m_next hcs'' hcfg'' hptrs'' hoth'' hm_next
              have hd_eq := hptrs''.1
              have hptrs_next : h''.values = h0.values ∧ h''.frame_dec = h0.frame_dec ∧
                  h''.watch_vec = h0.watch_vec ∧ h''.mark = h0.mark ∧ h''.tmp_lits = h0.tmp_lits :=
                hptrs''.2
              have hoth_next := mergeArrVals_loop0_preserves st.hoth hoth''
              have hpca' := ing_parseClause_lit_step hnl hdrop hj_gt hj_le st.hri.hpca
              have hri' : IngestReadInv accCnf F_cur h0 vs0 cnf_ptr cnfBytes i0
                  (l :: st.acc) cnt' taut' j h'' vs'' :=
                ⟨hcs'', Nat.le_trans st.hri.hi0_le (Nat.le_of_lt hj_gt), hj_le,
                 by rw [hd_eq]; rfl, hpca'⟩
              refine hStep ⟨j, l :: st.acc, cnt', taut', h'', vs'', hri', hcfg'',
                hptrs_next, hoth_next⟩ m_next (by dsimp only; omega) ?_
              framecalc
            }

end LeanQbe.T.Examples.Kissat.Proofs.Parse
