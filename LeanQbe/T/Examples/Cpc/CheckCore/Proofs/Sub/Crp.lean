/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Shared `CRP1` (`Bv64` + `Int`/`Real`) Sub-Checker WP Proofs (`Cpc.CheckCore.Proofs.Sub.Crp`)

FrameCalc WP soundness proofs (`<= std3`, `set_option framecalc.check true`, `0` `maxHeartbeats`
overrides) for `cpc_crp_lit_matches` and `cpc_check_sub_crp` in `Cpc.CheckCore.Src.SubAcCrpLia`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std.ExtHashMap Lean.Grind LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.GrindCheckers.CommRing
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. `u64` Byte-Slice, Typing, & `CrpRpnMatchesDag` Helpers -/

private theorem auxRd32_toBytes4_crp (w : BitVec 32) :
    auxRd32 (Int.toBytes 4 w.toInt) 0 = BitVec.setWidth 64 w := by
  apply BitVec.eq_of_toNat_eq
  rw [show (0 : Nat) = 4 * 0 from rfl, auxRd32_eq_u32AtBytes, BitVec.toNat_setWidth,
    ← toNat_ofInt32_ofBytes_take4_zero_eq, List.take_of_length_le (by simp [Int.toBytes_length]),
    ofBytes_toBytes, show 8 * 4 = 32 from rfl]
  have hw := w.isLt
  have htake : w.toInt.take 32 = (w.toNat : Int) := by
    simp only [Int.take, BitVec.toInt_eq_msb_cond]; cases w.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Int.emod_eq_of_lt (by omega) (by omega)
    · simp only [↓reduceIte]
      change ((w.toNat : Int) - 4294967296) % 4294967296 = _
      rw [Int.sub_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [htake, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    Nat.mod_eq_of_lt (Nat.lt_trans hw (by decide))]

private theorem auxRd64_toBytes8_crp (w : BitVec 64) : auxRd64 (Int.toBytes 8 w.toInt) 0 = w := by
  have h8 : Int.toBytes 8 w.toInt =
      Int.toBytes 4 w.toInt ++ Int.toBytes 4 (w.toInt / 4294967296) := by
    dsimp only [Int.toBytes, List.cons_append, List.nil_append]
    rw [show w.toInt / 256 / 256 / 256 / 256 = w.toInt / 4294967296 by omega]
  have hw := w.isLt
  have hlo : (Int.toBytes 8 w.toInt).take 4 = Int.toBytes 4 (BitVec.setWidth 32 w).toInt := by
    rw [h8, List.take_left' (Int.toBytes_length 4 w.toInt), ← Int.toBytes_emod 4,
      ← Int.toBytes_emod 4 ((BitVec.setWidth 32 w).toInt)]; congr 1
    simp only [Int.take, BitVec.toInt_eq_msb_cond, BitVec.toNat_setWidth]
    cases (BitVec.setWidth 32 w).msb <;> cases w.msb <;>
      (simp only [Bool.false_eq_true, ↓reduceIte];
       rw [show (2 : Int) ^ (8 * 4) = 4294967296 from rfl];
       (try rw [show (↑(2 ^ 64 : Nat) : Int) = 18446744073709551616 from rfl]);
       (try rw [show (↑(2 ^ 32 : Nat) : Int) = 4294967296 from rfl]); omega)
  have hhi : ((Int.toBytes 8 w.toInt).drop 4).take 4 =
      Int.toBytes 4 (BitVec.setWidth 32 (w >>> 32)).toInt := by
    rw [show (Int.toBytes 8 w.toInt).drop 4 = Int.toBytes 4 (w.toInt / 4294967296) by
          rw [h8, List.drop_left' (Int.toBytes_length 4 w.toInt)],
      List.take_of_length_le (by simp [Int.toBytes_length]), ← Int.toBytes_emod 4,
      ← Int.toBytes_emod 4 ((BitVec.setWidth 32 (w >>> 32)).toInt)]; congr 1
    have hsw : (BitVec.setWidth 32 (w >>> 32)).toNat = w.toNat / 4294967296 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega)]
    simp only [Int.take, BitVec.toInt_eq_msb_cond, hsw]
    cases (BitVec.setWidth 32 (w >>> 32)).msb <;> cases w.msb <;>
      (simp only [Bool.false_eq_true, ↓reduceIte];
       rw [show (2 : Int) ^ (8 * 4) = 4294967296 from rfl];
       (try rw [show (↑(2 ^ 64 : Nat) : Int) = 18446744073709551616 from rfl]);
       (try rw [show (↑(2 ^ 32 : Nat) : Int) = 4294967296 from rfl]); omega)
  unfold auxRd64
  rw [← auxRd32_take (bs := Int.toBytes 8 w.toInt) (off := 0) (n := 4) (by decide), hlo,
    auxRd32_toBytes4_crp, show 0 + 4 = 4 + 0 from rfl, ← auxRd32_drop,
    ← auxRd32_take (bs := (Int.toBytes 8 w.toInt).drop 4) (off := 0) (n := 4) (by decide),
    hhi, auxRd32_toBytes4_crp]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
      show 32 + (i - 32) = i by omega]

private theorem auxRd64_bytesOf_i64_at_crp :
    ∀ (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length),
      auxRd64 (bytesOf (t := i64) ws) (8 * i) = ws[i]'hi
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) 0 = w
    have htk : (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest).take 8 =
        Int.toBytes 8 w.toInt := List.take_left' (Int.toBytes_length 8 w.toInt)
    rw [← auxRd64_take (n := 8) (by omega), htk]; exact auxRd64_toBytes8_crp w
  | w :: rest, i + 1, hi => by
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) (8 * (i + 1)) = _
    rw [show 8 * (i + 1) = 8 + 8 * i by omega, ← auxRd64_drop,
      List.drop_left' (Int.toBytes_length 8 w.toInt)]
    exact auxRd64_bytesOf_i64_at_crp rest i (Nat.lt_of_succ_lt_succ hi)

public theorem auxRd64_slice_i64_crp {cert : List UInt8} {off : Nat} {ws : List (BitVec 64)}
    (_hbnd : off + 8 * ws.length ≤ cert.length)
    (hbs : bytesOf (t := i64) ws = (cert.drop off).take (8 * ws.length))
    {i : Nat} (hi : i < ws.length) : auxRd64 cert (off + 8 * i) = ws[i]'hi := by
  rw [← auxRd64_drop, ← auxRd64_take (n := 8 * ws.length) (by omega), ← hbs]
  exact auxRd64_bytesOf_i64_at_crp ws i hi

private theorem bytesOf64_len_crp :
    ∀ ws : List (BitVec 64), (bytesOf (t := i64) ws).length = 8 * ws.length
  | [] => rfl
  | w :: ws => by
    change (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) ws).length = _
    rw [List.length_append, Int.toBytes_length, bytesOf64_len_crp ws, List.length_cons]; omega

public theorem bytesOf64_inj_crp {w1 w2 : List (BitVec 64)}
    (h : bytesOf (t := i64) w1 = bytesOf (t := i64) w2) : w1 = w2 := by
  have hlen : w1.length = w2.length := by
    have h1 := congrArg List.length h
    rw [bytesOf64_len_crp, bytesOf64_len_crp] at h1; omega
  apply List.ext_getElem hlen; intro k hk1 hk2
  have hr1 := auxRd64_bytesOf_i64_at_crp w1 k hk1
  have hr2 := auxRd64_bytesOf_i64_at_crp w2 k hk2
  rw [h] at hr1; exact hr1.symm.trans hr2

public theorem bytesOf64_subslice_crp {cert : List UInt8} {baseOff : Nat} {ps : List (BitVec 64)}
    (_hbnd : baseOff + 8 * ps.length ≤ cert.length)
    (hbs : bytesOf (t := i64) ps = (cert.drop baseOff).take (8 * ps.length))
    (lo cnt : Nat) (hle : lo + cnt ≤ ps.length) :
    let sub := (ps.drop lo).take cnt
    sub.length = cnt ∧
    bytesOf (t := i64) sub = (cert.drop (baseOff + 8 * lo)).take (8 * cnt) := by
  intro sub
  have hsubLen : sub.length = cnt := by simp [sub]; omega
  refine ⟨hsubLen, ?_⟩
  have hsplit1 : ps = ps.take lo ++ sub ++ ps.drop (lo + cnt) := by
    have h1 := (List.take_append_drop lo ps).symm
    have h2 := (List.take_append_drop cnt (ps.drop lo)).symm
    rw [List.drop_drop] at h2
    rw [List.append_assoc]; exact h1.trans (congrArg (ps.take lo ++ ·) h2)
  have hboApp : ∀ a b : List (BitVec 64),
      bytesOf (t := i64) (a ++ b) = bytesOf (t := i64) a ++ bytesOf (t := i64) b := by
    intro a b; induction a with
    | nil => rfl
    | cons x xs ih =>
      change Int.toBytes 8 x.toInt ++ bytesOf (t := i64) (xs ++ b) =
        (Int.toBytes 8 x.toInt ++ bytesOf (t := i64) xs) ++ bytesOf (t := i64) b
      rw [ih, List.append_assoc]
  have h1 : ((bytesOf (t := i64) ps).drop (8 * lo)).take (8 * cnt) = bytesOf (t := i64) sub := by
    conv => lhs; rw [hsplit1, hboApp, hboApp]
    have hpreL : (bytesOf (t := i64) (ps.take lo)).length = 8 * lo := by
      rw [bytesOf64_len_crp]; simp [Nat.min_eq_left (by omega : lo ≤ ps.length)]
    have hsubBL : (bytesOf (t := i64) sub).length = 8 * cnt := by
      rw [bytesOf64_len_crp, hsubLen]
    rw [List.append_assoc, List.drop_left' hpreL, List.take_left' hsubBL]
  rw [hbs] at h1; rw [← h1]
  rw [List.drop_take, List.drop_drop, List.take_take,
    Nat.min_eq_left (by omega : 8 * cnt ≤ 8 * ps.length - 8 * lo)]

private theorem validateNodeTableMode?_item_crp (mode : WfMode)
    (pool : Array UInt32) (lits : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) :
    ∀ (rs : List NodeRec) (acc out : Array ValidNodeInfo),
      validateNodeTableMode? mode pool lits sorts syms symRecs rs acc = some out →
      ArrayPrefix acc out ∧ out.size = acc.size + rs.length ∧ ∀ k (hk : k < rs.length),
        ∃ pref info, pref.size = acc.size + k ∧ ArrayPrefix pref out ∧
          out[acc.size + k]? = some info ∧
          validateNodeRecMode? mode pool lits sorts syms symRecs pref (rs[k]'hk) = some info
  | [], acc, out, h => by
    cases mode <;> simp only [validateNodeTableMode?, validateNodeTable?, Option.some.injEq] at h
    all_goals
      subst h
      exact ⟨⟨Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩, by simp,
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | r :: rs, acc, out, h => by
    have hstep :
        (match validateNodeRecMode? mode pool lits sorts syms symRecs acc r with
         | none => none
         | some info =>
           validateNodeTableMode? mode pool lits sorts syms symRecs rs (acc.push info)) =
        some out := by
      cases mode
      · simp only [validateNodeTableMode?, validateNodeTable?, validateNodeRecMode?] at h ⊢; exact h
      · exact h
    cases hr : validateNodeRecMode? mode pool lits sorts syms symRecs acc r with
    | none => simp [hr] at hstep
    | some info =>
      simp only [hr] at hstep
      rcases validateNodeTableMode?_item_crp mode pool lits sorts syms symRecs rs
        (acc.push info) out hstep with ⟨hp1, hsz1, hitems⟩
      have hp0 : ArrayPrefix acc (acc.push info) :=
        ⟨by rw [Array.size_push]; omega, fun i hi => by
          have hi' : i < (acc.push info).size := by rw [Array.size_push]; omega
          rw [Array.getElem?_eq_getElem hi', Array.getElem_push_lt hi]⟩
      have hpfx := arrayPrefix_trans hp0 hp1
      refine ⟨hpfx, by rw [hsz1, Array.size_push, List.length_cons]; omega, fun k hk => ?_⟩
      cases k with
      | zero =>
        have hget : out[acc.size]? = some info := by
          have h1 := hp1.2 acc.size (by rw [Array.size_push]; omega)
          rwa [Array.getElem_push_eq] at h1
        exact ⟨acc, info, by omega, hpfx, by simpa using hget, hr⟩
      | succ k' =>
        rcases hitems k' (Nat.lt_of_succ_lt_succ hk) with ⟨pref, info', hpsz, hppfx, hget', hres'⟩
        rw [Array.size_push] at hpsz hget'
        exact ⟨pref, info', by omega, hppfx,
          by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hget', hres'⟩

private theorem eq_distinct_rhs_sort {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {nid : Nat} {nr : NodeRec}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) (har2 : nr.ar = .inline2)
    (hop : nr.op = NodeOp.eq.toUInt16 ∨ nr.op = NodeOp.distinct.toUInt16) :
    (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat := by
  have hinv := rawDagCtx_inv hctx
  have hallSz := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnodeSort : ∀ j (hj : j < allNodes.size),
      allNodes[j].sort = (⟨p, c⟩ : DagView).nodeSortExt j :=
    fun j hj => (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj).2.1
  have hvt := hctx.2.2.2.1
  have htables : ∃ pSorts pSyms pNodes,
      validateNodeTableMode? wfMode p.pool p.lits pSorts pSyms p.syms p.nodes.toList #[] =
        some pNodes ∧
      validateNodeTableMode? wfMode c.poolX c.litsX allSorts allSyms (p.syms ++ c.symsX)
        c.nodesX.toList pNodes = some allNodes := by
    cases wfMode with
    | qfBasic =>
      rcases (⟨p, c⟩ : DagView).validateTables?_inv hvt with
        ⟨_, pSorts, pSyms, pNodes, hvp, _, _, hnC', _⟩
      rcases validateProbTables?_inv hvp with ⟨_, _, _, _, _, _, _, _, hnP', _⟩
      exact ⟨pSorts, pSyms, pNodes, by simpa [validateNodeTableMode?] using hnP',
        by simpa [validateNodeTableMode?] using hnC'⟩
    | fullDtQuant =>
      unfold validateDagTablesMode? at hvt; by_cases hcWfB : c.wellFramedB = true
      · simp only [hcWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]
          at hvt
        rcases Option.bind_eq_some_iff.mp hvt with ⟨⟨pSorts, pSyms, pNodes⟩, hvp, h1⟩
        rcases Option.bind_eq_some_iff.mp h1 with ⟨_, _, h2⟩
        rcases Option.bind_eq_some_iff.mp h2 with ⟨_, _, h3⟩
        rcases Option.bind_eq_some_iff.mp h3 with ⟨_, hnC', h4⟩
        rcases (Option.some.injEq _ _ ▸ h4 : (_, _, _) = (_, _, _)) with ⟨rfl, rfl, rfl⟩
        unfold validateProbTablesMode? at hvp; by_cases hpWfB : p.wellFramedB = true
        · simp only [hpWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]
            at hvp
          rcases Option.bind_eq_some_iff.mp hvp with ⟨pS, _, hp1⟩
          rcases Option.bind_eq_some_iff.mp hp1 with ⟨pSy, _, hp2⟩
          by_cases hdtB : dtDeclsWfWithTablesB pS pSy p.dt = true
          · simp only [hdtB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp2
            rcases Option.bind_eq_some_iff.mp hp2 with ⟨pN, hnP', hp3⟩
            by_cases hab : (allBoolNodeIdsB pN p.asserts.toList &&
                allBoolNodeIdsB pN p.lemmas.toList) = true
            · simp only [hab, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp3
              rcases hp3 with ⟨rfl, rfl, rfl⟩; exact ⟨pS, pSy, pN, hnP', hnC'⟩
            · simp [hab] at hp3
          · simp [hdtB] at hp2
        · simp [hpWfB] at hvp
      · simp [hcWfB] at hvt
  rcases htables with ⟨pSorts, pSyms, pNodes, hnP', hnC'⟩
  rcases validateNodeTableMode?_item_crp wfMode p.pool p.lits pSorts pSyms p.syms
    p.nodes.toList #[] pNodes hnP' with ⟨_, hpSz, hpItems⟩
  rcases validateNodeTableMode?_item_crp wfMode c.poolX c.litsX allSorts allSyms
    (p.syms ++ c.symsX) c.nodesX.toList pNodes allNodes hnC' with ⟨hpfxPN, _, hcItems⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList] at hpSz
  have hexRec : ∃ pool lits sorts syms pref info,
      pref.size = nid ∧ ArrayPrefix pref allNodes ∧
      validateNodeRec? pool lits sorts syms pref nr = some info := by
    have htoBase : ∀ {pool lits sorts syms symRecs pref info},
        validateNodeRecMode? wfMode pool lits sorts syms symRecs pref nr = some info →
        validateNodeRec? pool lits sorts syms pref nr = some info := by
      intro pool lits sorts syms symRecs pref info hvn
      cases wfMode
      · exact hvn
      · unfold validateNodeRecMode? at hvn
        by_cases hs : nr.sortId.toNat < sorts.size
        · simp only [hs, ↓reduceDIte, Bind.bind, Option.bind] at hvn
          rcases hop with ho | ho
          · rw [ho, NodeOp.ofUInt16?_toUInt16, har2] at hvn
            dsimp only at hvn
            have hne : (NodeOp.eq == NodeOp.dtTester) = false := rfl
            rw [hne] at hvn
            simpa [validateNodeRec?, hs, ho, NodeOp.ofUInt16?_toUInt16, har2] using hvn
          · rw [ho, NodeOp.ofUInt16?_toUInt16, har2] at hvn
            dsimp only at hvn
            have hne : (NodeOp.distinct == NodeOp.dtTester) = false := rfl
            rw [hne] at hvn
            simpa [validateNodeRec?, hs, ho, NodeOp.ofUInt16?_toUInt16, har2] using hvn
        · simp [hs] at hvn
    by_cases hlt : nid < p.nodes.size
    · rcases hpItems nid (by simpa using hlt) with ⟨pref, info, hpsz, hppfx, _, hvn⟩
      simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hpsz hvn
      simp only [DagView.nodeRec?, hlt, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
      exact ⟨p.pool, p.lits, pSorts, pSyms, pref, info, hpsz,
        arrayPrefix_trans hppfx hpfxPN, htoBase hvn⟩
    · have hltX : nid - p.nodes.size < c.nodesX.size := by dsimp [DagView.nNodes] at hnid; omega
      rcases hcItems (nid - p.nodes.size) (by simpa using hltX) with
        ⟨pref, info, hpsz, hppfx, _, hvn⟩
      rw [hpSz, show p.nodes.size + (nid - p.nodes.size) = nid by omega] at hpsz
      rw [Array.getElem_toList] at hvn
      simp only [DagView.nodeRec?, hlt, hltX, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
      exact ⟨c.poolX, c.litsX, allSorts, allSyms, pref, info, hpsz, hppfx, htoBase hvn⟩
  rcases hexRec with ⟨pool, lits, sorts, syms, pref, info, hpsz, hppfx, hv0⟩
  have hprefSort : ∀ j (hj : j < pref.size), (pref[j]'hj).sort = (⟨p, c⟩ : DagView).nodeSortExt j :=
    fun j hj => by
      have hjAll := Nat.lt_of_lt_of_le hj hppfx.1
      have h1 := hppfx.2 j hj; rw [Array.getElem?_eq_getElem hjAll] at h1
      rw [← Option.some.inj h1, hnodeSort j hjAll]
  rcases (nodeRec_bounds_of_rawDagCtx hctx hnid hnr).2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with
    ⟨hbad, _⟩ | ⟨_, h0, h1⟩
  · rcases hop with ho | ho <;> (rw [ho] at hbad; cases hbad)
  have h0P : nr.a0.toNat < pref.size := by omega
  have h1P : nr.a1.toNat < pref.size := by omega
  unfold validateNodeRec? at hv0
  by_cases hs : nr.sortId.toNat < sorts.size
  · simp only [hs, ↓reduceDIte, Bind.bind, Option.bind, har2] at hv0
    rcases hop with ho | ho <;> (
      rw [ho, NodeOp.ofUInt16?_toUInt16] at hv0
      dsimp only [isNonOpNodeTag] at hv0; simp only [Bool.false_or] at hv0
      split at hv0
      · contradiction
      · split at hv0
        · rename_i hchk
          unfold checkOpTypingB at hchk
          simp only [List.map_cons, List.map_nil, h0P, h1P, ↓reduceDIte, allEqSort, Bool.and_true,
            Bool.and_eq_true, beq_iff_eq] at hchk
          rw [hprefSort nr.a0.toNat h0P, hprefSort nr.a1.toNat h1P] at hchk
          exact hchk.1
        · contradiction)
  · simp [hs] at hv0

private theorem crp_const_zero_any_vmap {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {tid : Nat} (h : CrpRpnMatchesDag d prof [] [1#64] tid none) :
    CrpRpnMatchesDag d prof vmapTids [1#64] tid none := by
  refine ⟨by decide, ?_⟩
  have h2 := h.2
  by_cases hp0 : prof = 0
  · simp only [hp0, ↓reduceIte] at h2 ⊢
    intro val ctx hhom _ extra
    exact h2 val ctx hhom (fun _ hv => by simp at hv) extra
  · simp only [hp0, ↓reduceIte] at h2 ⊢
    by_cases hp1 : prof = 1
    · simp only [hp1, ↓reduceIte] at h2 ⊢
      intro val ctx hhom _ extra
      exact h2 val ctx hhom (fun _ hv => by simp at hv) extra
    · simp only [hp1, ↓reduceIte] at h2 ⊢
      intro R _ iv rv ctx hhom _ extra
      exact h2 R iv rv ctx hhom (fun _ hv => by simp at hv) extra

@[expose] public def crpWantSpack (prof : Nat) : BitVec 64 :=
  if prof = 0 then (3#64 <<< 32) ||| 64#64
  else if prof = 1 then 0x0000000100000000#64
  else 0x0000000200000000#64

public theorem crp_sort_of_wantSpack {σ : SmtSort} {prof : Nat} (hprof : prof ≤ 2)
    (hm : SortPackMatches σ (crpWantSpack prof)) :
    σ = (if prof = 0 then .bv 64 else if prof = 1 then .int else .real) := by
  rcases (by omega : prof = 0 ∨ prof = 1 ∨ prof = 2) with rfl | rfl | rfl
  · dsimp [crpWantSpack] at hm ⊢
    exact ((hm.2.2.2.1 64 (by decide)).mp rfl).2.2
  · dsimp [crpWantSpack] at hm ⊢; exact hm.2.1.mp rfl
  · dsimp [crpWantSpack] at hm ⊢; exact hm.2.2.1.mp rfl

public theorem wp_jnz_err_crp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cond : Arg Val .bool} {rv : Arg Val i64} {eF : Expr Val Cont [i64]} (herr : Q (rv.val, ()) m)
    (hf : cond.val = false → wp Γ Q X eF m) : wp Γ Q X (.jnz cond (.ret (rv, ())) eF) m :=
  wp_jnz_split' (fun _ => by rw [wp_ret]; exact herr) hf

public theorem cpcWork_state_sep_crp {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (bytes workPtr ws.state.toBytes ⋆ R) m := by
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema at hm
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL] at hm
  rw [sep_emp] at hm; exact ⟨_, by framecalc using hm⟩

private theorem pack_pair_lo_hi_crp (a b : BitVec 32) :
    let pk := BitVec.setWidth 64 a ||| (BitVec.setWidth 64 b <<< 32)
    BitVec.setWidth 32 pk = a ∧ BitVec.setWidth 32 (pk >>> 32) = b := by
  intro pk; constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [pk]
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show i < 64 by omega]; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [pk]
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    simp [show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega, hi, show i < 64 by omega,
      show 32 + i - 32 = i by omega]

/-! ## 2. `cpc_crp_lit_matches` WP Soundness -/

public theorem wp_ternary3_u64_crp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {xBv : Val i64} (k0 k1 : Val i64) (c0 c1 c2 : BitVec 64)
    {bodies : Tup Cont [[i64]] → Blocks Val Cont rs [[i64]]}
    (hbody : ∀ (J : Cont [i64]) (v : BitVec 64),
      v = (if xBv.toNat = k0.toNat then c0 else if xBv.toNat = k1.toNat then c1 else c2) →
      wp Γ Q X ((bodies (J, ())).get Member.here (v, ())) m) :
    wp Γ Q X (.group bodies fun Js =>
      .let_ ⟨OpCode.cmp .eq i64 .bool (by decide), (Arg.var xBv, Arg.imm k0, ())⟩ fun p =>
      .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm c0, ())) (.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun (p : Tup Val [i64]) => .jump Js.fst (Arg.var p.fst, ()))
          Blocks.nil) fun (Js1 : Tup Cont [[i64]]) =>
        .let_ ⟨OpCode.cmp .eq i64 .bool (by decide), (Arg.var xBv, Arg.imm k1, ())⟩ fun p =>
        .jnz (Arg.var p.fst) (.jump Js1.fst (Arg.imm c1, ()))
          (.jump Js1.fst (Arg.imm c2, ())))) m := by
  refine wp_join_same (ts := [i64])
    (fun (v, ()) =>
      v = if xBv.toNat = k0.toNat then c0 else if xBv.toNat = k1.toNat then c1 else c2)
    (fun J ⟨v, ⟨⟩⟩ hv => hbody J v hv) (fun _ hJ => ?_)
  c0_hstraight; refine wp_jnz_split' (fun h0B => ?_) (fun hn0B => ?_)
  · c0_hfast_nogrp_nobound
    have h0 : xBv = k0 := of_decide_eq_true (by dsimp only [Arg.val] at h0B; exact h0B)
    subst h0; exact hJ (c0, ()) (by simp)
  · have hn0 : xBv.toNat ≠ k0.toNat := fun h =>
      of_decide_eq_false (by dsimp only [Arg.val] at hn0B; exact hn0B) (BitVec.eq_of_toNat_eq h)
    refine wp_join_same (ts := [i64]) (fun (v, ()) => v = if xBv.toNat = k1.toNat then c1 else c2)
      (fun _ ⟨v, ⟨⟩⟩ hv => by
        dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
        exact hJ (v, ()) (by rw [ite_eq_right hn0, hv])) (fun _ hJ1 => ?_)
    c0_hstraight; refine wp_jnz_split' (fun h1B => ?_) (fun hn1B => ?_)
    · c0_hfast_nogrp_nobound
      have h1 : xBv = k1 := of_decide_eq_true (by dsimp only [Arg.val] at h1B; exact h1B)
      subst h1; exact hJ1 (c1, ()) (by simp)
    · c0_hfast_nogrp_nobound
      have hn1 : xBv.toNat ≠ k1.toNat := fun h =>
        of_decide_eq_false (by dsimp only [Arg.val] at hn1B; exact hn1B) (BitVec.eq_of_toNat_eq h)
      exact hJ1 (c2, ()) (by rw [ite_eq_right hn1])

private theorem nodeRec?_some_of_lt_crp {p : Prob} {c : Cert} {nid : Nat}
    (h : nid < (⟨p, c⟩ : DagView).nNodes) :
    ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr := by
  dsimp only [DagView.nNodes] at h; unfold DagView.nodeRec?
  dsimp only; by_cases hlt : nid < p.nodes.size
  · exact ⟨p.nodes[nid], by simp [hlt]⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by omega
    exact ⟨c.nodesX[nid - p.nodes.size], by simp [hlt, hltX]⟩

private theorem dagUnwrapNot?_lt_of_some {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {tid : Nat} {inner : UInt32}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (htid : tid < (⟨p, c⟩ : DagView).nNodes)
    (hun : dagUnwrapNot? ⟨p, c⟩ tid = some inner) :
    inner.toNat < (⟨p, c⟩ : DagView).nNodes ∧ inner ≠ noneId := by
  have hinv := rawDagCtx_inv hctx; have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  have htotLt : (⟨p, c⟩ : DagView).nNodes < noneId.toNat := by
    dsimp [DagView.nNodes]
    rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1, hinv.2.2.1, hinv.2.2.2.1]
    exact hdagC.2.2.2.2
  have hinLt : inner.toNat < (⟨p, c⟩ : DagView).nNodes := by
    unfold dagUnwrapNot? at hun
    cases hnrL : (⟨p, c⟩ : DagView).nodeRec? tid with
    | none => simp [hnrL] at hun
    | some nrL =>
      simp only [hnrL, Bool.and_eq_true, beq_iff_eq] at hun
      split at hun
      · rename_i harOp
        have ha0Eq : nrL.a0 = inner := Option.some.inj hun
        have harL : nrL.ar = .inline1 := by
          have h1 := harOp.1
          cases hca : nrL.ar <;> first | rfl | (rw [hca] at h1; cases h1)
        have ha0Lt := ((nodeRec_bounds_of_rawDagCtx hctx htid
          hnrL).2.2.2.2.2.2.2.2.2.2.2.1 harL).1
        rw [← ha0Eq]; exact Nat.lt_trans ha0Lt htid
      · cases hun
  refine ⟨hinLt, fun hEq => ?_⟩
  rw [hEq] at hinLt; exact Nat.not_lt.mpr (Nat.le_of_lt htotLt) hinLt

local macro "step_crp_lit_unwrap" matchFlags:ident "," wantDiseq:ident "," litTid:ident ","
    hlitLt:ident "," hUnwrap:ident "," wfMode:ident "," in0:ident "," cert:ident "," p:ident ","
    rom:ident "," c:ident "," allSorts:ident "," allSyms:ident "," allNodes:ident "," hctx:ident ","
    hmIn0Cert0:ident "," d:ident "," hJhdr:ident : tactic =>
  `(tactic| (
    c0_hstraight; refine wp_jnz_split' (fun hwd1B => ?_) (fun hwd0B => ?_)
    · have hwdTrue : $wantDiseq = true := by
        dsimp [$wantDiseq:ident]; apply bne_iff_ne.mpr
        have h1 : ($matchFlags &&& 1#32) = 1#32 :=
          of_decide_eq_true (by dsimp [Arg.val] at hwd1B; exact hwd1B)
        rw [h1]; decide
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hUnwrap
      refine ⟨$wfMode, $in0, $cert, $p, $rom, $c, $allSorts, $allSyms, $allNodes, _,
        $hctx, $hlitLt, $hmIn0Cert0, ?_⟩
      refine wp_join_same (ts := [i32, i32])
        (fun (eqTidBv, wantOpBv, ()) =>
          eqTidBv.toNat < ($d).nNodes ∧
          (wantOpBv = 13#32 ∨ wantOpBv = 14#32) ∧
          (($wantDiseq = false ∧ eqTidBv.toNat = ($litTid).toNat ∧
              UInt16.ofNat wantOpBv.toNat = NodeOp.eq.toUInt16) ∨
           ($wantDiseq = true ∧
             ((∃ inner, subUnwrapNot? $d ($litTid).toNat = some inner ∧ inner ≠ noneId ∧
                 eqTidBv.toNat = inner.toNat ∧
                 UInt16.ofNat wantOpBv.toNat = NodeOp.eq.toUInt16) ∨
              (subUnwrapNot? $d ($litTid).toNat = none ∧ eqTidBv.toNat = ($litTid).toNat ∧
                 UInt16.ofNat wantOpBv.toNat = NodeOp.distinct.toUInt16)))))
        (fun _ ⟨eqT, wO, ⟨⟩⟩ hP => by
          dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
          exact $hJhdr (eqT, wO, ()) hP)
        (fun _ hJin => ?_)
      c0_hstraight; refine wp_jnz_split' (fun hinNeB => ?_) (fun hinEqB => ?_)
      · c0_hfast_nogrp_nobound
        cases hun : dagUnwrapNot? $d ($litTid).toNat with
        | none =>
          dsimp [Arg.val] at hinNeB; rw [hun] at hinNeB; exact absurd rfl (bne_iff_ne.mp hinNeB)
        | some inner =>
          rcases dagUnwrapNot?_lt_of_some $hctx $hlitLt hun with ⟨hinLt, hinNe⟩
          exact hJin (inner.toBitVec, 13#32, ())
            ⟨hinLt, Or.inl rfl, Or.inr ⟨hwdTrue, Or.inl ⟨inner, hun, hinNe, rfl, rfl⟩⟩⟩
      · c0_hfast_nogrp_nobound
        have hunNone : subUnwrapNot? $d ($litTid).toNat = none := by
          change dagUnwrapNot? $d ($litTid).toNat = none
          cases hun : dagUnwrapNot? $d ($litTid).toNat with
          | none => rfl
          | some inner =>
            exfalso
            rcases dagUnwrapNot?_lt_of_some $hctx $hlitLt hun with ⟨_, hinNe⟩
            have h1 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hinEqB; exact hinEqB)
            rw [hun] at h1
            exact hinNe (UInt32.toBitVec_inj.mp h1)
        exact hJin ($litTid, 14#32, ())
          ⟨$hlitLt, Or.inr rfl, Or.inr ⟨hwdTrue, Or.inr ⟨hunNone, rfl, rfl⟩⟩⟩
    · c0_hfast_nogrp_nobound
      have hwdFalse : $wantDiseq = false := by
        dsimp [$wantDiseq:ident]; apply Bool.eq_false_iff.mpr; intro hbad
        have hne0 := bne_iff_ne.mp hbad
        have hlt2 : ($matchFlags &&& 1#32).toNat < 2 := by
          rw [BitVec.toNat_and]; change _ &&& (2 ^ 1 - 1) < 2
          rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
        have hne0N : ($matchFlags &&& 1#32).toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h)
        exact of_decide_eq_false (by dsimp [Arg.val] at hwd0B; exact hwd0B)
          (BitVec.eq_of_toNat_eq (by change _ = 1; omega))
      exact $hJhdr ($litTid, 13#32, ()) ⟨$hlitLt, Or.inl rfl, Or.inl ⟨hwdFalse, rfl, rfl⟩⟩))

private theorem getElem_pair_len1_aux {b : BitVec 64} (xs ys : List (BitVec 64)) :
    ∀ a : BitVec 64, ((a :: xs) ++ (b :: ys))[xs.length + 1]'(by simp) = b := by
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih => intro _; exact ih x

private theorem getElem_pair_len1_crp {b : BitVec 64} (xs ys : List (BitVec 64))
    (a : BitVec 64) : ((a :: xs) ++ (b :: ys))[1 + xs.length]'(by simp; omega) = b := by
  have h1 := getElem_pair_len1_aux (b := b) xs ys a
  have h2 : ((a :: xs) ++ (b :: ys))[1 + xs.length]? =
      ((a :: xs) ++ (b :: ys))[xs.length + 1]? := congrArg _ (Nat.add_comm 1 xs.length)
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp), h1] at h2
  exact Option.some.inj h2

private theorem drop_take_pair_second_crp {b : BitVec 64} (xs ys : List (BitVec 64)) :
    ∀ a : BitVec 64, (((a :: xs) ++ (b :: ys)).drop (2 + xs.length)).take ys.length = ys := by
  induction xs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro a
    simp only [List.cons_append]
    rw [show 2 + (x :: xs).length = (2 + xs.length) + 1 by simp; omega]
    exact ih x

private theorem crp_eq_node_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {eqTid : Nat} {wantOpBv : BitVec 32} {nr : NodeRec}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (heqLt : eqTid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? eqTid = some nr)
    (hwantOp34 : wantOpBv = 13#32 ∨ wantOpBv = 14#32)
    (hopArEq : (rawNodeRec in0 cert eqTid).op_ar = (wantOpBv ||| (2#32 <<< 16))) :
    nr.ar = .inline2 ∧ nr.op = UInt16.ofNat wantOpBv.toNat ∧
    (nr.op = NodeOp.eq.toUInt16 ∨ nr.op = NodeOp.distinct.toUInt16) ∧
    nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes ∧ nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes ∧
    (rawNodeRec in0 cert eqTid).a0 = nr.a0.toBitVec ∧
    (rawNodeRec in0 cert eqTid).a1 = nr.a1.toBitVec := by
  have hbNr := nodeRec_bounds_of_rawDagCtx hctx heqLt hnr
  have har2 : nr.ar = .inline2 := by
    have h1 : (rawNodeRec in0 cert eqTid).op_ar >>> 16 = 2#32 := by
      rw [hopArEq]; rcases hwantOp34 with rfl | rfl <;> rfl
    rw [hbNr.2.2.2.2.2.2.2.2.1] at h1; have h2 := congrArg BitVec.toNat h1
    cases hca : nr.ar <;> simp [hca, ArityCode.toUInt16] at h2 ⊢
  have hopW : nr.op = UInt16.ofNat wantOpBv.toNat := by
    have h1 : ((rawNodeRec in0 cert eqTid).op_ar &&& 0xFFFF#32).toNat = wantOpBv.toNat := by
      rw [hopArEq]; rcases hwantOp34 with rfl | rfl <;> rfl
    rw [hbNr.2.2.2.2.2.2.2.1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans nr.op.toNat_lt (by decide))] at h1
    exact UInt16.toNat_inj.mp (h1.trans (by
      rw [UInt16.toNat_ofNat']
      exact (Nat.mod_eq_of_lt (by rcases hwantOp34 with rfl | rfl <;> decide)).symm))
  have hopDisj : nr.op = NodeOp.eq.toUInt16 ∨ nr.op = NodeOp.distinct.toUInt16 := by
    rw [hopW]; rcases hwantOp34 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hbNr.2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with ⟨hbad, _⟩ | ⟨_, h0, h1⟩
  · rcases hopDisj with ho | ho <;> (rw [ho] at hbad; cases hbad)
  · exact ⟨har2, hopW, hopDisj, Nat.lt_trans h0 heqLt, Nat.lt_trans h1 heqLt,
      hbNr.2.2.2.2.1, hbNr.2.2.2.2.2.1⟩

/-- Unpacked optional `target2` equals `none` when high 32 bits are `0xFFFFFFFF`. -/
private theorem crp_opt_none_pack (x : BitVec 32) :
    (if BitVec.setWidth 32
        ((BitVec.setWidth 64 x ||| (BitVec.setWidth 64 0xFFFFFFFF#32 <<< 32)) >>> 32) ==
        0xFFFFFFFF#32 then none
     else some (BitVec.setWidth 32
       ((BitVec.setWidth 64 x ||| (BitVec.setWidth 64 0xFFFFFFFF#32 <<< 32)) >>> 32)).toNat) =
    none := by
  rw [(pack_pair_lo_hi_crp x 0xFFFFFFFF#32).2]; rfl

/-- Unpacked optional `target2` equals `some y.toNat` when `y < d.nNodes`. -/
private theorem crp_opt_some_pack {p : Prob} {c : Cert}
    (hinvP : p.nodes.size = p.header.nNodes.toNat) (hinvC : c.nodesX.size = c.header.nNodesX.toNat)
    (htotLt : p.header.nNodes.toNat + c.header.nNodesX.toNat < 4294967295)
    (x y : UInt32) (hyLt : y.toNat < (⟨p, c⟩ : DagView).nNodes) :
    (if BitVec.setWidth 32
        ((BitVec.setWidth 64 x.toBitVec ||| (BitVec.setWidth 64 y.toBitVec <<< 32)) >>> 32) ==
        0xFFFFFFFF#32 then none
     else some (BitVec.setWidth 32
       ((BitVec.setWidth 64 x.toBitVec |||
         (BitVec.setWidth 64 y.toBitVec <<< 32)) >>> 32)).toNat) =
    some y.toNat := by
  rw [(pack_pair_lo_hi_crp x.toBitVec y.toBitVec).2]
  have hne : (y.toBitVec == 0xFFFFFFFF#32) = false := by
    apply beq_eq_false_iff_ne.mpr; intro hbad
    have h1 : y.toNat = 4294967295 := by
      have := congrArg BitVec.toNat hbad; rwa [UInt32.toNat_toBitVec] at this
    have : (⟨p, c⟩ : DagView).nNodes < 4294967295 := by
      dsimp [DagView.nNodes]; rw [← hinvP, ← hinvC] at htotLt; exact htotLt
    have : y.toNat < (⟨p, c⟩ : DagView).nNodes := hyLt; omega
  rw [hne, UInt32.toNat_toBitVec]; rfl

/-- WP wrapper for calling `cpc_crp_match_rpn` from `cpc_crp_lit_matches`. -/
private theorem wp_call_crp_rpn {Γ : Env} {Q : Post [i64]} {X : XPost} {mx : Mem 64}
    (hMatch : Γ.Has "cpc_crp_match_rpn" cpcCrpMatchRpnSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {vmapOff : Nat} {F : Mem 64 → Prop}
    {vmapPtr nvAndProf rpnP lenBv pairBv : BitVec 64} {rpnO : Nat} {instsX : List (BitVec 64)}
    {aRpn aLen aPair : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c
      ws.state.cur_depth)
    (hnVarsLe : (nvAndProf &&& 0xFFFFFFFF#64).toNat ≤ 0x04000000)
    (hprofLe : (nvAndProf >>> 32).toNat ≤ 2)
    (hvmapPtr : vmapPtr = certPtr + BitVec.ofNat 64 vmapOff)
    (hvmapBnd : vmapOff + 4 * (1 + (nvAndProf &&& 0xFFFFFFFF#64).toNat) ≤ cert.length)
    (hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat,
      vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (⟨p, c⟩ : DagView).nodeSortExt vt.toNat =
        (if (nvAndProf >>> 32).toNat = 0 then .bv 64
         else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (haR : aRpn.val = rpnP) (haL : aLen.val = lenBv) (haP : aPair.val = pairBv)
    (hrP : rpnP = certPtr + BitVec.ofNat 64 rpnO) (hiL : instsX.length = lenBv.toNat)
    (hrB : rpnO + 8 * instsX.length ≤ cert.length)
    (hrBo : bytesOf (t := i64) instsX = (cert.drop rpnO).take (8 * instsX.length))
    (ht1L : (BitVec.setWidth 32 pairBv).toNat < (⟨p, c⟩ : DagView).nNodes)
    (ht1S : (⟨p, c⟩ : DagView).nodeSortExt (BitVec.setWidth 32 pairBv).toNat =
      (if (nvAndProf >>> 32).toNat = 0 then SmtSort.bv 64
       else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (ht2O : ∀ t2,
      (if BitVec.setWidth 32 (pairBv >>> 32) == 0xFFFFFFFF#32 then none
       else some (BitVec.setWidth 32 (pairBv >>> 32)).toNat) = some t2 →
      t2 < (⟨p, c⟩ : DagView).nNodes ∧
      (⟨p, c⟩ : DagView).nodeSortExt t2 =
        (if (nvAndProf >>> 32).toNat = 0 then SmtSort.bv 64
         else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (hmx : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) mx)
    (hk : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
        F) m' →
      (rc = 1#64 → CrpRpnMatchesDag ⟨p, c⟩ (nvAndProf >>> 32).toNat
        (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat) instsX
        (BitVec.setWidth 32 pairBv).toNat
        (if BitVec.setWidth 32 (pairBv >>> 32) == 0xFFFFFFFF#32 then none
         else some (BitVec.setWidth 32 (pairBv >>> 32)).toNat)) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_crp_match_rpn"
      (Arg.var workPtr, aRpn, aLen, Arg.var vmapPtr, Arg.var nvAndProf, aPair, ()) k) mx := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haR, haL, haP]; apply hMatch
  exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, ws, rpnO, vmapOff, instsX, F,
    hctx, hworkFit, hwlLe, hstEq, hnVarsLe, hprofLe, ht1L, ht1S, ht2O,
    hrP, hiL, hrB, hrBo, hvmapPtr, hvmapBnd, hvmapOk, hmx, hk⟩

/-- WP wrapper for single-target `cpc_crp_match_rpn` (`target2 = none`). -/
private theorem wp_call_crp_rpn_none {Γ : Env} {Q : Post [i64]} {X : XPost} {mx : Mem 64}
    (hMatch : Γ.Has "cpc_crp_match_rpn" cpcCrpMatchRpnSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {vmapOff : Nat} {F : Mem 64 → Prop}
    {vmapPtr nvAndProf rpnP lenBv : BitVec 64} {rpnO : Nat} {instsX : List (BitVec 64)}
    {tidU : UInt32} {aRpn aLen aPair : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c
      ws.state.cur_depth)
    (hnVarsLe : (nvAndProf &&& 0xFFFFFFFF#64).toNat ≤ 0x04000000)
    (hprofLe : (nvAndProf >>> 32).toNat ≤ 2)
    (hvmapPtr : vmapPtr = certPtr + BitVec.ofNat 64 vmapOff)
    (hvmapBnd : vmapOff + 4 * (1 + (nvAndProf &&& 0xFFFFFFFF#64).toNat) ≤ cert.length)
    (hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat,
      vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (⟨p, c⟩ : DagView).nodeSortExt vt.toNat =
        (if (nvAndProf >>> 32).toNat = 0 then .bv 64
         else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (haR : aRpn.val = rpnP) (haL : aLen.val = lenBv)
    (haP : aPair.val = (BitVec.setWidth 64 tidU.toBitVec |||
      (BitVec.setWidth 64 0xFFFFFFFF#32 <<< 32)))
    (hrP : rpnP = certPtr + BitVec.ofNat 64 rpnO) (hiL : instsX.length = lenBv.toNat)
    (hrB : rpnO + 8 * instsX.length ≤ cert.length)
    (hrBo : bytesOf (t := i64) instsX = (cert.drop rpnO).take (8 * instsX.length))
    (htL : tidU.toNat < (⟨p, c⟩ : DagView).nNodes)
    (htS : (⟨p, c⟩ : DagView).nodeSortExt tidU.toNat =
      (if (nvAndProf >>> 32).toNat = 0 then SmtSort.bv 64
       else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (hmx : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) mx)
    (hk : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
        F) m' →
      (rc = 1#64 → CrpRpnMatchesDag ⟨p, c⟩ (nvAndProf >>> 32).toNat
        (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
        instsX tidU.toNat none) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_crp_match_rpn"
      (Arg.var workPtr, aRpn, aLen, Arg.var vmapPtr, Arg.var nvAndProf, aPair, ()) k) mx := by
  refine wp_call_crp_rpn hMatch hctx hworkFit hwlLe hstEq hnVarsLe hprofLe hvmapPtr hvmapBnd
    hvmapOk haR haL haP hrP hiL hrB hrBo
    (by rw [(pack_pair_lo_hi_crp tidU.toBitVec 0xFFFFFFFF#32).1]; exact htL)
    (by rw [(pack_pair_lo_hi_crp tidU.toBitVec 0xFFFFFFFF#32).1]; exact htS)
    (fun t2 ht2 => by rw [crp_opt_none_pack] at ht2; cases ht2) hmx fun rc m' h01 hm' hok =>
    hk rc m' h01 hm' fun h1 => by
      have h := hok h1
      rwa [(pack_pair_lo_hi_crp tidU.toBitVec 0xFFFFFFFF#32).1, crp_opt_none_pack,
        UInt32.toNat_toBitVec] at h

/-- WP helper for matching `(e0 == a0 ∧ e1 == a1)` then `(e0 == a1 ∧ e1 == a0)` in pair mode. -/
private theorem wp_crp_lit_pair_try {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hMatch : Γ.Has "cpc_crp_match_rpn" cpcCrpMatchRpnSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen itemPtr vmapPtr
     nvAndProf e1Ptr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {itemOff vmapOff : Nat}
    {insts0 insts1 : List (BitVec 64)} {F Rnr : Mem 64 → Prop}
    {litTid matchFlags eqTidBv wantOpBv : BitVec 32} {nr : NodeRec}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c
      ws.state.cur_depth)
    (hnVarsLe : (nvAndProf &&& 0xFFFFFFFF#64).toNat ≤ 0x04000000)
    (hprofLe : (nvAndProf >>> 32).toNat ≤ 2)
    (hvmapPtr : vmapPtr = certPtr + BitVec.ofNat 64 vmapOff)
    (hvmapBnd : vmapOff + 4 * (1 + (nvAndProf &&& 0xFFFFFFFF#64).toNat) ≤ cert.length)
    (hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat,
      vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (⟨p, c⟩ : DagView).nodeSortExt vt.toNat =
        (if (nvAndProf >>> 32).toNat = 0 then .bv 64
         else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hnbEq : rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes)
    (heqLt : eqTidBv.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? eqTidBv.toNat = some nr)
    (har2 : nr.ar = .inline2) (hopW : nr.op = UInt16.ofNat wantOpBv.toNat)
    (ha0Lt : nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes)
    (ha1Lt : nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes)
    (ha0Sort : (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat =
      (if (nvAndProf >>> 32).toNat = 0 then .bv 64
       else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (ha1Sort : (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat =
      (if (nvAndProf >>> 32).toNat = 0 then .bv 64
       else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (ha0Bv : (rawNodeRec in0 cert eqTidBv.toNat).a0 = nr.a0.toBitVec)
    (ha1Bv : (rawNodeRec in0 cert eqTidBv.toNat).a1 = nr.a1.toBitVec)
    (hhdr : (((matchFlags &&& 1#32) != 0#32) = false ∧ eqTidBv.toNat = litTid.toNat ∧
        UInt16.ofNat wantOpBv.toNat = NodeOp.eq.toUInt16) ∨
      (((matchFlags &&& 1#32) != 0#32) = true ∧
        ((∃ inner, subUnwrapNot? ⟨p, c⟩ litTid.toNat = some inner ∧ inner ≠ noneId ∧
            eqTidBv.toNat = inner.toNat ∧ UInt16.ofNat wantOpBv.toNat = NodeOp.eq.toUInt16) ∨
         (subUnwrapNot? ⟨p, c⟩ litTid.toNat = none ∧ eqTidBv.toNat = litTid.toNat ∧
            UInt16.ofNat wantOpBv.toNat = NodeOp.distinct.toUInt16))))
    (hisPair : (((matchFlags >>> 1) &&& 1#32) != 0#32) = true)
    (he0Ptr : itemPtr + (8 : Val i64) = certPtr + BitVec.ofNat 64 (itemOff + 8 * 1))
    (hlen0Nat : (BitVec.ofNat 64 insts0.length).toNat = insts0.length)
    (he0Bnd : itemOff + 8 * 1 + 8 * insts0.length ≤ cert.length)
    (he0Bytes : bytesOf (t := i64) insts0 =
      (cert.drop (itemOff + 8 * 1)).take (8 * insts0.length))
    (he1Ptr : e1Ptr = certPtr + BitVec.ofNat 64 (itemOff + 8 * (2 + insts0.length)))
    (hlen1Nat : (BitVec.ofNat 64 insts1.length).toNat = insts1.length)
    (he1Bnd : itemOff + 8 * (2 + insts0.length) + 8 * insts1.length ≤ cert.length)
    (he1Bytes : bytesOf (t := i64) insts1 =
      (cert.drop (itemOff + 8 * (2 + insts0.length))).take (8 * insts1.length))
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hmNr : (bytes (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat)
      (rawNodeRec in0 cert eqTidBv.toNat).toBytes ⋆ Rnr) m)
    (herr0 : ∀ m', (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
        F) m' →
      (r = 1#64 → DagAtomMatchesCrpItem ⟨p, c⟩ (nvAndProf >>> 32).toNat
        (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
        ((matchFlags &&& 1#32) != 0#32) (((matchFlags >>> 1) &&& 1#32) != 0#32)
        litTid.toNat insts0 insts1) →
      Q (r, ()) m') :
    wp Γ Q X
      (.group (sig := [[]])
        (fun _ => .cons (fun _ =>
          .let_ ⟨OpCode.add i64,
              (Arg.var (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat), Arg.imm 4, ())⟩
              fun p =>
          .load i32 (Arg.var p.1) fun ld =>
          .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
          .let_ ⟨OpCode.or i64,
              (Arg.var p.1,
               Arg.var (BitVec.ofNat 64 4294967295 <<< OfNat.ofNat 32), ())⟩ fun p =>
          .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_crp_match_rpn"
            (Arg.var workPtr, Arg.var (itemPtr + 8), Arg.var (BitVec.ofNat 64 insts0.length),
             Arg.var vmapPtr, Arg.var nvAndProf, Arg.var p.1, ()) fun p =>
          .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), (Arg.var p.1, Arg.imm 1, ())⟩
              fun p =>
          .jnz (Arg.var p.1)
            (.load i32 (Arg.var (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat)) fun ld =>
             .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
             .let_ ⟨OpCode.or i64,
                 (Arg.var p.1,
                  Arg.var (BitVec.ofNat 64 4294967295 <<< OfNat.ofNat 32), ())⟩ fun p =>
             .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_crp_match_rpn"
               (Arg.var workPtr, Arg.var (e1Ptr, ()).1,
                Arg.var (BitVec.ofNat 64 insts1.length, ()).1,
                Arg.var vmapPtr, Arg.var nvAndProf, Arg.var p.1, ()) fun p =>
             .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                 (Arg.var p.1, Arg.imm 1, ())⟩ fun p =>
             .jnz (Arg.var p.1) (.ret (Arg.imm 1, ())) (.ret (Arg.imm 0, ())))
            (.ret (Arg.imm 0, ()))) .nil)
        fun Js =>
        .load i32 (Arg.var (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat)) fun ld =>
        .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
        .let_ ⟨OpCode.or i64,
            (Arg.var p.1,
             Arg.var (BitVec.ofNat 64 4294967295 <<< OfNat.ofNat 32), ())⟩ fun p =>
        .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_crp_match_rpn"
          (Arg.var workPtr, Arg.var (itemPtr + 8), Arg.var (BitVec.ofNat 64 insts0.length),
           Arg.var vmapPtr, Arg.var nvAndProf, Arg.var p.1, ()) fun p =>
        .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), (Arg.var p.1, Arg.imm 1, ())⟩
            fun p =>
        .jnz (Arg.var p.1)
          (.let_ ⟨OpCode.add i64,
               (Arg.var (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat), Arg.imm 4, ())⟩
               fun p =>
           .load i32 (Arg.var p.1) fun ld =>
           .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
           .let_ ⟨OpCode.or i64,
               (Arg.var p.1,
                Arg.var (BitVec.ofNat 64 4294967295 <<< OfNat.ofNat 32), ())⟩ fun p =>
           .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_crp_match_rpn"
             (Arg.var workPtr, Arg.var (e1Ptr, ()).1,
              Arg.var (BitVec.ofNat 64 insts1.length, ()).1,
              Arg.var vmapPtr, Arg.var nvAndProf, Arg.var p.1, ()) fun p =>
           .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), (Arg.var p.1, Arg.imm 1, ())⟩
               fun p =>
           .jnz (Arg.var p.1) (.ret (Arg.imm 1, ())) (.jump Js.1 ()))
          (.jump Js.1 ())) m := by
  let rawN := rawNodeRec in0 cert eqTidBv.toNat
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have hFocusN : ∀ {mx : Mem 64}, InvMem mx →
      ∃ Rx, (bytes (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat) rawN.toBytes ⋆ Rx) mx :=
    fun {mx} hmx =>
      have hbuf : (cpcBufs true in0Ptr in0 certPtr cert ⋆
          (CpcWork.At workPtr wl remScr ws ⋆ F)) mx := by
        unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hmx (by dsimp [InvMem]; ac_rfl)
      focus_rawNodeRec hdag (by rw [hnbEq]; exact heqLt) hbuf
  refine wp_join_state (fun _ : Unit => ()) (fun _ mx => InvMem mx)
    (fun _ _ mx hmx => ?_) (fun _ hJtry2 => ?_)
  · (try dsimp only [Blocks.get_here])
    obtain ⟨_, hmNr1⟩ := hFocusN hmx
    refine wp_load_bytes_off 4 rfl (by decide) hmNr1 (congrArg (_ + ·) rfl)
      (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide)
      rawN.slice_a1 ?_
    rw [ha1Bv]; c0_hstraight
    refine wp_call_crp_rpn_none hMatch hctx hworkFit hwlLe hstEq hnVarsLe hprofLe hvmapPtr
      hvmapBnd hvmapOk rfl rfl rfl he0Ptr hlen0Nat.symm he0Bnd he0Bytes ha1Lt ha1Sort hmx
      fun rc3 m3 _ hm3 hok3 => ?_
    c0_hstraight; refine wp_jnz_split' (fun hrc3B => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact herr0 m3 hm3)
    have hrc3 : rc3 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc3B; exact hrc3B)
    obtain ⟨_, hmNr3⟩ := hFocusN hm3
    refine wp_load_bytes_zero rfl (by decide) hmNr3 rfl
      (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide)
      rawN.slice_a0 ?_
    rw [ha0Bv]; c0_hstraight
    refine wp_call_crp_rpn_none hMatch hctx hworkFit hwlLe hstEq hnVarsLe hprofLe hvmapPtr
      hvmapBnd hvmapOk rfl rfl rfl he1Ptr hlen1Nat.symm he1Bnd he1Bytes ha0Lt ha0Sort hm3
      fun rc4 m4 _ hm4 hok4 => ?_
    c0_hstraight; refine wp_jnz_split' (fun hrc4B => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact herr0 m4 hm4)
    c0_hfast_nogrp_nobound
    have hrc4 : rc4 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc4B; exact hrc4B)
    refine hQ 1#64 m4 (Or.inr rfl) hm4 fun _ =>
      ⟨eqTidBv.toNat, UInt16.ofNat wantOpBv.toNat, nr, hhdr, heqLt, hnr, har2, hopW,
       ha0Lt, ha1Lt, ha0Sort, ha1Sort, ?_⟩
    change if (((matchFlags >>> 1) &&& 1#32) != 0#32) then _ else _
    simp only [hisPair, ↓reduceIte]; exact Or.inr ⟨hok3 hrc3, hok4 hrc4⟩
  · refine wp_load_bytes_zero rfl (by decide) hmNr rfl
      (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide)
      rawN.slice_a0 ?_
    rw [ha0Bv]; c0_hstraight
    refine wp_call_crp_rpn_none hMatch hctx hworkFit hwlLe hstEq hnVarsLe hprofLe hvmapPtr
      hvmapBnd hvmapOk rfl rfl rfl he0Ptr hlen0Nat.symm he0Bnd he0Bytes ha0Lt ha0Sort hm
      fun rc1 m1 _ hm1 hok1 => ?_
    c0_hstraight; refine wp_jnz_split' (fun hrc1B => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJtry2 () m1 hm1)
    have hrc1 : rc1 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc1B; exact hrc1B)
    obtain ⟨_, hmNr2⟩ := hFocusN hm1
    refine wp_load_bytes_off 4 rfl (by decide) hmNr2 (congrArg (_ + ·) rfl)
      (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide)
      rawN.slice_a1 ?_
    rw [ha1Bv]; c0_hstraight
    refine wp_call_crp_rpn_none hMatch hctx hworkFit hwlLe hstEq hnVarsLe hprofLe hvmapPtr
      hvmapBnd hvmapOk rfl rfl rfl he1Ptr hlen1Nat.symm he1Bnd he1Bytes ha1Lt ha1Sort hm1
      fun rc2 m2 _ hm2 hok2 => ?_
    c0_hstraight; refine wp_jnz_split' (fun hrc2B => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJtry2 () m2 hm2)
    c0_hfast_nogrp_nobound
    have hrc2 : rc2 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc2B; exact hrc2B)
    refine hQ 1#64 m2 (Or.inr rfl) hm2 fun _ =>
      ⟨eqTidBv.toNat, UInt16.ofNat wantOpBv.toNat, nr, hhdr, heqLt, hnr, har2, hopW,
       ha0Lt, ha1Lt, ha0Sort, ha1Sort, ?_⟩
    change if (((matchFlags >>> 1) &&& 1#32) != 0#32) then _ else _
    simp only [hisPair, ↓reduceIte]; exact Or.inl ⟨hok1 hrc1, hok2 hrc2⟩

/-- QBE expression for single-mode constant-zero fallback cases (`a1 == 0 ∧ e0 == a0`,
    `a0 == 0 ∧ e0 == a1`). -/
private noncomputable def crpLitSingleZeroExpr
    (in0Ptr certPtr workPtr itemPtr vmapPtr nvAndProf : Val i64)
    (in0 cert : List UInt8) (eqTidBv : BitVec 32) (insts0 : List (BitVec 64)) :
    Expr Val Cont [i64] :=
  .group (sig := [[]])
    (fun _ => .cons (fun _ =>
      .load i32 (Arg.var (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat)) fun ld =>
      .call (as := [i64, i64, i32, i64, i64]) (bs := [i64]) "cpc_crp_const_matches"
        (Arg.var in0Ptr, Arg.var certPtr, Arg.var ld, Arg.imm 0,
         Arg.var (nvAndProf >>> OfNat.ofNat 32), ()) fun p =>
      .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), (Arg.var p.1, Arg.imm 1, ())⟩ fun p =>
      .jnz (Arg.var p.1)
        (.let_ ⟨OpCode.add i64,
             (Arg.var (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat), Arg.imm 4, ())⟩
             fun p =>
         .load i32 (Arg.var p.1) fun ld =>
         .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
         .let_ ⟨OpCode.or i64,
             (Arg.var p.1,
              Arg.var (BitVec.ofNat 64 4294967295 <<< OfNat.ofNat 32), ())⟩ fun p =>
         .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_crp_match_rpn"
           (Arg.var workPtr, Arg.var (itemPtr + 8, ()).1,
            Arg.var (BitVec.ofNat 64 insts0.length, ()).1, Arg.var vmapPtr,
            Arg.var nvAndProf, Arg.var p.1, ()) fun p =>
         .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), (Arg.var p.1, Arg.imm 1, ())⟩
             fun p =>
         .jnz (Arg.var p.1) (.ret (Arg.imm 1, ())) (.ret (Arg.imm 0, ())))
        (.ret (Arg.imm 0, ()))) .nil)
    fun Js =>
    .let_ ⟨OpCode.add i64,
        (Arg.var (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat), Arg.imm 4, ())⟩ fun p =>
    .load i32 (Arg.var p.1) fun ld =>
    .call (as := [i64, i64, i32, i64, i64]) (bs := [i64]) "cpc_crp_const_matches"
      (Arg.var in0Ptr, Arg.var certPtr, Arg.var ld, Arg.imm 0,
       Arg.var (nvAndProf >>> OfNat.ofNat 32), ()) fun p =>
    .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), (Arg.var p.1, Arg.imm 1, ())⟩ fun p =>
    .jnz (Arg.var p.1)
      (.load i32 (Arg.var (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat)) fun ld =>
       .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
       .let_ ⟨OpCode.or i64,
           (Arg.var p.1,
            Arg.var (BitVec.ofNat 64 4294967295 <<< OfNat.ofNat 32), ())⟩ fun p =>
       .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_crp_match_rpn"
         (Arg.var workPtr, Arg.var (itemPtr + 8, ()).1,
          Arg.var (BitVec.ofNat 64 insts0.length, ()).1, Arg.var vmapPtr,
          Arg.var nvAndProf, Arg.var p.1, ()) fun p =>
       .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), (Arg.var p.1, Arg.imm 1, ())⟩ fun p =>
       .jnz (Arg.var p.1) (.ret (Arg.imm 1, ())) (.jump Js.1 ()))
      (.jump Js.1 ())

/-- WP helper for single-mode zero-side fallback cases
    (`a1 == 0 ∧ e0 == a0`, `a0 == 0 ∧ e0 == a1`). -/
private theorem wp_crp_lit_single_zero {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hMatch : Γ.Has "cpc_crp_match_rpn" cpcCrpMatchRpnSpec)
    (hConst : Γ.Has "cpc_crp_const_matches" cpcCrpConstMatchesSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen itemPtr vmapPtr
     nvAndProf : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {itemOff vmapOff : Nat}
    {insts0 insts1 : List (BitVec 64)} {F : Mem 64 → Prop}
    {litTid matchFlags eqTidBv wantOpBv : BitVec 32} {nr : NodeRec}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c
      ws.state.cur_depth)
    (hnVarsLe : (nvAndProf &&& 0xFFFFFFFF#64).toNat ≤ 0x04000000)
    (hprofLe : (nvAndProf >>> 32).toNat ≤ 2)
    (hvmapPtr : vmapPtr = certPtr + BitVec.ofNat 64 vmapOff)
    (hvmapBnd : vmapOff + 4 * (1 + (nvAndProf &&& 0xFFFFFFFF#64).toNat) ≤ cert.length)
    (hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat,
      vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (⟨p, c⟩ : DagView).nodeSortExt vt.toNat =
        (if (nvAndProf >>> 32).toNat = 0 then .bv 64
         else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hnbEq : rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes)
    (heqLt : eqTidBv.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? eqTidBv.toNat = some nr)
    (har2 : nr.ar = .inline2) (hopW : nr.op = UInt16.ofNat wantOpBv.toNat)
    (ha0Lt : nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes)
    (ha1Lt : nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes)
    (ha0Sort : (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat =
      (if (nvAndProf >>> 32).toNat = 0 then .bv 64
       else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (ha1Sort : (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat =
      (if (nvAndProf >>> 32).toNat = 0 then .bv 64
       else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (ha0Bv : (rawNodeRec in0 cert eqTidBv.toNat).a0 = nr.a0.toBitVec)
    (ha1Bv : (rawNodeRec in0 cert eqTidBv.toNat).a1 = nr.a1.toBitVec)
    (hhdr : (((matchFlags &&& 1#32) != 0#32) = false ∧ eqTidBv.toNat = litTid.toNat ∧
        UInt16.ofNat wantOpBv.toNat = NodeOp.eq.toUInt16) ∨
      (((matchFlags &&& 1#32) != 0#32) = true ∧
        ((∃ inner, subUnwrapNot? ⟨p, c⟩ litTid.toNat = some inner ∧ inner ≠ noneId ∧
            eqTidBv.toNat = inner.toNat ∧ UInt16.ofNat wantOpBv.toNat = NodeOp.eq.toUInt16) ∨
         (subUnwrapNot? ⟨p, c⟩ litTid.toNat = none ∧ eqTidBv.toNat = litTid.toNat ∧
            UInt16.ofNat wantOpBv.toNat = NodeOp.distinct.toUInt16))))
    (hisSingle : (((matchFlags >>> 1) &&& 1#32) != 0#32) = false)
    (he0Ptr : itemPtr + (8 : Val i64) = certPtr + BitVec.ofNat 64 (itemOff + 8 * 1))
    (hlen0Nat : (BitVec.ofNat 64 insts0.length).toNat = insts0.length)
    (he0Bnd : itemOff + 8 * 1 + 8 * insts0.length ≤ cert.length)
    (he0Bytes : bytesOf (t := i64) insts0 =
      (cert.drop (itemOff + 8 * 1)).take (8 * insts0.length))
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (herr0 : ∀ m', (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
        F) m' →
      (r = 1#64 → DagAtomMatchesCrpItem ⟨p, c⟩ (nvAndProf >>> 32).toNat
        (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
        ((matchFlags &&& 1#32) != 0#32) (((matchFlags >>> 1) &&& 1#32) != 0#32)
        litTid.toNat insts0 insts1) →
      Q (r, ()) m') :
    wp Γ Q X (crpLitSingleZeroExpr in0Ptr certPtr workPtr itemPtr vmapPtr nvAndProf
      in0 cert eqTidBv insts0) m := by
  let rawN := rawNodeRec in0 cert eqTidBv.toNat
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have hFocusN : ∀ {mx : Mem 64}, InvMem mx →
      ∃ Rx, (bytes (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat) rawN.toBytes ⋆ Rx) mx :=
    fun {mx} hmx =>
      have hbuf : (cpcBufs true in0Ptr in0 certPtr cert ⋆
          (CpcWork.At workPtr wl remScr ws ⋆ F)) mx := by
        unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hmx (by dsimp [InvMem]; ac_rfl)
      focus_rawNodeRec hdag (by rw [hnbEq]; exact heqLt) hbuf
  refine wp_join_state (fun _ : Unit => ()) (fun _ mx => InvMem mx)
    (fun _ _ mS3 hmS3 => ?_) (fun _ hJcase4 => ?_)
  · (try dsimp only [Blocks.get_here])
    obtain ⟨_, hmNrS3⟩ := hFocusN hmS3
    refine wp_load_bytes_zero rfl (by decide) hmNrS3 rfl
      (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide)
      rawN.slice_a0 ?_
    rw [ha0Bv]; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hConst
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes,
      CpcWork.At workPtr wl remScr ws ⋆ F,
      hctx, ha0Lt, by decide, hprofLe, ha0Sort,
      sep_cast hmS3 (by dsimp [InvMem]; ac_rfl), fun rC4 _ hrC4Ok => ?_⟩
    c0_hstraight; refine wp_jnz_split' (fun hrC4B => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact herr0 mS3 hmS3)
    have hrC4 : rC4 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrC4B; exact hrC4B)
    have hc4Ok := crp_const_zero_any_vmap
      (vmapTids := auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
      (hrC4Ok hrC4)
    obtain ⟨_, hmNrS3'⟩ := hFocusN hmS3
    refine wp_load_bytes_off 4 rfl (by decide) hmNrS3' (congrArg (_ + ·) rfl)
      (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide)
      rawN.slice_a1 ?_
    rw [ha1Bv]; c0_hstraight
    refine wp_call_crp_rpn_none hMatch hctx hworkFit hwlLe hstEq hnVarsLe hprofLe hvmapPtr
      hvmapBnd hvmapOk rfl rfl rfl he0Ptr hlen0Nat.symm he0Bnd he0Bytes ha1Lt ha1Sort hmS3
      fun rM4 mS4 _ hmS4 hokM4 => ?_
    c0_hstraight; refine wp_jnz_split' (fun hrM4B => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact herr0 mS4 hmS4)
    c0_hfast_nogrp_nobound
    have hrM4 : rM4 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrM4B; exact hrM4B)
    refine hQ 1#64 mS4 (Or.inr rfl) hmS4 fun _ =>
      ⟨eqTidBv.toNat, UInt16.ofNat wantOpBv.toNat, nr, hhdr, heqLt, hnr, har2, hopW,
       ha0Lt, ha1Lt, ha0Sort, ha1Sort, ?_⟩
    change if (((matchFlags >>> 1) &&& 1#32) != 0#32) then _ else _
    simp only [hisSingle, Bool.false_eq_true, ↓reduceIte]
    exact Or.inr (Or.inr (Or.inr ⟨hc4Ok, hokM4 hrM4⟩))
  · obtain ⟨_, hmNrS2⟩ := hFocusN hm
    refine wp_load_bytes_off 4 rfl (by decide) hmNrS2 (congrArg (_ + ·) rfl)
      (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide)
      rawN.slice_a1 ?_
    rw [ha1Bv]; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hConst
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes,
      CpcWork.At workPtr wl remScr ws ⋆ F,
      hctx, ha1Lt, by decide, hprofLe, ha1Sort,
      sep_cast hm (by ac_rfl), fun rC3 _ hrC3Ok => ?_⟩
    c0_hstraight; refine wp_jnz_split' (fun hrC3B => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJcase4 () m hm)
    have hrC3 : rC3 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrC3B; exact hrC3B)
    have hc3Ok := crp_const_zero_any_vmap
      (vmapTids := auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
      (hrC3Ok hrC3)
    obtain ⟨_, hmNrS2'⟩ := hFocusN hm
    refine wp_load_bytes_zero rfl (by decide) hmNrS2' rfl
      (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide)
      rawN.slice_a0 ?_
    rw [ha0Bv]; c0_hstraight
    refine wp_call_crp_rpn_none hMatch hctx hworkFit hwlLe hstEq hnVarsLe hprofLe hvmapPtr
      hvmapBnd hvmapOk rfl rfl rfl he0Ptr hlen0Nat.symm he0Bnd he0Bytes ha0Lt ha0Sort hm
      fun rM3 mS3 _ hmS3 hokM3 => ?_
    c0_hstraight; refine wp_jnz_split' (fun hrM3B => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJcase4 () mS3 hmS3)
    c0_hfast_nogrp_nobound
    have hrM3 : rM3 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrM3B; exact hrM3B)
    refine hQ 1#64 mS3 (Or.inr rfl) hmS3 fun _ =>
      ⟨eqTidBv.toNat, UInt16.ofNat wantOpBv.toNat, nr, hhdr, heqLt, hnr, har2, hopW,
       ha0Lt, ha1Lt, ha0Sort, ha1Sort, ?_⟩
    change if (((matchFlags >>> 1) &&& 1#32) != 0#32) then _ else _
    simp only [hisSingle, Bool.false_eq_true, ↓reduceIte]
    exact Or.inr (Or.inr (Or.inl ⟨hc3Ok, hokM3 hrM3⟩))

/-- WP helper for single-mode matching (`sub(a0, a1)`, `sub(a1, a0)`, and zero-side fallbacks). -/
private theorem wp_crp_lit_single {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hMatch : Γ.Has "cpc_crp_match_rpn" cpcCrpMatchRpnSpec)
    (hConst : Γ.Has "cpc_crp_const_matches" cpcCrpConstMatchesSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen itemPtr vmapPtr
     nvAndProf : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {itemOff vmapOff : Nat}
    {insts0 insts1 : List (BitVec 64)} {F Rnr : Mem 64 → Prop}
    {litTid matchFlags eqTidBv wantOpBv : BitVec 32} {nr : NodeRec}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hinvP : p.nodes.size = p.header.nNodes.toNat)
    (hinvC : c.nodesX.size = c.header.nNodesX.toNat)
    (htotLt : p.header.nNodes.toNat + c.header.nNodesX.toNat < 4294967295)
    (hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c
      ws.state.cur_depth)
    (hnVarsLe : (nvAndProf &&& 0xFFFFFFFF#64).toNat ≤ 0x04000000)
    (hprofLe : (nvAndProf >>> 32).toNat ≤ 2)
    (hvmapPtr : vmapPtr = certPtr + BitVec.ofNat 64 vmapOff)
    (hvmapBnd : vmapOff + 4 * (1 + (nvAndProf &&& 0xFFFFFFFF#64).toNat) ≤ cert.length)
    (hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat,
      vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (⟨p, c⟩ : DagView).nodeSortExt vt.toNat =
        (if (nvAndProf >>> 32).toNat = 0 then .bv 64
         else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hnbEq : rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes)
    (heqLt : eqTidBv.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? eqTidBv.toNat = some nr)
    (har2 : nr.ar = .inline2) (hopW : nr.op = UInt16.ofNat wantOpBv.toNat)
    (ha0Lt : nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes)
    (ha1Lt : nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes)
    (ha0Sort : (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat =
      (if (nvAndProf >>> 32).toNat = 0 then .bv 64
       else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (ha1Sort : (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat =
      (if (nvAndProf >>> 32).toNat = 0 then .bv 64
       else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (ha0Bv : (rawNodeRec in0 cert eqTidBv.toNat).a0 = nr.a0.toBitVec)
    (ha1Bv : (rawNodeRec in0 cert eqTidBv.toNat).a1 = nr.a1.toBitVec)
    (hhdr : (((matchFlags &&& 1#32) != 0#32) = false ∧ eqTidBv.toNat = litTid.toNat ∧
        UInt16.ofNat wantOpBv.toNat = NodeOp.eq.toUInt16) ∨
      (((matchFlags &&& 1#32) != 0#32) = true ∧
        ((∃ inner, subUnwrapNot? ⟨p, c⟩ litTid.toNat = some inner ∧ inner ≠ noneId ∧
            eqTidBv.toNat = inner.toNat ∧ UInt16.ofNat wantOpBv.toNat = NodeOp.eq.toUInt16) ∨
         (subUnwrapNot? ⟨p, c⟩ litTid.toNat = none ∧ eqTidBv.toNat = litTid.toNat ∧
            UInt16.ofNat wantOpBv.toNat = NodeOp.distinct.toUInt16))))
    (hisSingle : (((matchFlags >>> 1) &&& 1#32) != 0#32) = false)
    (he0Ptr : itemPtr + (8 : Val i64) = certPtr + BitVec.ofNat 64 (itemOff + 8 * 1))
    (hlen0Nat : (BitVec.ofNat 64 insts0.length).toNat = insts0.length)
    (he0Bnd : itemOff + 8 * 1 + 8 * insts0.length ≤ cert.length)
    (he0Bytes : bytesOf (t := i64) insts0 =
      (cert.drop (itemOff + 8 * 1)).take (8 * insts0.length))
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hmNr : (bytes (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat)
      (rawNodeRec in0 cert eqTidBv.toNat).toBytes ⋆ Rnr) m)
    (herr0 : ∀ m', (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
        F) m' →
      (r = 1#64 → DagAtomMatchesCrpItem ⟨p, c⟩ (nvAndProf >>> 32).toNat
        (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
        ((matchFlags &&& 1#32) != 0#32) (((matchFlags >>> 1) &&& 1#32) != 0#32)
        litTid.toNat insts0 insts1) →
      Q (r, ()) m') :
    wp Γ Q X
      (.load i32 (Arg.var (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat)) fun ld =>
       .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p0 =>
       .let_ ⟨OpCode.add i64,
           (Arg.var (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat), Arg.imm 4, ())⟩ fun p1 =>
       .load i32 (Arg.var p1.1) fun ld =>
       .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p2 =>
       .let_ ⟨OpCode.shl i64, (Arg.var p2.1, Arg.imm 32, ())⟩ fun p3 =>
       .let_ ⟨OpCode.or i64, (Arg.var p0.1, Arg.var p3.1, ())⟩ fun p =>
       .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_crp_match_rpn"
         (Arg.var workPtr, Arg.var (itemPtr + 8, ()).1,
          Arg.var (BitVec.ofNat 64 insts0.length, ()).1,
          Arg.var vmapPtr, Arg.var nvAndProf, Arg.var p.1, ()) fun p =>
       .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), (Arg.var p.1, Arg.imm 1, ())⟩ fun p =>
       .jnz (Arg.var p.1) (.ret (Arg.imm 1, ()))
         (.let_ ⟨OpCode.add i64,
              (Arg.var (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat), Arg.imm 4, ())⟩
              fun p =>
          .load i32 (Arg.var p.1) fun ld =>
          .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
          .load i32 (Arg.var (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat)) fun ld =>
          .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p4 =>
          .let_ ⟨OpCode.shl i64, (Arg.var p4.1, Arg.imm 32, ())⟩ fun p5 =>
          .let_ ⟨OpCode.or i64, (Arg.var p.1, Arg.var p5.1, ())⟩ fun p =>
          .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_crp_match_rpn"
            (Arg.var workPtr, Arg.var (itemPtr + 8, ()).1,
             Arg.var (BitVec.ofNat 64 insts0.length, ()).1,
             Arg.var vmapPtr, Arg.var nvAndProf, Arg.var p.1, ()) fun p =>
          .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), (Arg.var p.1, Arg.imm 1, ())⟩
              fun p =>
          .jnz (Arg.var p.1) (.ret (Arg.imm 1, ()))
            (crpLitSingleZeroExpr in0Ptr certPtr workPtr itemPtr vmapPtr nvAndProf
              in0 cert eqTidBv insts0))) m := by
  let rawN := rawNodeRec in0 cert eqTidBv.toNat
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have hFocusN : ∀ {mx : Mem 64}, InvMem mx →
      ∃ Rx, (bytes (rawNodeAddr in0Ptr certPtr in0 cert eqTidBv.toNat) rawN.toBytes ⋆ Rx) mx :=
    fun {mx} hmx =>
      have hbuf : (cpcBufs true in0Ptr in0 certPtr cert ⋆
          (CpcWork.At workPtr wl remScr ws ⋆ F)) mx := by
        unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hmx (by dsimp [InvMem]; ac_rfl)
      focus_rawNodeRec hdag (by rw [hnbEq]; exact heqLt) hbuf
  refine wp_load_bytes_zero rfl (by decide) hmNr rfl
    (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide) rawN.slice_a0 ?_
  c0_hstraight
  refine wp_load_bytes_off 4 rfl (by decide) hmNr (congrArg (_ + ·) rfl)
    (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide) rawN.slice_a1 ?_
  rw [ha0Bv, ha1Bv]; c0_hstraight
  refine wp_call_crp_rpn hMatch hctx hworkFit hwlLe hstEq hnVarsLe hprofLe hvmapPtr hvmapBnd
    hvmapOk (pairBv := BitVec.setWidth 64 nr.a0.toBitVec |||
      (BitVec.setWidth 64 nr.a1.toBitVec <<< 32))
    rfl rfl rfl he0Ptr hlen0Nat.symm he0Bnd he0Bytes
    (by rw [(pack_pair_lo_hi_crp nr.a0.toBitVec nr.a1.toBitVec).1]; exact ha0Lt)
    (by rw [(pack_pair_lo_hi_crp nr.a0.toBitVec nr.a1.toBitVec).1]; exact ha0Sort)
    (fun t2 ht2 => by
      rw [crp_opt_some_pack hinvP hinvC htotLt nr.a0 nr.a1 ha1Lt, Option.some.injEq] at ht2
      subst ht2; exact ⟨ha1Lt, ha1Sort⟩) hm
    fun rS1 mS1 _ hmS1 hokS1 => ?_
  c0_hstraight; refine wp_jnz_split'
    (fun hrS1B => by
      c0_hfast_nogrp_nobound
      have hrS1 : rS1 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrS1B; exact hrS1B)
      have h1 := hokS1 hrS1
      rw [(pack_pair_lo_hi_crp nr.a0.toBitVec nr.a1.toBitVec).1,
        crp_opt_some_pack hinvP hinvC htotLt nr.a0 nr.a1 ha1Lt, UInt32.toNat_toBitVec] at h1
      refine hQ 1#64 mS1 (Or.inr rfl) hmS1 fun _ =>
        ⟨eqTidBv.toNat, UInt16.ofNat wantOpBv.toNat, nr, hhdr, heqLt, hnr, har2, hopW,
         ha0Lt, ha1Lt, ha0Sort, ha1Sort, ?_⟩
      change if (((matchFlags >>> 1) &&& 1#32) != 0#32) then _ else _
      simp only [hisSingle, Bool.false_eq_true, ↓reduceIte]; exact Or.inl h1)
    (fun _ => ?_)
  obtain ⟨_, hmNrS1⟩ := hFocusN hmS1
  refine wp_load_bytes_off 4 rfl (by decide) hmNrS1 (congrArg (_ + ·) rfl)
    (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide) rawN.slice_a1 ?_
  c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmNrS1 rfl
    (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide) rawN.slice_a0 ?_
  rw [ha0Bv, ha1Bv]; c0_hstraight
  refine wp_call_crp_rpn hMatch hctx hworkFit hwlLe hstEq hnVarsLe hprofLe hvmapPtr hvmapBnd
    hvmapOk (pairBv := BitVec.setWidth 64 nr.a1.toBitVec |||
      (BitVec.setWidth 64 nr.a0.toBitVec <<< 32))
    rfl rfl rfl he0Ptr hlen0Nat.symm he0Bnd he0Bytes
    (by rw [(pack_pair_lo_hi_crp nr.a1.toBitVec nr.a0.toBitVec).1]; exact ha1Lt)
    (by rw [(pack_pair_lo_hi_crp nr.a1.toBitVec nr.a0.toBitVec).1]; exact ha1Sort)
    (fun t2 ht2 => by
      rw [crp_opt_some_pack hinvP hinvC htotLt nr.a1 nr.a0 ha0Lt, Option.some.injEq] at ht2
      subst ht2; exact ⟨ha0Lt, ha0Sort⟩) hmS1
    fun rS2 mS2 _ hmS2 hokS2 => ?_
  c0_hstraight; refine wp_jnz_split'
    (fun hrS2B => by
      c0_hfast_nogrp_nobound
      have hrS2 : rS2 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrS2B; exact hrS2B)
      have h1 := hokS2 hrS2
      rw [(pack_pair_lo_hi_crp nr.a1.toBitVec nr.a0.toBitVec).1,
        crp_opt_some_pack hinvP hinvC htotLt nr.a1 nr.a0 ha0Lt, UInt32.toNat_toBitVec] at h1
      refine hQ 1#64 mS2 (Or.inr rfl) hmS2 fun _ =>
        ⟨eqTidBv.toNat, UInt16.ofNat wantOpBv.toNat, nr, hhdr, heqLt, hnr, har2, hopW,
         ha0Lt, ha1Lt, ha0Sort, ha1Sort, ?_⟩
      change if (((matchFlags >>> 1) &&& 1#32) != 0#32) then _ else _
      simp only [hisSingle, Bool.false_eq_true, ↓reduceIte]; exact Or.inr (Or.inl h1))
    (fun _ => ?_)
  exact wp_crp_lit_single_zero hMatch hConst hctx hworkFit hwlLe hstEq hnVarsLe hprofLe hvmapPtr
    hvmapBnd hvmapOk hdag hnbEq heqLt hnr har2 hopW ha0Lt ha1Lt ha0Sort ha1Sort ha0Bv ha1Bv hhdr
    hisSingle he0Ptr hlen0Nat he0Bnd he0Bytes hmS2 herr0 hQ

/-- WP correctness theorem for `cpc_crp_lit_matches`. -/
public theorem cpc_crp_lit_matches_wp (Γ : Env)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hMatch : Γ.Has "cpc_crp_match_rpn" cpcCrpMatchRpnSpec)
    (hConst : Γ.Has "cpc_crp_const_matches" cpcCrpConstMatchesSpec) :
    ∀ xs m Q X, cpcCrpLitMatchesSpec xs m Q X → Func.wp Γ cpc_crp_lit_matches_body xs m Q X := by
  rintro ⟨workPtr, litTid, matchFlags, itemPtr, vmapPtr, nvAndProf, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, itemOff, vmapOff, insts0, insts1, F,
     hctx, hworkFit, hwlLe, hstEq, hnVarsLe, hprofLe, hlitLt, hinsts0Pos, hinsts1Pos,
     hitemPtr, hitemBnd, hitemBytes, hvmapPtr, hvmapBnd, hvmapOk, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff
  let nVars := (nvAndProf &&& 0xFFFFFFFF#64).toNat
  let prof := (nvAndProf >>> 32).toNat
  let wantSort : SmtSort := if prof = 0 then .bv 64 else if prof = 1 then .int else .real
  let wantDiseq := (matchFlags &&& 1#32) != 0#32
  let isPair := ((matchFlags >>> 1) &&& 1#32) != 0#32
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have herr0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hm
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have hnbEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp [d, DagView.nNodes]
    simp only [← hinv.2.2.1, ← hinv.2.2.2.1,
      hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have haNodesSz : allNodes.size = d.nNodes :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnodePack := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, hmSt0⟩ := cpcWork_state_sep_crp hm
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmIn0Cert0 : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr wl remScr ws ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmBufs0 : (cpcBufs true in0Ptr in0 certPtr cert ⋆
      (CpcWork.At workPtr wl remScr ws ⋆ F)) m := by
    unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hm (by ac_rfl)
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  unfold Func.wp cpc_crp_lit_matches_body
  refine wp_load_state_0 hmSt0 rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  c0_hstraight; rw [hstIn0, hstCert]
  refine wp_join_same (ts := [i32, i32])
    (fun (eqTidBv, wantOpBv, ()) =>
      eqTidBv.toNat < d.nNodes ∧
      (wantOpBv = 13#32 ∨ wantOpBv = 14#32) ∧
      ((wantDiseq = false ∧ eqTidBv.toNat = litTid.toNat ∧
          UInt16.ofNat wantOpBv.toNat = NodeOp.eq.toUInt16) ∨
       (wantDiseq = true ∧
         ((∃ inner, subUnwrapNot? d litTid.toNat = some inner ∧ inner ≠ noneId ∧
             eqTidBv.toNat = inner.toNat ∧ UInt16.ofNat wantOpBv.toNat = NodeOp.eq.toUInt16) ∨
          (subUnwrapNot? d litTid.toNat = none ∧ eqTidBv.toNat = litTid.toNat ∧
             UInt16.ofNat wantOpBv.toNat = NodeOp.distinct.toUInt16)))))
    (fun _ ⟨eqTidBv, wantOpBv, ⟨⟩⟩ ⟨heqLt, hwantOp34, hhdr⟩ => ?_)
    (fun _ hJhdr => ?_)
  · rcases nodeRec?_some_of_lt_crp heqLt with ⟨nr, hnr⟩
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
    refine ⟨true, in0, cert, _, hdag, by rw [hnbEq]; exact heqLt, hmBufs0, ?_⟩
    obtain ⟨_, hmNr⟩ := focus_rawNodeRec hdag (by rw [hnbEq]; exact heqLt) hmBufs0
    let rawN := rawNodeRec in0 cert eqTidBv.toNat; c0_hstraight
    refine wp_load_bytes_off 8 rfl (by decide) hmNr (congrArg (_ + ·) rfl)
      (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide)
      rawN.slice_op_ar ?_
    c0_hstraight; refine wp_jnz_err_crp herr0M fun hopArB => ?_
    rcases crp_eq_node_props hctx heqLt hnr hwantOp34
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hopArB; exact hopArB)) with
      ⟨har2, hopW, hopDisj, ha0Lt, ha1Lt, ha0Bv, ha1Bv⟩
    refine wp_ternary3_u64_crp 0 1 0x0000000300000040#64 0x0000000100000000#64
      0x0000000200000000#64 fun _ wantSp hwantSp => ?_
    dsimp only [Blocks.get_here]; change wantSp = crpWantSpack prof at hwantSp
    refine wp_load_bytes_zero rfl (by decide) hmNr rfl
      (by rw [rawN.toBytes_length]; decide) (by rw [rawN.toBytes_length]; decide) rawN.slice_a0 ?_
    have hnp0 := hnodePack nr.a0.toNat (by rw [haNodesSz]; exact ha0Lt)
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSpack
    refine ⟨true, in0, cert, _, hdag, by rw [ha0Bv, hnbEq]; exact ha0Lt,
      by rw [ha0Bv]; exact hnp0.1, hmBufs0, ?_⟩
    rw [ha0Bv]; c0_hstraight; refine wp_jnz_err_crp herr0M fun hspOkB => ?_
    have hspEq : rawNodeSpack in0 cert nr.a0.toNat = crpWantSpack prof := by
      rw [← hwantSp]; exact bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hspOkB; exact hspOkB)
    have ha0Sort : d.nodeSortExt nr.a0.toNat = wantSort := by
      have h0 := hnp0.2.2; rw [hspEq] at h0; exact crp_sort_of_wantSpack hprofLe h0
    have ha1Sort : d.nodeSortExt nr.a1.toNat = wantSort :=
      (eq_distinct_rhs_sort hctx heqLt hnr har2 hopDisj).trans ha0Sort
    let itemWs : List (BitVec 64) :=
      if isPair then (BitVec.ofNat 64 insts0.length :: insts0) ++
        (BitVec.ofNat 64 insts1.length :: insts1)
      else BitVec.ofNat 64 insts0.length :: insts0
    change itemOff + 8 * itemWs.length ≤ cert.length at hitemBnd
    change bytesOf (t := i64) itemWs = (cert.drop itemOff).take (8 * itemWs.length) at hitemBytes
    have hitemWsLen : itemWs.length =
        if isPair then 2 + insts0.length + insts1.length else 1 + insts0.length := by
      dsimp [itemWs]; split <;> simp <;> omega
    have hitemWsPos : 1 + insts0.length ≤ itemWs.length := by
      rw [hitemWsLen]; split <;> omega
    have hitemWs0 : 1 ≤ itemWs.length := by omega
    have hitem0Eq : itemWs[0]'hitemWs0 = BitVec.ofNat 64 insts0.length := by
      dsimp [itemWs]; split <;> rfl
    have hinsts0Lt64 : insts0.length < 2 ^ 64 := by omega
    c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
    refine ⟨certPtr, cert, itemOff, _, hitemPtr, hcertFit,
      by change itemOff + 0 + 8 ≤ _; omega, hmCert0, ?_⟩
    rw [show itemOff + (0 : Val i64).toNat = itemOff + 8 * 0 by rfl,
      auxRd64_slice_i64_crp hitemBnd hitemBytes hitemWs0, hitem0Eq]
    have hlen0Nat : (BitVec.ofNat 64 insts0.length).toNat = insts0.length :=
      bv64_ofNat_toNat_of_lt hinsts0Lt64
    have he0Sub := bytesOf64_subslice_crp hitemBnd hitemBytes 1 insts0.length hitemWsPos
    have he0Eq : (itemWs.drop 1).take insts0.length = insts0 := by
      dsimp [itemWs]; split <;> simp
    rw [he0Eq] at he0Sub
    have he0Ptr : itemPtr + (8 : Val i64) = certPtr + BitVec.ofNat 64 (itemOff + 8 * 1) := by
      rw [hitemPtr]; change _ + BitVec.ofNat 64 8 = _; rw [ptr_add_ofNat_assoc]
    c0_hstraight; refine wp_jnz_split' (fun hisPairB => ?_) (fun hisSingleB => ?_)
    · -- `is_pair == 1u`
      have hisPair : isPair = true := by
        dsimp [isPair]; apply bne_iff_ne.mpr
        have h1 : ((matchFlags >>> 1) &&& 1#32) = 1#32 :=
          of_decide_eq_true (by dsimp [Arg.val] at hisPairB; exact hisPairB)
        rw [h1]; decide
      have hitemPairLen : itemWs.length = 2 + insts0.length + insts1.length := by
        simp [hitemWsLen, hisPair]
      have hinsts1Lt64 : insts1.length < 2 ^ 64 := by omega
      have hoff1Nat : (((1 : Val i64) + BitVec.ofNat 64 insts0.length) <<<
          (OfNat.ofNat 3 : Nat)).toNat = 8 * (1 + insts0.length) := by
        change ((1#64 + BitVec.ofNat 64 insts0.length) <<< (3 : Nat)).toNat = _
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          hlen0Nat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hidx1Lt : 1 + insts0.length < itemWs.length := by omega
      have hitem1Eq : itemWs[1 + insts0.length]'hidx1Lt = BitVec.ofNat 64 insts1.length := by
        have hEqL : itemWs = (BitVec.ofNat 64 insts0.length :: insts0) ++
            (BitVec.ofNat 64 insts1.length :: insts1) := by simp [itemWs, hisPair]
        simp only [hEqL]; exact getElem_pair_len1_crp insts0 insts1 _
      c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
      refine ⟨certPtr, cert, itemOff, _, hitemPtr, hcertFit,
        by rw [hoff1Nat]; omega, hmCert0, ?_⟩
      rw [hoff1Nat, auxRd64_slice_i64_crp hitemBnd hitemBytes hidx1Lt, hitem1Eq]
      have hlen1Nat : (BitVec.ofNat 64 insts1.length).toNat = insts1.length :=
        bv64_ofNat_toNat_of_lt hinsts1Lt64
      have he1Sub := bytesOf64_subslice_crp hitemBnd hitemBytes (2 + insts0.length) insts1.length
        (by omega)
      have he1Eq : (itemWs.drop (2 + insts0.length)).take insts1.length = insts1 := by
        have hEqL : itemWs = (BitVec.ofNat 64 insts0.length :: insts0) ++
            (BitVec.ofNat 64 insts1.length :: insts1) := by simp [itemWs, hisPair]
        rw [hEqL]; exact drop_take_pair_second_crp insts0 insts1 _
      rw [he1Eq] at he1Sub
      have he1Ptr : itemPtr +
          (((1 : Val i64) + BitVec.ofNat 64 insts0.length) <<< (OfNat.ofNat 3 : Nat)) +
          (8 : Val i64) =
          certPtr + BitVec.ofNat 64 (itemOff + 8 * (2 + insts0.length)) := by
        have hoff1Bv : (((1 : Val i64) + BitVec.ofNat 64 insts0.length) <<<
            (OfNat.ofNat 3 : Nat)) = BitVec.ofNat 64 (8 * (1 + insts0.length)) := by
          apply BitVec.eq_of_toNat_eq
          rw [hoff1Nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hitemPtr, hoff1Bv, ptr_add_ofNat_assoc]; change _ + BitVec.ofNat 64 8 = _
        rw [ptr_add_ofNat_assoc]; congr 1; congr 1; omega
      c0_hstraight
      exact wp_crp_lit_pair_try hMatch hctx hworkFit hwlLe hstEq hnVarsLe hprofLe hvmapPtr hvmapBnd
        hvmapOk hdag hnbEq heqLt hnr har2 hopW ha0Lt ha1Lt ha0Sort ha1Sort ha0Bv ha1Bv hhdr
        hisPair he0Ptr hlen0Nat (by omega) he0Sub.2 he1Ptr hlen1Nat (by omega) he1Sub.2
        hm hmNr herr0 hQ
    · -- `is_pair != 1u` (`isPair = false`)
      have hisSingle : isPair = false := by
        dsimp [isPair]; apply Bool.eq_false_iff.mpr; intro hbad
        have hne0 := bne_iff_ne.mp hbad
        have hle1 : ((matchFlags >>> 1) &&& 1#32).toNat < 2 := by
          rw [BitVec.toNat_and]; change _ &&& (2 ^ 1 - 1) < 2
          rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
        have hne0N : ((matchFlags >>> 1) &&& 1#32).toNat ≠ 0 :=
          fun h => hne0 (BitVec.eq_of_toNat_eq h)
        exact of_decide_eq_false (by dsimp [Arg.val] at hisSingleB; exact hisSingleB)
          (BitVec.eq_of_toNat_eq (by change ((matchFlags >>> 1) &&& 1#32).toNat = 1; omega))
      exact wp_crp_lit_single hMatch hConst hctx hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by
          have h := hdagC.2.2.2.2
          change rawNodeBound true in0 cert < 4294967295 at h
          rw [hnbEq] at h; dsimp [d, DagView.nNodes] at h
          rwa [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1] at h)
        hworkFit hwlLe hstEq hnVarsLe hprofLe hvmapPtr hvmapBnd hvmapOk hdag hnbEq
        heqLt hnr har2 hopW ha0Lt ha1Lt ha0Sort ha1Sort ha0Bv ha1Bv hhdr hisSingle
        he0Ptr hlen0Nat (by omega) he0Sub.2 hm hmNr herr0 hQ
  · step_crp_lit_unwrap matchFlags, wantDiseq, litTid, hlitLt, hUnwrap, wfMode, in0, cert, p, rom,
      c, allSorts, allSyms, allNodes, hctx, hmIn0Cert0, d, hJhdr

#assert_std3 cpc_crp_lit_matches_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
