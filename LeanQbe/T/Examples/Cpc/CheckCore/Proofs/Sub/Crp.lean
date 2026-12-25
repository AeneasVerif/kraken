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
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Native.Std3Guard

/-!
# Shared `CRP1` (`Bv64` + `Int`/`Real`) Sub-Checker WP Proofs (`Cpc.CheckCore.Proofs.Sub.Crp`)

FrameCalc WP soundness proofs (`<= std3`, `set_option framecalc.check true`) for
`cpc_crp_lit_matches` and `cpc_check_sub_crp` in `Cpc.CheckCore.Src.SubAcCrpLia`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit

/-! ## 1. `u64` Byte-Slice, Typing, & `CrpRpnMatchesDag` Helpers -/

public theorem auxRd64_slice_i64_crp {cert : List UInt8} {off : Nat} {ws : List (BitVec 64)}
    (hbnd : off + 8 * ws.length ≤ cert.length)
    (hbs : bytesOf (t := i64) ws = (cert.drop off).take (8 * ws.length))
    {i : Nat} (hi : i < ws.length) : auxRd64 cert (off + 8 * i) = ws[i]'hi :=
  auxRd64_slice_i64 hbnd hbs hi

public theorem bytesOf64_subslice_crp {cert : List UInt8} {baseOff : Nat} {ps : List (BitVec 64)}
    (hbnd : baseOff + 8 * ps.length ≤ cert.length)
    (hbs : bytesOf (t := i64) ps = (cert.drop baseOff).take (8 * ps.length))
    (lo cnt : Nat) (hle : lo + cnt ≤ ps.length) :
    let sub := (ps.drop lo).take cnt
    sub.length = cnt ∧
    bytesOf (t := i64) sub = (cert.drop (baseOff + 8 * lo)).take (8 * cnt) :=
  bytesOf64_subslice hbnd hbs lo cnt hle

private theorem eq_distinct_rhs_sort {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {nid : Nat} {nr : NodeRec}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) (har2 : nr.ar = .inline2)
    (hop : nr.op = NodeOp.eq.toUInt16 ∨ nr.op = NodeOp.distinct.toUInt16) :
    (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat := by
  rcases hop with ho | ho
  · exact cmp_rhs_sort_of_rawDagCtx hctx hnid hnr har2 ho
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  · rcases dag_node_val hctx hnid hnr with ⟨sorts, syms, _syR, pref, info, hpsz, hpS, _, hvnM⟩
    have hv : validateNodeRec? ((⟨p, c⟩ : DagView).poolForNode nid)
        ((⟨p, c⟩ : DagView).litsForNode nid) sorts syms pref nr = some info := by
      cases wfMode with
      | qfBasic => exact hvnM
      | fullDtQuant =>
        unfold validateNodeRecMode? at hvnM
        by_cases hS : nr.sortId.toNat < sorts.size
        · simp only [hS, ↓reduceDIte, Bind.bind, Option.bind, ho, NodeOp.ofUInt16?_toUInt16,
            har2] at hvnM
          exact hvnM
        · simp [hS] at hvnM
    rcases (nodeRec_bounds_of_rawDagCtx hctx hnid hnr).2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with
      ⟨hbad, _⟩ | ⟨_, h0, h1⟩
    · rw [ho] at hbad; cases hbad
    have h0P : nr.a0.toNat < pref.size := hpsz.symm ▸ h0
    have h1P : nr.a1.toNat < pref.size := hpsz.symm ▸ h1
    unfold validateNodeRec? at hv
    by_cases hS : nr.sortId.toNat < sorts.size
    · simp only [hS, ↓reduceDIte, Bind.bind, Option.bind, ho, NodeOp.ofUInt16?_toUInt16, har2,
        isNonOpNodeTag, Bool.false_or] at hv
      by_cases hchk : checkOpTypingB pref .distinct [nr.a0.toNat, nr.a1.toNat]
          (sorts[nr.sortId.toNat]'hS) = true
      · unfold checkOpTypingB at hchk
        simp only [List.map_cons, List.map_nil, h0P, h1P, ↓reduceDIte, allEqSort,
          Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hchk
        rw [hpS nr.a0.toNat h0P, hpS nr.a1.toNat h1P] at hchk; exact hchk.1
      · simp [hchk] at hv
    · simp [hS] at hv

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
  cases prof with
  | zero => exact ((hm.2.2.2.1 64 (by decide)).mp rfl).2.2
  | succ k =>
    cases k with
    | zero => exact hm.2.1.mp rfl
    | succ k' =>
      cases k' with
      | zero => exact hm.2.2.1.mp rfl
      | succ _ =>
        exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hprof))
          (Nat.not_succ_le_zero _)

private theorem bv32_and1_beq1_eq_bne0 (x : BitVec 32) :
    ((x &&& 1#32) == 1#32) = ((x &&& 1#32) != 0#32) := by
  have hlt : (x &&& 1#32).toNat < 2 := by
    rw [BitVec.toNat_and]; change x.toNat &&& (2 ^ 1 - 1) < 2
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  cases hn : (x &&& 1#32).toNat with
  | zero => rw [BitVec.eq_of_toNat_eq (y := 0#32) hn]; rfl
  | succ k =>
    cases k with
    | zero => rw [BitVec.eq_of_toNat_eq (y := 1#32) hn]; rfl
    | succ _ =>
      exact absurd (hn ▸ hlt)
        (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

private theorem getElem_pair_len1_crp {b : BitVec 64} (xs ys : List (BitVec 64)) (a : BitVec 64)
    (h : 1 + xs.length < ((a :: xs) ++ (b :: ys)).length) :
    ((a :: xs) ++ (b :: ys))[1 + xs.length]'h = b := by
  have hr := List.getElem_append_right (as := a :: xs) (bs := b :: ys) (i := 1 + xs.length)
    (h₁ := by rw [List.length_cons, Nat.add_comm]; exact Nat.le_refl _) (h₂ := h)
  rw [hr]; simp [Nat.add_comm 1 xs.length]

private theorem drop_take_pair_second_crp {b : BitVec 64} (xs ys : List (BitVec 64)) :
    ∀ a : BitVec 64, (((a :: xs) ++ (b :: ys)).drop (2 + xs.length)).take ys.length = ys := by
  induction xs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro a
    rw [List.cons_append, List.length_cons, Nat.add_succ]
    exact ih x

private theorem crp_eq_node_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {eqTid : Nat} {wantOp : UInt16} {nr : NodeRec}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (heqLt : eqTid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? eqTid = some nr)
    (hwantDisj : wantOp = NodeOp.eq.toUInt16 ∨ wantOp = NodeOp.distinct.toUInt16)
    (hopArEq : (rawNodeRec in0 cert eqTid).op_ar =
      (BitVec.ofNat 32 wantOp.toNat ||| (2#32 <<< 16))) :
    nr.ar = .inline2 ∧ nr.op = wantOp ∧
    (nr.op = NodeOp.eq.toUInt16 ∨ nr.op = NodeOp.distinct.toUInt16) ∧
    nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes ∧ nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes ∧
    (rawNodeRec in0 cert eqTid).a0 = nr.a0.toBitVec ∧
    (rawNodeRec in0 cert eqTid).a1 = nr.a1.toBitVec := by
  have hbNr := nodeRec_bounds_of_rawDagCtx hctx heqLt hnr
  have hdec := (cpc_raw_op_ar_decode hbNr.2.2.2.2.2.2.2.1 hbNr.2.2.2.2.2.2.2.2.1).1 wantOp .inline2
  have hEq : (rawNodeRec in0 cert eqTid).op_ar =
      BitVec.ofNat 32 (wantOp.toNat + ArityCode.inline2.toUInt16.toNat * 65536) := by
    rw [hopArEq]; rcases hwantDisj with rfl | rfl <;> rfl
  rcases hdec.mp hEq with ⟨har2, hopW⟩
  have hopDisj : nr.op = NodeOp.eq.toUInt16 ∨ nr.op = NodeOp.distinct.toUInt16 := hopW ▸ hwantDisj
  rcases hbNr.2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with ⟨hbad, _⟩ | ⟨_, h0, h1⟩
  · rcases hopDisj with ho | ho <;> (rw [ho] at hbad; cases hbad)
  · exact ⟨har2, hopW, hopDisj, Nat.lt_trans h0 heqLt, Nat.lt_trans h1 heqLt,
      hbNr.2.2.2.2.1, hbNr.2.2.2.2.2.1⟩

private theorem crp_opt_none_pack (x : BitVec 32) :
    (if BitVec.setWidth 32
        ((BitVec.setWidth 64 x ||| (BitVec.setWidth 64 0xFFFFFFFF#32 <<< 32)) >>> 32) ==
        0xFFFFFFFF#32 then none
     else some (BitVec.setWidth 32
       ((BitVec.setWidth 64 x ||| (BitVec.setWidth 64 0xFFFFFFFF#32 <<< 32)) >>> 32)).toNat) =
    none := by
  rw [(cpc_pack_u32_pair_props x 0xFFFFFFFF#32).2.2.1]; rfl

private theorem crp_opt_some_pack {p : Prob} {c : Cert}
    (htotLt : (⟨p, c⟩ : DagView).nNodes < 4294967295)
    (x y : UInt32) (hyLt : y.toNat < (⟨p, c⟩ : DagView).nNodes) :
    (if BitVec.setWidth 32
        ((BitVec.setWidth 64 x.toBitVec ||| (BitVec.setWidth 64 y.toBitVec <<< 32)) >>> 32) ==
        0xFFFFFFFF#32 then none
     else some (BitVec.setWidth 32
       ((BitVec.setWidth 64 x.toBitVec |||
         (BitVec.setWidth 64 y.toBitVec <<< 32)) >>> 32)).toNat) =
    some y.toNat := by
  rw [(cpc_pack_u32_pair_props x.toBitVec y.toBitVec).2.2.1]
  have hne : (y.toBitVec == 0xFFFFFFFF#32) = false := by
    apply beq_eq_false_iff_ne.mpr; intro hbad
    have h1 : y.toNat = 4294967295 := by
      have := congrArg BitVec.toNat hbad; rwa [UInt32.toNat_toBitVec] at this
    exact Nat.ne_of_lt (Nat.lt_trans hyLt htotLt) h1
  rw [hne, UInt32.toNat_toBitVec]; rfl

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
  fguard_split h0, hn0B => subst h0; exact hJ (c0, ()) (by simp)
  have hn0 : xBv.toNat ≠ k0.toNat := fun h => hn0B (BitVec.eq_of_toNat_eq h)
  refine wp_join_same (ts := [i64]) (fun (v, ()) => v = if xBv.toNat = k1.toNat then c1 else c2)
    (fun _ ⟨v, ⟨⟩⟩ hv => by
      dsimp only [Blocks.get_here]; fsteps_straight
      exact hJ (v, ()) (by rw [ite_eq_right hn0, hv])) (fun _ hJ1 => ?_)
  fguard_split h1, hn1B => subst h1; exact hJ1 (c1, ()) (by simp)
  fsteps_straight
  have hn1 : xBv.toNat ≠ k1.toNat := fun h => hn1B (BitVec.eq_of_toNat_eq h)
  exact hJ1 (c2, ()) (by rw [ite_eq_right hn1])

private def CrpWorkMem (in0Ptr certPtr workPtr : BitVec 64) (in0 cert : List UInt8)
    (p : Prob) (c : Cert) (workLen : BitVec 64) (ws : CpcWork) (F : Mem 64 → Prop) :
    Mem 64 → Prop :=
  bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
    CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
      (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F

private def CrpBaseCtx (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workPtr workLen
    vmapPtr nvAndProf : BitVec 64) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8)
    (c : Cert) (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
    (allNodes : Array ValidNodeInfo) (ws : CpcWork) (vmapOff : Nat) : Prop :=
  RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
  workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
  (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat ∧
  ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c
    ws.state.cur_depth ∧
  (nvAndProf &&& 0xFFFFFFFF#64).toNat ≤ 0x04000000 ∧
  (nvAndProf >>> 32).toNat ≤ 2 ∧
  vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
  vmapOff + 4 * (1 + (nvAndProf &&& 0xFFFFFFFF#64).toNat) ≤ cert.length ∧
  ∀ vt ∈ auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat,
    vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
    (⟨p, c⟩ : DagView).nodeSortExt vt.toNat =
      (if (nvAndProf >>> 32).toNat = 0 then .bv 64
       else if (nvAndProf >>> 32).toNat = 1 then .int else .real)

private theorem crpWorkMem_dag {in0Ptr certPtr workPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {c : Cert} {workLen : BitVec 64} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : CrpWorkMem in0Ptr certPtr workPtr in0 cert p c workLen ws F m) :
    (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
       F)) m :=
  sep_assoc (bytes in0Ptr in0 ⋆ bytes certPtr cert) _ F ▸ hm

private theorem wp_crp_ld_a0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {in0Ptr certPtr workPtr : BitVec 64} {in0 cert : List UInt8} {p : Prob} {c : Cert}
    {workLen : BitVec 64} {ws : CpcWork} {F : Mem 64 → Prop} {nid : Nat} {a0v : BitVec 32}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont [i64]}
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hm : CrpWorkMem in0Ptr certPtr workPtr in0 cert p c workLen ws F m)
    (hnid : nid < rawNodeBound true in0 cert)
    (ha : a.val = rawNodeAddr in0Ptr certPtr in0 cert nid)
    (ha0 : (rawNodeRec in0 cert nid).a0 = a0v)
    (hk : wp Γ Q X (k a0v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_nr_a0 hdag (crpWorkMem_dag hm) hnid ha (ha0 ▸ hk)

private theorem wp_crp_ld_a1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {in0Ptr certPtr workPtr : BitVec 64} {in0 cert : List UInt8} {p : Prob} {c : Cert}
    {workLen : BitVec 64} {ws : CpcWork} {F : Mem 64 → Prop} {nid : Nat} {a1v : BitVec 32}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont [i64]}
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hm : CrpWorkMem in0Ptr certPtr workPtr in0 cert p c workLen ws F m)
    (hnid : nid < rawNodeBound true in0 cert)
    (ha : a.val = rawNodeAddr in0Ptr certPtr in0 cert nid)
    (ha1 : (rawNodeRec in0 cert nid).a1 = a1v)
    (hk : wp Γ Q X (k a1v) m) :
    wp Γ Q X (.let_ ⟨OpCode.add i64, (a, Arg.imm 4, ())⟩ fun p =>
      .load i32 (Arg.var p.1) k) m :=
  head_wp_add ha rfl <| wp_load_nr_a1 hdag (crpWorkMem_dag hm) hnid rfl (ha1 ▸ hk)

private theorem wp_crp_rpn_none_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {mx : Mem 64}
    (hMatch : Γ.Has "cpc_crp_match_rpn" cpcCrpMatchRpnSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen vmapPtr nvAndProf
     rpnP lenBv : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {vmapOff rpnO : Nat}
    {instsX : List (BitVec 64)} {F : Mem 64 → Prop} {tidU : UInt32}
    {aRpn aLen aNoneHi : Arg Val i64} {aTid : Arg Val i32}
    {tBranch fBranch : Expr Val Cont [i64]}
    (hbc : CrpBaseCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen vmapPtr nvAndProf
      in0 cert p rom c allSorts allSyms allNodes ws vmapOff)
    (haR : aRpn.val = rpnP) (haL : aLen.val = lenBv) (haT : aTid.val = tidU.toBitVec)
    (haN : aNoneHi.val = BitVec.setWidth 64 0xFFFFFFFF#32 <<< 32)
    (hrP : rpnP = certPtr + BitVec.ofNat 64 rpnO) (hiL : instsX.length = lenBv.toNat)
    (hrB : rpnO + 8 * instsX.length ≤ cert.length)
    (hrBo : bytesOf (t := i64) instsX = (cert.drop rpnO).take (8 * instsX.length))
    (htL : tidU.toNat < (⟨p, c⟩ : DagView).nNodes)
    (htS : (⟨p, c⟩ : DagView).nodeSortExt tidU.toNat =
      (if (nvAndProf >>> 32).toNat = 0 then .bv 64
       else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (hmx : CrpWorkMem in0Ptr certPtr workPtr in0 cert p c workLen ws F mx)
    (htrue : ∀ m', CrpWorkMem in0Ptr certPtr workPtr in0 cert p c workLen ws F m' →
      CrpRpnMatchesDag ⟨p, c⟩ (nvAndProf >>> 32).toNat
        (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
        instsX tidU.toNat none →
      wp Γ Q X tBranch m')
    (hfalse : ∀ m', CrpWorkMem in0Ptr certPtr workPtr in0 cert p c workLen ws F m' →
      wp Γ Q X fBranch m') :
    wp Γ Q X
      (.let_ ⟨OpCode.zext 32 64, (aTid, ())⟩ fun p0 =>
       .let_ ⟨OpCode.or i64, (Arg.var p0.1, aNoneHi, ())⟩ fun p1 =>
       .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_crp_match_rpn"
         (Arg.var workPtr, aRpn, aLen, Arg.var vmapPtr, Arg.var nvAndProf, Arg.var p1.1, ())
         fun p2 =>
       .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), (Arg.var p2.1, Arg.imm 1, ())⟩ fun p3 =>
       .jnz (Arg.var p3.1) tBranch fBranch) mx := by
  rcases hbc with ⟨hctx, hworkFit, hwlLe, hstEq, hnVarsLe, hprofLe, hvmapPtr, hvmapBnd, hvmapOk⟩
  refine head_wp_zext haT (by decide) <| head_wp_or rfl haN <| ?_
  apply wp_call_of_spec; dsimp only [vals]; rw [haR, haL]; dsimp only [Arg.val]; apply hMatch
  have hlo := (cpc_pack_u32_pair_props tidU.toBitVec 0xFFFFFFFF#32).1
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, ws, rpnO, vmapOff, instsX, F,
    hctx, hworkFit, hwlLe, hstEq, hnVarsLe, hprofLe,
    by rw [hlo]; exact htL, by rw [hlo]; exact htS,
    (fun _ ht2 => by rw [crp_opt_none_pack] at ht2; cases ht2),
    hrP, hiL, hrB, hrBo, hvmapPtr, hvmapBnd, hvmapOk, hmx, fun rc m' _ hm' hok => ?_⟩
  refine head_wp_cmp_eq rfl rfl <| wp_jnz_split' (fun heq => ?_) (fun _ => hfalse m' hm')
  have h1 := hok (beq_iff_eq.mp heq)
  dsimp only at h1; rw [hlo, crp_opt_none_pack, UInt32.toNat_toBitVec] at h1
  exact htrue m' hm' h1

private theorem wp_crp_rpn_pair_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {mx : Mem 64}
    (hMatch : Γ.Has "cpc_crp_match_rpn" cpcCrpMatchRpnSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen vmapPtr nvAndProf
     rpnP lenBv : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {vmapOff rpnO : Nat}
    {instsX : List (BitVec 64)} {F : Mem 64 → Prop} {t0U t1U : UInt32}
    {aRpn aLen aT0Ext : Arg Val i64} {aT1 : Arg Val i32}
    {tBranch fBranch : Expr Val Cont [i64]}
    (hbc : CrpBaseCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen vmapPtr nvAndProf
      in0 cert p rom c allSorts allSyms allNodes ws vmapOff)
    (htotLt : (⟨p, c⟩ : DagView).nNodes < 4294967295)
    (haR : aRpn.val = rpnP) (haL : aLen.val = lenBv)
    (haT0 : aT0Ext.val = BitVec.setWidth 64 t0U.toBitVec) (haT1 : aT1.val = t1U.toBitVec)
    (hrP : rpnP = certPtr + BitVec.ofNat 64 rpnO) (hiL : instsX.length = lenBv.toNat)
    (hrB : rpnO + 8 * instsX.length ≤ cert.length)
    (hrBo : bytesOf (t := i64) instsX = (cert.drop rpnO).take (8 * instsX.length))
    (ht0L : t0U.toNat < (⟨p, c⟩ : DagView).nNodes)
    (ht1L : t1U.toNat < (⟨p, c⟩ : DagView).nNodes)
    (ht0S : (⟨p, c⟩ : DagView).nodeSortExt t0U.toNat =
      (if (nvAndProf >>> 32).toNat = 0 then .bv 64
       else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (ht1S : (⟨p, c⟩ : DagView).nodeSortExt t1U.toNat =
      (if (nvAndProf >>> 32).toNat = 0 then .bv 64
       else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (hmx : CrpWorkMem in0Ptr certPtr workPtr in0 cert p c workLen ws F mx)
    (htrue : ∀ m', CrpWorkMem in0Ptr certPtr workPtr in0 cert p c workLen ws F m' →
      CrpRpnMatchesDag ⟨p, c⟩ (nvAndProf >>> 32).toNat
        (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
        instsX t0U.toNat (some t1U.toNat) →
      wp Γ Q X tBranch m')
    (hfalse : ∀ m', CrpWorkMem in0Ptr certPtr workPtr in0 cert p c workLen ws F m' →
      wp Γ Q X fBranch m') :
    wp Γ Q X
      (.let_ ⟨OpCode.zext 32 64, (aT1, ())⟩ fun p1 =>
       .let_ ⟨OpCode.shl i64, (Arg.var p1.1, Arg.imm 32, ())⟩ fun p2 =>
       .let_ ⟨OpCode.or i64, (aT0Ext, Arg.var p2.1, ())⟩ fun p3 =>
       .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_crp_match_rpn"
         (Arg.var workPtr, aRpn, aLen, Arg.var vmapPtr, Arg.var nvAndProf, Arg.var p3.1, ())
         fun p4 =>
       .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), (Arg.var p4.1, Arg.imm 1, ())⟩ fun p5 =>
       .jnz (Arg.var p5.1) tBranch fBranch) mx := by
  rcases hbc with ⟨hctx, hworkFit, hwlLe, hstEq, hnVarsLe, hprofLe, hvmapPtr, hvmapBnd, hvmapOk⟩
  refine head_wp_zext haT1 (by decide) <| head_wp_shl_imm rfl (c := 32) rfl <|
    head_wp_or haT0 rfl <| ?_
  apply wp_call_of_spec; dsimp only [vals]; rw [haR, haL]; dsimp only [Arg.val]; apply hMatch
  have hlo := (cpc_pack_u32_pair_props t0U.toBitVec t1U.toBitVec).1
  have hhi := crp_opt_some_pack htotLt t0U t1U ht1L
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, ws, rpnO, vmapOff, instsX, F,
    hctx, hworkFit, hwlLe, hstEq, hnVarsLe, hprofLe,
    by rw [hlo]; exact ht0L, by rw [hlo]; exact ht0S,
    (fun t2 ht2 => by rw [hhi, Option.some.injEq] at ht2; subst ht2; exact ⟨ht1L, ht1S⟩),
    hrP, hiL, hrB, hrBo, hvmapPtr, hvmapBnd, hvmapOk, hmx, fun rc m' _ hm' hok => ?_⟩
  refine head_wp_cmp_eq rfl rfl <| wp_jnz_split' (fun heq => ?_) (fun _ => hfalse m' hm')
  have h1 := hok (beq_iff_eq.mp heq)
  dsimp only at h1; rw [hlo, hhi, UInt32.toNat_toBitVec] at h1
  exact htrue m' hm' h1

private theorem wp_crp_const0_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {mx : Mem 64}
    (hConst : Γ.Has "cpc_crp_const_matches" cpcCrpConstMatchesSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen vmapPtr nvAndProf : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {vmapOff : Nat} {F : Mem 64 → Prop}
    {tidU : UInt32} {aTid : Arg Val i32} {aProf : Arg Val i64}
    {tBranch fBranch : Expr Val Cont [i64]}
    (hbc : CrpBaseCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen vmapPtr nvAndProf
      in0 cert p rom c allSorts allSyms allNodes ws vmapOff)
    (haT : aTid.val = tidU.toBitVec) (haPr : aProf.val = nvAndProf >>> (32 : Nat))
    (htL : tidU.toNat < (⟨p, c⟩ : DagView).nNodes)
    (htS : (⟨p, c⟩ : DagView).nodeSortExt tidU.toNat =
      (if (nvAndProf >>> 32).toNat = 0 then .bv 64
       else if (nvAndProf >>> 32).toNat = 1 then .int else .real))
    (hmx : CrpWorkMem in0Ptr certPtr workPtr in0 cert p c workLen ws F mx)
    (htrue : CrpRpnMatchesDag ⟨p, c⟩ (nvAndProf >>> 32).toNat
        (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
        [1#64] tidU.toNat none →
      wp Γ Q X tBranch mx)
    (hfalse : wp Γ Q X fBranch mx) :
    wp Γ Q X
      (.call (as := [i64, i64, i32, i64, i64]) (bs := [i64]) "cpc_crp_const_matches"
         (Arg.var in0Ptr, Arg.var certPtr, aTid, Arg.imm 0, aProf, ()) fun p0 =>
       .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), (Arg.var p0.1, Arg.imm 1, ())⟩ fun p1 =>
       .jnz (Arg.var p1.1) tBranch fBranch) mx := by
  rcases hbc with ⟨hctx, _, _, _, _, hprofLe, _, _, _⟩
  apply wp_call_of_spec; dsimp only [vals]; rw [haT, haPr]; apply hConst
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes,
    CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
      (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F,
    hctx, htL, by decide, hprofLe, htS, crpWorkMem_dag hmx, fun rC _ hrOk => ?_⟩
  refine head_wp_cmp_eq rfl rfl <| wp_jnz_split' (fun heq => ?_) (fun _ => hfalse)
  exact htrue (crp_const_zero_any_vmap (hrOk (beq_iff_eq.mp heq)))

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
  let prof := (nvAndProf >>> 32).toNat
  let wantSort : SmtSort := if prof = 0 then .bv 64 else if prof = 1 then .int else .real
  let wantDiseq := (matchFlags &&& 1#32) != 0#32
  let isPair := ((matchFlags >>> 1) &&& 1#32) != 0#32
  have hbc : CrpBaseCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen vmapPtr nvAndProf
      in0 cert p rom c allSorts allSyms allNodes ws vmapOff :=
    ⟨hctx, hworkFit, hwlLe, hstEq, hnVarsLe, hprofLe, hvmapPtr, hvmapBnd, hvmapOk⟩
  have hmW : CrpWorkMem in0Ptr certPtr workPtr in0 cert p c workLen ws F m := hm
  have herr0 : ∀ m', CrpWorkMem in0Ptr certPtr workPtr in0 cert p c workLen ws F m' →
      Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hmW
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have hcertLenLt64 : cert.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit
  have hnbEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp [d, DagView.nNodes]
    simp only [← hinv.2.2.1, ← hinv.2.2.2.1,
      hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have htotLt : d.nNodes < 4294967295 := hnbEq ▸ hdagC.2.2.2.2
  have hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr wl remScr ws ⋆ F)) m := crpWorkMem_dag hmW
  obtain ⟨_, hmSt0⟩ := cpcWork_focus_state hm
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F))) m := by
    have h1 := hmDag
    rw [sep_comm (bytes in0Ptr in0) (bytes certPtr cert), sep_assoc] at h1
    exact h1
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  dsimp only [Func.wp, cpc_crp_lit_matches_body]
  refine wp_load_state_0 hmSt0 rfl ?_; fsteps_straight
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  fsteps_straight; rw [hstIn0, hstCert]
  refine wp_unwrap_eq_or_diseq_hdr hUnwrap hctx hmDag rfl rfl rfl rfl hlitLt
    fun eqTidBv wantBv wantOp heqLt hwantBv hwantDisj hhdr0 => ?_
  have hhdr : (wantDiseq = false ∧ eqTidBv.toNat = litTid.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
      (wantDiseq = true ∧
        ((∃ inner, subUnwrapNot? d litTid.toNat = some inner ∧ inner ≠ noneId ∧
            eqTidBv.toNat = inner.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
         (subUnwrapNot? d litTid.toNat = none ∧ eqTidBv.toNat = litTid.toNat ∧
            wantOp = NodeOp.distinct.toUInt16))) := by
    dsimp only [Arg.val] at hhdr0
    rw [show (1 : Val i32) = 1#32 from rfl, bv32_and1_beq1_eq_bne0] at hhdr0; exact hhdr0
  dsimp only [Blocks.get_here]
  refine wp_call_node_addr_ctx hAddr hctx hmDag rfl rfl heqLt rfl fun nr Rnr hnr hmNr => ?_
  fsteps_straight
  refine wp_ld_nr_opar hmNr (congrArg (_ + ·) rfl) ?_
  fguard_ok herr0M => hopArEq
  rw [hwantBv] at hopArEq
  rcases crp_eq_node_props hctx heqLt hnr hwantDisj hopArEq with
    ⟨har2, hopW, hopDisj, ha0Lt, ha1Lt, ha0Bv, ha1Bv⟩
  refine wp_ternary3_u64_crp 0 1 0x0000000300000040#64 0x0000000100000000#64
    0x0000000200000000#64 fun _ wantSp hwantSp => ?_
  dsimp only [Blocks.get_here]; change wantSp = crpWantSpack prof at hwantSp
  refine wp_ld_nr_a0 hmNr rfl ?_
  refine wp_call_spack_ctx hSpack hctx hmDag rfl rfl ha0Lt
    (by dsimp only [Arg.val]; rw [ha0Bv, UInt32.toNat_toBitVec]) fun hspMatch => ?_
  fguard_ok herr0M => hspOkEq
  rw [hspOkEq, hwantSp] at hspMatch
  have ha0Sort : d.nodeSortExt nr.a0.toNat = wantSort := crp_sort_of_wantSpack hprofLe hspMatch
  have ha1Sort : d.nodeSortExt nr.a1.toNat = wantSort :=
    (eq_distinct_rhs_sort hctx heqLt hnr har2 hopDisj).trans ha0Sort
  have hEqBnd : eqTidBv.toNat < rawNodeBound true in0 cert := hnbEq.symm ▸ heqLt
  let itemWs : List (BitVec 64) :=
    if isPair then (BitVec.ofNat 64 insts0.length :: insts0) ++
      (BitVec.ofNat 64 insts1.length :: insts1)
    else BitVec.ofNat 64 insts0.length :: insts0
  change itemOff + 8 * itemWs.length ≤ cert.length at hitemBnd
  change bytesOf (t := i64) itemWs = (cert.drop itemOff).take (8 * itemWs.length) at hitemBytes
  have h8WsLt : 8 * itemWs.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ itemOff) hitemBnd) hcertLenLt64
  have hitemWsLen : itemWs.length =
      if isPair then 2 + insts0.length + insts1.length else 1 + insts0.length := by
    cases hp : isPair
    · simp only [itemWs, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_comm]
    · simp only [itemWs, hp, ↓reduceIte, List.length_append, List.length_cons]
      rw [Nat.add_comm insts0.length 1, Nat.add_comm insts1.length 1, ← Nat.add_assoc,
        Nat.add_right_comm 1 insts0.length 1]
  have hitemWsPos : 1 + insts0.length ≤ itemWs.length := by
    rw [hitemWsLen]; cases hp : isPair
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
    · simp only [↓reduceIte]
      exact Nat.le_trans (Nat.add_le_add_right (by decide : 1 ≤ 2) _) (Nat.le_add_right _ _)
  have hitemWs0 : 0 < itemWs.length :=
    Nat.lt_of_lt_of_le (Nat.add_pos_left (by decide : 0 < 1) _) hitemWsPos
  have hitem0Eq : itemWs[0]'hitemWs0 = BitVec.ofNat 64 insts0.length := by
    cases hp : isPair <;>
      simp only [itemWs, hp, Bool.false_eq_true, ↓reduceIte, List.cons_append] <;> rfl
  have hinsts0Lt64 : insts0.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ 1) hitemWsPos)
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))) h8WsLt
  have hitem0Bnd : itemOff + 0 + 8 ≤ cert.length :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hitemWs0) itemOff) hitemBnd
  have he0Bnd : itemOff + 8 * 1 + 8 * insts0.length ≤ cert.length := by
    have h1 := Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hitemWsPos) itemOff) hitemBnd
    rwa [Nat.mul_add 8 1 insts0.length, ← Nat.add_assoc] at h1
  fsteps_straight
  refine wp_call_aux_rd64_off hAux64 (offN := 0) hitemPtr rfl hcertFit hitem0Bnd hmCert0 ?_
  rw [show auxRd64 cert (itemOff + 0) = BitVec.ofNat 64 insts0.length from
    (auxRd64_slice_i64_crp hitemBnd hitemBytes hitemWs0).trans hitem0Eq]
  have hlen0Nat : (BitVec.ofNat 64 insts0.length).toNat = insts0.length :=
    bv64_ofNat_toNat_of_lt hinsts0Lt64
  have he0Sub := bytesOf64_subslice_crp hitemBnd hitemBytes 1 insts0.length hitemWsPos
  have he0Eq : (itemWs.drop 1).take insts0.length = insts0 := by
    cases hp : isPair <;> simp [itemWs, hp]
  rw [he0Eq] at he0Sub
  have he0Ptr : itemPtr + (8 : Val i64) = certPtr + BitVec.ofNat 64 (itemOff + 8 * 1) := by
    rw [hitemPtr]; change _ + BitVec.ofNat 64 8 = _; rw [ptr_add_ofNat_assoc]
  have hret1 : ∀ (m' : Mem 64), CrpWorkMem in0Ptr certPtr workPtr in0 cert p c workLen ws F m' →
      (if isPair then
         (CrpRpnMatchesDag d prof
            (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
            insts0 nr.a0.toNat none ∧
          CrpRpnMatchesDag d prof
            (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
            insts1 nr.a1.toNat none) ∨
         (CrpRpnMatchesDag d prof
            (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
            insts0 nr.a1.toNat none ∧
          CrpRpnMatchesDag d prof
            (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
            insts1 nr.a0.toNat none)
       else
         CrpRpnMatchesDag d prof
           (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
           insts0 nr.a0.toNat (some nr.a1.toNat) ∨
         CrpRpnMatchesDag d prof
           (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
           insts0 nr.a1.toNat (some nr.a0.toNat) ∨
         (CrpRpnMatchesDag d prof
            (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
            [1#64] nr.a1.toNat none ∧
          CrpRpnMatchesDag d prof
            (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
            insts0 nr.a0.toNat none) ∨
         (CrpRpnMatchesDag d prof
            (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
            [1#64] nr.a0.toNat none ∧
          CrpRpnMatchesDag d prof
            (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
            insts0 nr.a1.toNat none)) →
      wp Γ Q X (.ret (Arg.imm 1, ())) m' := fun m' hm' hmatch =>
    head_wp_ret rfl <| hQ 1#64 m' (Or.inr rfl) hm' fun _ =>
      ⟨eqTidBv.toNat, wantOp, nr, hhdr, heqLt, hnr, har2, hopW, ha0Lt, ha1Lt,
       ha0Sort, ha1Sort, hmatch⟩
  fguard_split hisPairEq hisSingleNe
  · -- `is_pair == 1u`
    have hisPair : isPair = true := by
      dsimp only [isPair]; rw [← bv32_and1_beq1_eq_bne0, hisPairEq]; rfl
    have hitemPairLen : itemWs.length = 2 + insts0.length + insts1.length := by
      simp [hitemWsLen, hisPair]
    have hidx1Lt : 1 + insts0.length < itemWs.length := by
      rw [hitemPairLen]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (by decide : 1 < 2) _) (Nat.le_add_right _ _)
    have h8_10Lt : 8 * (1 + insts0.length) < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hidx1Lt (by decide)) h8WsLt
    have h10Lt64 : 1 + insts0.length < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)) h8_10Lt
    have hinsts1Lt64 : insts1.length < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ (2 + insts0.length))
        (hitemPairLen ▸ Nat.le_mul_of_pos_left itemWs.length (by decide : 0 < 8))) h8WsLt
    have hoff1Nat : (((1 : Val i64) + BitVec.ofNat 64 insts0.length) <<<
        (OfNat.ofNat 3 : Nat)).toNat = 8 * (1 + insts0.length) := by
      change ((1#64 + BitVec.ofNat 64 insts0.length) <<< (3 : Nat)).toNat = _
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        hlen0Nat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h10Lt64, Nat.mul_comm _ 8,
        Nat.mod_eq_of_lt h8_10Lt]
    have hidx1Bnd : itemOff + 8 * (1 + insts0.length) + 8 ≤ cert.length := by
      have h1 := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hidx1Lt) itemOff) hitemBnd
      rwa [Nat.mul_succ, ← Nat.add_assoc] at h1
    have hitem1Eq : itemWs[1 + insts0.length]'hidx1Lt = BitVec.ofNat 64 insts1.length := by
      have hEqL : itemWs = (BitVec.ofNat 64 insts0.length :: insts0) ++
          (BitVec.ofNat 64 insts1.length :: insts1) := by simp [itemWs, hisPair]
      simp only [hEqL]; exact getElem_pair_len1_crp insts0 insts1 _ _
    fsteps_straight
    refine wp_call_aux_rd64_off hAux64 hitemPtr hoff1Nat hcertFit hidx1Bnd hmCert0 ?_
    rw [auxRd64_slice_i64_crp hitemBnd hitemBytes hidx1Lt, hitem1Eq]
    have hlen1Nat : (BitVec.ofNat 64 insts1.length).toNat = insts1.length :=
      bv64_ofNat_toNat_of_lt hinsts1Lt64
    have he1Sub := bytesOf64_subslice_crp hitemBnd hitemBytes (2 + insts0.length) insts1.length
      (hitemPairLen ▸ Nat.le_refl _)
    have he1Eq : (itemWs.drop (2 + insts0.length)).take insts1.length = insts1 := by
      have hEqL : itemWs = (BitVec.ofNat 64 insts0.length :: insts0) ++
          (BitVec.ofNat 64 insts1.length :: insts1) := by simp [itemWs, hisPair]
      rw [hEqL]; exact drop_take_pair_second_crp insts0 insts1 _
    rw [he1Eq] at he1Sub
    have he1Bnd : itemOff + 8 * (2 + insts0.length) + 8 * insts1.length ≤ cert.length := by
      rw [Nat.add_assoc, ← Nat.mul_add, ← hitemPairLen]; exact hitemBnd
    have he1Ptr : itemPtr +
        (((1 : Val i64) + BitVec.ofNat 64 insts0.length) <<< (OfNat.ofNat 3 : Nat)) +
        (8 : Val i64) =
        certPtr + BitVec.ofNat 64 (itemOff + 8 * (2 + insts0.length)) := by
      have hoff1Bv : (((1 : Val i64) + BitVec.ofNat 64 insts0.length) <<<
          (OfNat.ofNat 3 : Nat)) = BitVec.ofNat 64 (8 * (1 + insts0.length)) :=
        BitVec.eq_of_toNat_eq (by rw [hoff1Nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8_10Lt])
      rw [hitemPtr, hoff1Bv, ptr_add_ofNat_assoc]; change _ + BitVec.ofNat 64 8 = _
      rw [ptr_add_ofNat_assoc, Nat.add_assoc, ← Nat.mul_succ,
        Nat.succ_eq_add_one, Nat.add_right_comm]
    fsteps_straight
    refine wp_join_state (fun _ : Unit => ())
      (fun _ mx => CrpWorkMem in0Ptr certPtr workPtr in0 cert p c workLen ws F mx)
      (fun _ _ m3 hm3 => ?_) (fun _ hJtry2 => ?_)
    · dsimp only [Blocks.get_here]
      refine wp_crp_ld_a1 hdag hm3 hEqBnd rfl ha1Bv <|
        wp_crp_rpn_none_jnz hMatch hbc rfl rfl rfl rfl he0Ptr hlen0Nat.symm he0Bnd he0Sub.2
          ha1Lt ha1Sort hm3 (fun m4 hm4 hok3 => ?_) (fun m4 hm4 => head_wp_ret rfl (herr0 m4 hm4))
      refine wp_crp_ld_a0 hdag hm4 hEqBnd rfl ha0Bv <|
        wp_crp_rpn_none_jnz hMatch hbc rfl rfl rfl rfl he1Ptr hlen1Nat.symm he1Bnd he1Sub.2
          ha0Lt ha0Sort hm4
          (fun m5 hm5 hok4 => hret1 m5 hm5
            (by simp only [hisPair, ↓reduceIte]; exact Or.inr ⟨hok3, hok4⟩))
          (fun m5 hm5 => head_wp_ret rfl (herr0 m5 hm5))
    · refine wp_crp_ld_a0 hdag hmW hEqBnd rfl ha0Bv <|
        wp_crp_rpn_none_jnz hMatch hbc rfl rfl rfl rfl he0Ptr hlen0Nat.symm he0Bnd he0Sub.2
          ha0Lt ha0Sort hmW (fun m1 hm1 hok1 => ?_)
          (fun m1 hm1 => head_wp_jump rfl rfl (hJtry2 () m1 hm1))
      refine wp_crp_ld_a1 hdag hm1 hEqBnd rfl ha1Bv <|
        wp_crp_rpn_none_jnz hMatch hbc rfl rfl rfl rfl he1Ptr hlen1Nat.symm he1Bnd he1Sub.2
          ha1Lt ha1Sort hm1
          (fun m2 hm2 hok2 => hret1 m2 hm2
            (by simp only [hisPair, ↓reduceIte]; exact Or.inl ⟨hok1, hok2⟩))
          (fun m2 hm2 => head_wp_jump rfl rfl (hJtry2 () m2 hm2))
  · -- `is_pair != 1u` (`isPair = false`)
    have hisSingle : isPair = false := by
      dsimp only [isPair]; rw [← bv32_and1_beq1_eq_bne0]
      exact beq_eq_false_iff_ne.mpr hisSingleNe
    refine wp_crp_ld_a0 hdag hmW hEqBnd rfl ha0Bv <| head_wp_zext rfl (by decide) <|
      wp_crp_ld_a1 hdag hmW hEqBnd rfl ha1Bv <|
      wp_crp_rpn_pair_jnz hMatch hbc htotLt rfl rfl rfl rfl he0Ptr hlen0Nat.symm he0Bnd he0Sub.2
        ha0Lt ha1Lt ha0Sort ha1Sort hmW
        (fun m1 hm1 hok1 => hret1 m1 hm1
          (by simp only [hisSingle, Bool.false_eq_true, ↓reduceIte]; exact Or.inl hok1))
        fun m1 hm1 => ?_
    refine wp_crp_ld_a1 hdag hm1 hEqBnd rfl ha1Bv <| head_wp_zext rfl (by decide) <|
      wp_crp_ld_a0 hdag hm1 hEqBnd rfl ha0Bv <|
      wp_crp_rpn_pair_jnz hMatch hbc htotLt rfl rfl rfl rfl he0Ptr hlen0Nat.symm he0Bnd he0Sub.2
        ha1Lt ha0Lt ha1Sort ha0Sort hm1
        (fun m2 hm2 hok2 => hret1 m2 hm2
          (by simp only [hisSingle, Bool.false_eq_true, ↓reduceIte]; exact Or.inr (Or.inl hok2)))
        fun m2 hm2 => ?_
    refine wp_join_state (fun _ : Unit => ())
      (fun _ mx => CrpWorkMem in0Ptr certPtr workPtr in0 cert p c workLen ws F mx)
      (fun _ _ m4 hm4 => ?_) (fun _ hJcase4 => ?_)
    · dsimp only [Blocks.get_here]
      refine wp_crp_ld_a0 hdag hm4 hEqBnd rfl ha0Bv <|
        wp_crp_const0_jnz hConst hbc rfl rfl ha0Lt ha0Sort hm4
          (fun hc4 => wp_crp_ld_a1 hdag hm4 hEqBnd rfl ha1Bv <|
            wp_crp_rpn_none_jnz hMatch hbc rfl rfl rfl rfl he0Ptr hlen0Nat.symm he0Bnd he0Sub.2
              ha1Lt ha1Sort hm4
              (fun m5 hm5 hok4 => hret1 m5 hm5
                (by simp only [hisSingle, Bool.false_eq_true, ↓reduceIte]
                    exact Or.inr (Or.inr (Or.inr ⟨hc4, hok4⟩))))
              (fun m5 hm5 => head_wp_ret rfl (herr0 m5 hm5)))
          (head_wp_ret rfl (herr0 m4 hm4))
    · refine wp_crp_ld_a1 hdag hm2 hEqBnd rfl ha1Bv <|
        wp_crp_const0_jnz hConst hbc rfl rfl ha1Lt ha1Sort hm2
          (fun hc3 => wp_crp_ld_a0 hdag hm2 hEqBnd rfl ha0Bv <|
            wp_crp_rpn_none_jnz hMatch hbc rfl rfl rfl rfl he0Ptr hlen0Nat.symm he0Bnd he0Sub.2
              ha0Lt ha0Sort hm2
              (fun m3 hm3 hok3 => hret1 m3 hm3
                (by simp only [hisSingle, Bool.false_eq_true, ↓reduceIte]
                    exact Or.inr (Or.inr (Or.inl ⟨hc3, hok3⟩))))
              (fun m3 hm3 => head_wp_jump rfl rfl (hJcase4 () m3 hm3)))
          (head_wp_jump rfl rfl (hJcase4 () m2 hm2))

#assert_std3 cpc_crp_lit_matches_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
