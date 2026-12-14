/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.OptFlatCfg
import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe
import LeanQbe.T.OptFlatSimKit
import LeanQbe.T.DceLemmas
import LeanQbe.T.DceParamLemmas

/-!
# Equivalence Proofs for `OptFlatCfg` DCE / DLE Passes (`OptFlatCfgLemmas0`)

Proves exact `=` correspondence (`std3` axioms only) between the direct `TFlat` DCE, DLE, and
parameterized-DCE passes in `LeanQbe.T.OptFlatCfg` and their PHOAS counterparts via
`OptFlatSimKit` (`scanSim_mutual`, `klSim_mutual`, `relSim_mutual`).
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace OptFlatCfg

open OptFlatPlanKit OptFlatSimKit

private theorem tupFreshWith_some_eq :
    {ts : List Ty} → (xs : Tup K ts) → (n : Nat) →
    tupFreshWith (fun x _ => some x) ts xs n = someTup ts xs
  | [], (), _ => rfl
  | _ :: _, (_, xs), n => by
    dsimp only [tupFreshWith, someTup]
    rw [tupFreshWith_some_eq xs (n + 1)]

/-! ## 1. `dceWithFlat`, `dceFlat`, `deadLoadElimFlat` Simulation Proofs -/

local fc_recipe! lvTup1 (wfThm args lvW lvF sub) := "
  obtain ⟨ha, _⟩ := $wfThm hwf
  dsimp only [denote]; rw [denoteArgs_eq_some_levelArgs hΓ hvl $args ha]
  dsimp only [$lvW, $lvF]; have hk := ih ($sub g); rw [pushTup_length] at hk; rw [hk]"

local fc_recipe! lvTup2 (wfThm a1 lvW lvF sub) := "
  obtain ⟨h1, ha, _⟩ := $wfThm hwf; dsimp only [denote]
  rw [denoteArg_eq_some_levelArg hΓ hvl $a1 h1, denoteArgs_eq_some_levelArgs hΓ hvl args ha]
  dsimp only [$lvW, $lvF]; have hk := ih ($sub g); rw [pushTup_length] at hk; rw [hk]"

local fc_recipe! lvCons0 (lvW lvF sub) := "
  dsimp only [denote, $lvW, $lvF]; have hk := ih ($sub g); rw [List.length_cons] at hk; rw [hk]"

local fc_recipe! lvLoadR (lvW lvF sub) := "
  obtain ⟨ha, _⟩ := wf_load hwf
  dsimp only [denote]; rw [denoteArg_eq_some_levelArg hΓ hvl a ha]
  dsimp only [$lvW, $lvF]; have hk := ih ($sub g); rw [List.length_cons] at hk; rw [hk]"

local fc_recipe! lvStoreR (lvW lvF sub) := "
  obtain ⟨hv, ha, _⟩ := wf_store hwf; dsimp only [denote]
  rw [denoteArg_eq_some_levelArg hΓ hvl v hv, denoteArg_eq_some_levelArg hΓ hvl a ha]
  dsimp only [$lvW, $lvF]; rw [ih ($sub g)]"

local fc_recipe! lvJnzR (lvW lvF sT sE) := "
  obtain ⟨hc, _, _⟩ := wf_jnz hwf
  dsimp only [denote]; rw [denoteArg_eq_some_levelArg hΓ hvl c hc]
  dsimp only [$lvW, $lvF]; rw [iht ($sT g), ihe ($sE g)]"

local fc_recipe! lvTermR (args) := "
  dsimp only [denote]; rw [denoteArgs_eq_some_levelArgs hΓ hvl $args hwf]; rfl"

private theorem liveVarsFlat_both (dl dld : Bool) :
    (∀ {rs : List Ty} (tf : TFlat rs) {Γ Δ vs ls} {_inLD : Nat}
      {_inLE : Trie ((ts : List Ty) × KL0 ts)} (_ : Unit),
      CtxTypes Γ vs → CtxLevels vs → CtxTypes Δ ls → tf.wfCheck Γ Δ = true →
      liveVarsWith dl dld vs.length (denote K KL0 tf vs ls) = liveVarsFlat dl dld vs.length tf) ∧
    (∀ {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig) {Γ Δ vs ls} {_inLD : Nat}
      {_inLE : Trie ((ts : List Ty) × KL0 ts)} (_ : Unit),
      CtxTypes Γ vs → CtxLevels vs → CtxTypes Δ ls → tb.wfCheck Γ Δ = true →
      liveVarsBWith dl dld vs.length (denoteB K KL0 tb vs ls) =
        liveVarsBFlat dl dld vs.length tb) := by
  refine scanSim_mutual (L₁ := KL0) (L₂ := KL0) ⟨
    fun g op _ hΓ hvl _ hwf ih => by
      frecipe lvTup1 wf_let (op.args) liveVarsWith liveVarsFlat (fun _ => ()),
    @fun _ _ _ vs _ _ _ g _ _ _ _ _ _ ih => by
      frecipe lvCons0 liveVarsWith liveVarsFlat (fun _ => ()),
    @fun _ _ _ vs _ _ _ g _ _ _ _ _ _ ih => by
      frecipe lvCons0 liveVarsWith liveVarsFlat (fun _ => ()),
    @fun _ _ _ vs _ _ _ g _ a _ hΓ hvl _ hwf ih => by
      frecipe lvLoadR liveVarsWith liveVarsFlat (fun _ => ()),
    fun g v a _ hΓ hvl _ hwf ih => by frecipe lvStoreR liveVarsWith liveVarsFlat (fun _ => ()),
    fun g _ _ args _ hΓ hvl _ hwf ih => by
      frecipe lvTup1 wf_call args liveVarsWith liveVarsFlat (fun _ => ()),
    fun g _ _ idx args _ hΓ hvl _ hwf ih => by
      frecipe lvTup2 wf_callTable idx liveVarsWith liveVarsFlat (fun _ => ()),
    fun g fn _ args _ hΓ hvl _ hwf ih => by
      frecipe lvTup2 wf_callInd fn liveVarsWith liveVarsFlat (fun _ => ()),
    fun _ _ _ ts _ _ _ _ _ _ ihb ihk => by
      dsimp only [denote, liveVarsWith, liveVarsFlat]
      have hb := ihb (ls' := [⟨ts, ()⟩]) (inLD' := 0) (inLE' := .empty) () (.cons .nil)
      have hk := ihk ()
      rw [List.length_cons] at hb; rw [pushTup_length] at hk; rw [hb, hk],
    fun g c _ _ hΓ hvl _ hwf iht ihe => by
      frecipe lvJnzR liveVarsWith liveVarsFlat (fun _ => ()) (fun _ => ()),
    fun _ j args hΓ hvl hΔ hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨_, hj'⟩ := Option.isSome_iff_exists.1 (lookupL_isSome_of_check hΔ hj)
      dsimp only [denote]; rw [hj', denoteArgs_eq_some_levelArgs hΓ hvl args ha]; rfl,
    fun _ vs' hΓ hvl _ hwf => by frecipe lvTermR vs',
    fun _ _ args hΓ hvl _ hwf => by frecipe lvTermR args,
    fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ hΔ hwf ihB ihK => by
      obtain ⟨hb, hk⟩ := wf_group hwf
      dsimp only [denote, liveVarsWith, liveVarsFlat]
      rw [ihB (inLD' := 0) (inLE' := .empty) () (CtxTypes.push _ hΔ) hb,
        ihK (inLD' := 0) (inLE' := .empty) () (CtxTypes.push _ hΔ) hk],
    fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ ihh iht => by
      dsimp only [denoteB, liveVarsBWith, liveVarsBFlat]
      have hh := ihh (); rw [pushTup_length] at hh; rw [hh, iht ()]⟩

local fc_recipe! dcePushR := "
  first
  | exact ih _ (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk
  | exact ih _ (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hmL hk"

local fc_recipe! dceSingR (ty) := "
  first
  | exact ih _ (.cons hΓ) (trieCtxMatch_singleton hm $ty _) hk
  | exact ih _ (.cons hΓ) (trieCtxMatch_singleton hm $ty _) hmL hk"

local fc_recipe! dceSingI64R := "frecipe dceSingR i64"
local fc_recipe! dceSingTR := "frecipe dceSingR t"

local fc_recipe! dceSameR := "
  first | exact ih _ hΓ hm hk | exact ih _ hΓ hm hmL hk"

local fc_recipe! dceKeepR (d1 d2 ctor nextR) := "
  cases kt with
  | letNode keep _ =>
    cases keep with
    | true => dsimp only [$d1, $d2, toTFlat]; refine congrArg $ctor ?_; frecipe $nextR
    | false => dsimp only [$d1, $d2]; frecipe $nextR
  | _ => rfl"

local fc_recipe! dceNode1R (d1 d2 ctor nextR) := "
  cases kt with
  | node1 _ => dsimp only [$d1, $d2, toTFlat]; refine congrArg $ctor ?_; frecipe $nextR
  | _ => rfl"

local fc_recipe! dceLetArm (d1 d2) := "
  obtain ⟨ha, hk⟩ := wf_let hwf
  dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm op.args ha]
  frecipe dceKeepR $d1 $d2 (TFlat.let_ _) dcePushR"

local fc_recipe! dceAddrArm (wfThm d1 d2 ctor) := "
  have hk := $wfThm hwf; dsimp only [denote]
  frecipe dceNode1R $d1 $d2 $ctor dceSingI64R"

local fc_recipe! dceLoadArm (d1 d2) := "
  obtain ⟨ha, hk⟩ := wf_load hwf
  dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hm a ha]
  frecipe dceKeepR $d1 $d2 (TFlat.load t _) dceSingTR"

local fc_recipe! dceStoreArm (d1 d2) := "
  obtain ⟨hv, ha, hk⟩ := wf_store hwf; dsimp only [denote]
  rw [denoteArg_eq_some_resolveEnvArg hΓ hm v hv, denoteArg_eq_some_resolveEnvArg hΓ hm a ha]
  frecipe dceNode1R $d1 $d2 (TFlat.store _ _) dceSameR"

local fc_recipe! dceCallArm (d1 d2) := "
  obtain ⟨ha, hk⟩ := wf_call hwf
  dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
  frecipe dceNode1R $d1 $d2 (TFlat.call f bs _ · hint) dcePushR"

local fc_recipe! dceCall2Arm (wfThm a1 d1 d2 ctor) := "
  obtain ⟨h1, ha, hk⟩ := $wfThm hwf; dsimp only [denote]
  rw [denoteArg_eq_some_resolveEnvArg hΓ hm $a1 h1,
    denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
  frecipe dceNode1R $d1 $d2 $ctor dcePushR"

local fc_recipe! dceJnzArm (d1 d2) := "
  obtain ⟨hc, ht, he⟩ := wf_jnz hwf
  dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hm c hc]
  cases kt with
  | node2 ktt kte => dsimp only [$d1, $d2, toTFlat]; rw [iht ktt ht, ihe kte he]
  | _ => rfl"

local fc_recipe! dceTermArm (args) := "
  dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm $args hwf]; rfl"

private theorem dceSweepFlat_both :
    (∀ {rs : List Ty} (tf : TFlat rs) {Γ Δ vs ls inD outD inE} (kt : KeepTree),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls →
      TrieCtxMatch inD inE vs → tf.wfCheck Γ Δ = true →
      toTFlat (dceSweep kt (denote (OptV K) KL tf vs ls)) outD ls.length =
        dceSweepFlat kt tf inD inE outD) ∧
    (∀ {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig) {Γ Δ vs ls inD outD inE}
      (kbs : KeepBlocks),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls →
      TrieCtxMatch inD inE vs → tb.wfCheck Γ Δ = true →
      toTBlocks (dceSweepB kbs (denoteB (OptV K) KL tb vs ls)) outD ls.length =
        dceSweepBFlat kbs tb inD inE outD) := by
  refine klSim_mutual ⟨
    fun kt op _ hΓ _ _ hm hwf ih => by frecipe dceLetArm dceSweep dceSweepFlat,
    fun kt sym _ hΓ _ _ hm hwf ih => by
      frecipe dceAddrArm wf_roAddr dceSweep dceSweepFlat (TFlat.roAddr sym),
    fun kt sym _ hΓ _ _ hm hwf ih => by
      frecipe dceAddrArm wf_fnAddr dceSweep dceSweepFlat (TFlat.fnAddr sym),
    fun kt t a _ hΓ _ _ hm hwf ih => by frecipe dceLoadArm dceSweep dceSweepFlat,
    fun kt v a _ hΓ _ _ hm hwf ih => by frecipe dceStoreArm dceSweep dceSweepFlat,
    @fun _ _ _ _ _ _ _ _ _ hint kt f bs args _ hΓ _ _ hm hwf ih => by
      frecipe dceCallArm dceSweep dceSweepFlat,
    fun kt tbl bs idx args _ hΓ _ _ hm hwf ih => by
      frecipe dceCall2Arm wf_callTable idx dceSweep dceSweepFlat (TFlat.callTable tbl bs _ _),
    fun kt fn bs args _ hΓ _ _ hm hwf ih => by
      frecipe dceCall2Arm wf_callInd fn dceSweep dceSweepFlat (TFlat.callInd _ bs _),
    fun kt size align ts _ _ hΓ _ _ hm hwf ihb ihk => by
      obtain ⟨hb, hk⟩ := wf_stackalloc hwf
      cases kt with
      | node2 ktb ktk =>
        dsimp only [denote, dceSweep, dceSweepFlat, toTFlat]
        have hcl : CtxLevels ([⟨ts, (0 : KL ts)⟩] : List ((ts : List Ty) × KL ts)) :=
          CtxLevels.nil.cons ts
        exact congr
          (congrArg (TFlat.stackalloc size align ts)
            (ihb (ls' := [⟨ts, 0⟩]) ktb (.cons hΓ) (.cons .nil) hcl
              (trieCtxMatch_singleton hm i64 _) hb))
          (ihk ktk (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk)
      | _ => rfl,
    fun kt c _ _ hΓ _ _ hm hwf iht ihe => by frecipe dceJnzArm dceSweep dceSweepFlat,
    fun _ j args hΓ hΔ hll hm hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨_, hlk, hidx⟩ := lookupL_jump_eq hΔ hll hj
      dsimp only [denote]; rw [hlk, denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
      dsimp only [dceSweep, dceSweepFlat, toTFlat]; rw [hidx],
    fun _ vs' hΓ _ _ hm hwf => by frecipe dceTermArm vs',
    fun _ _ args hΓ _ _ hm hwf => by frecipe dceTermArm args,
    fun _ _ _ _ _ _ => rfl,
    fun kt _ _ _ hΔ hll _ hwf ihB ihK => by
      obtain ⟨hb, hk⟩ := wf_group hwf
      cases kt with
      | groupNode kbs ktk =>
        dsimp only [denote, dceSweep, dceSweepFlat, toTFlat]
        have hb' := ihB kbs (ctxTypes_pushTup_rev _ hΔ) hll.pushTup hb
        have hk' := ihK ktk (ctxTypes_pushTup_rev _ hΔ) hll.pushTup hk
        rw [pushTup_length] at hb' hk'; rw [hb', hk']
      | _ => rfl,
    fun _ _ _ _ _ _ => rfl,
    fun kbs _ _ hΓ _ _ hm hwf ihb ihbs => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      cases kbs with
      | cons kh kt =>
        dsimp only [denoteB, dceSweepB, dceSweepBFlat, toTBlocks]
        rw [ihb kh (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hb, ihbs kt hbs]
      | nil =>
        dsimp only [denoteB, dceSweepB, dceSweepBFlat, toTBlocks]
        exact congrArg (TBlocks.cons .hlt) (ihbs .nil hbs)⟩

public section

theorem dceWithFlat_eq (dl dld : Bool) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    dceWithFlat dl dld as tf = reifyFunc (Func.dceWith dl dld (denoteFunc (as := as) tf)) := by
  have hlen : (pushTup (Tup.levels as 0) []).length = as.length := by
    rw [pushTup_length]; simp
  have hlive := (liveVarsFlat_both dl dld).1 (_inLD := 0) (_inLE := .empty) tf ()
    (CtxTypes.push (Tup.levels as 0) .nil) (CtxLevels.pushTup CtxLevels.nil) .nil hwf
  rw [hlen] at hlive
  have hm := trieCtxMatch_initEnv (fun x _ => some x) as
  have hm' : TrieCtxMatch as.length (initEnv (fun x _ => some x) as)
      (pushTup (someTup as (Tup.levels as 0)) []) := by
    rwa [← tupFreshWith_some_eq (Tup.levels as 0) 0]
  have hsweep := dceSweepFlat_both.1 tf (liveVarsFlat dl dld as.length tf).2
    (CtxTypes.push _ .nil) .nil CtxLevels.nil hm' hwf (outD := as.length)
  dsimp only [dceWithFlat, reifyFunc, Func.dceWith, denoteFunc] at hsweep ⊢
  rw [hlive]; exact hsweep.symm

theorem denoteFunc_dceWithFlat (dl dld : Bool) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (dceWithFlat dl dld as tf) =
      Func.dceWith dl dld (denoteFunc (as := as) tf) :=
  denoteFunc_of_flat_eq (Func.dceWith_wf dl dld) tf hwf (dceWithFlat_eq dl dld tf hwf)

theorem dceWithFlat_wfCheck (dl dld : Bool) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (dceWithFlat dl dld as tf).wfCheck (pushTypes as []) [] = true :=
  wfCheck_of_flat_eq (Func.dceWith_wf dl dld) tf hwf (dceWithFlat_eq dl dld tf hwf)

theorem dceFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    dceFlat as tf = reifyFunc (Func.dce (denoteFunc (as := as) tf)) :=
  dceWithFlat_eq true false tf hwf

flat_pass_corollaries dceFlat, Func.dce, Func.dce_wf,
  dceFlat_eq, denoteFunc_dceFlat, dceFlat_wfCheck,
  dceFlatFn, dceFlatFn_toFn, dceFlatFn_wfCheck

theorem deadLoadElimFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    deadLoadElimFlat as tf = reifyFunc (Func.deadLoadElim (denoteFunc (as := as) tf)) :=
  dceWithFlat_eq false true tf hwf

flat_pass_corollaries deadLoadElimFlat, Func.deadLoadElim, Func.deadLoadElim_wf,
  deadLoadElimFlat_eq, denoteFunc_deadLoadElimFlat, deadLoadElimFlat_wfCheck,
  deadLoadElimFlatFn, deadLoadElimFlatFn_toFn, deadLoadElimFlatFn_wfCheck

end

/-! ## 2. `dcePWithFlat` and `dcePFlat` Simulation Proofs -/

section DceParamProofs
open DceParam

private theorem liveVarsPFlat_both (dl dld : Bool) :
    (∀ {rs : List Ty} (tf : TFlat rs) {Γ Δ vs ls inLD inLE} (g : PTree),
      CtxTypes Γ vs → CtxLevels vs → (CtxTypes Δ ls ∧ TrieCtxMatch inLD inLE ls) →
      tf.wfCheck Γ Δ = true →
      liveVarsP dl dld g vs.length (denote K KLM tf vs ls) =
        liveVarsPFlat dl dld g vs.length inLD inLE tf) ∧
    (∀ {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig) {Γ Δ vs ls inLD inLE}
      (gb : PBlocks),
      CtxTypes Γ vs → CtxLevels vs → (CtxTypes Δ ls ∧ TrieCtxMatch inLD inLE ls) →
      tb.wfCheck Γ Δ = true →
      liveVarsBP dl dld gb vs.length (denoteB K KLM tb vs ls) =
        liveVarsBPFlat dl dld gb vs.length inLD inLE tb) := by
  refine scanSim_mutual (L₁ := Mask) (L₂ := KLM) ⟨
    fun g op _ hΓ hvl _ hwf ih => by
      frecipe lvTup1 wf_let (op.args) liveVarsP liveVarsPFlat DceParam.PTree.sub1,
    fun g _ _ _ _ _ _ ih => by frecipe lvCons0 liveVarsP liveVarsPFlat DceParam.PTree.sub1,
    fun g _ _ _ _ _ _ ih => by frecipe lvCons0 liveVarsP liveVarsPFlat DceParam.PTree.sub1,
    fun g _ a _ hΓ hvl _ hwf ih => by frecipe lvLoadR liveVarsP liveVarsPFlat DceParam.PTree.sub1,
    fun g v a _ hΓ hvl _ hwf ih => by frecipe lvStoreR liveVarsP liveVarsPFlat DceParam.PTree.sub1,
    fun g _ _ args _ hΓ hvl _ hwf ih => by
      frecipe lvTup1 wf_call args liveVarsP liveVarsPFlat DceParam.PTree.sub1,
    fun g _ _ idx args _ hΓ hvl _ hwf ih => by
      frecipe lvTup2 wf_callTable idx liveVarsP liveVarsPFlat DceParam.PTree.sub1,
    fun g fn _ args _ hΓ hvl _ hwf ih => by
      frecipe lvTup2 wf_callInd fn liveVarsP liveVarsPFlat DceParam.PTree.sub1,
    fun g _ _ ts _ _ _ _ _ _ ihb ihk => by
      dsimp only [denote, liveVarsP, liveVarsPFlat]
      have hmLb : TrieCtxMatch 1 (Trie.empty.insert 0 ⟨ts, maskOf ts []⟩)
          ([⟨ts, maskOf ts []⟩] : List ((ts : List Ty) × Mask ts)) := by
        simpa only [insertTupEnv, pushTup, List.length_singleton, Nat.zero_add] using
          trieCtxMatch_insertTupEnv (TrieCtxMatch.empty (f := Mask))
            (ts := [ts]) (maskOf ts [], ())
      have hb := ihb g.subT ⟨.cons .nil, hmLb⟩
      have hk := ihk g.subE
      rw [List.length_cons] at hb; rw [pushTup_length] at hk; rw [hb, hk],
    fun g c _ _ hΓ hvl _ hwf iht ihe => by
      frecipe lvJnzR liveVarsP liveVarsPFlat DceParam.PTree.subT DceParam.PTree.subE,
    fun _ j args hΓ hvl hlr hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨_, hlk, hres⟩ := lookupL_eq_some_resolveLabel hlr.1 hlr.2 hj
      dsimp only [denote]; rw [hlk, denoteArgs_eq_some_levelArgs hΓ hvl args ha]
      dsimp only [liveVarsP, liveVarsPFlat]; rw [hres],
    fun _ vs' hΓ hvl _ hwf => by frecipe lvTermR vs',
    fun _ _ args hΓ hvl _ hwf => by frecipe lvTermR args,
    fun _ _ _ _ _ => rfl,
    @fun _ sig _ _ _ _ _ _ g _ _ _ _ hlr hwf ihB ihK => by
      obtain ⟨hb, hk⟩ := wf_group hwf
      dsimp only [denote, liveVarsP, liveVarsPFlat]
      rw [ihB g.subB ⟨CtxTypes.push (g.subB.masksOf sig) hlr.1,
          trieCtxMatch_insertTupEnv hlr.2 (g.subB.masksOf sig)⟩ hb,
        ihK g.subK ⟨CtxTypes.push (g.subB.masksOf sig) hlr.1,
          trieCtxMatch_insertTupEnv hlr.2 (g.subB.masksOf sig)⟩ hk],
    fun _ _ _ _ _ => rfl,
    fun gb _ _ _ _ _ _ ihh iht => by
      dsimp only [denoteB, liveVarsBP, liveVarsBPFlat]
      have hh := ihh gb.hd; rw [pushTup_length] at hh; rw [hh, iht gb.tl]⟩

private theorem iterN_liveVarsPFlat_eq (dl dld : Bool) {rs : List Ty} (tf : TFlat rs)
    {Γ Δ vs ls inLD inLE}
    (hΓ : CtxTypes Γ vs) (hvl : CtxLevels vs) (hΔ : CtxTypes Δ ls)
    (hmL : TrieCtxMatch inLD inLE ls) (hwf : tf.wfCheck Γ Δ = true) :
    ∀ rounds g,
      iterN (fun p => (liveVarsP dl dld p vs.length (denote K KLM tf vs ls)).2.1) rounds g =
      iterN (fun p => (liveVarsPFlat dl dld p vs.length inLD inLE tf).2.1) rounds g
  | 0, _ => rfl
  | n + 1, g => by
    dsimp only [iterN]
    rw [(liveVarsPFlat_both dl dld).1 tf g hΓ hvl ⟨hΔ, hmL⟩ hwf]
    exact iterN_liveVarsPFlat_eq dl dld tf hΓ hvl hΔ hmL hwf n _

private theorem dceSweepPFlat_both {rs : List Ty} :
    (∀ (tf : TFlat rs) {Γ Δ vs ls inVD outVD inLD outLD inVE inLE} (kt : PTree),
      CtxTypes Γ vs → CtxTypes Δ ls →
      TrieCtxMatch inVD inVE vs → TrieCtxMatch inLD inLE ls → tf.wfCheck Γ Δ = true →
      toTFlat (dceSweepP kt (denote (OptV K) (NLabel KL) tf vs ls)) outVD outLD =
        dceSweepPFlat kt tf inVD inVE inLD inLE outVD outLD) ∧
    (∀ {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inVD outVD inLD outLD inVE inLE} (kbs : PBlocks),
      CtxTypes Γ vs → CtxTypes Δ ls →
      TrieCtxMatch inVD inVE vs → TrieCtxMatch inLD inLE ls → tb.wfCheck Γ Δ = true →
      toTBlocks (dceSweepBP kbs (denoteB (OptV K) (NLabel KL) tb vs ls)) outVD outLD =
        dceSweepBPFlat kbs tb inVD inVE inLD inLE outVD outLD) := by
  refine relSim_mutual ⟨
    fun kt op _ hΓ _ hm hmL hwf ih => by frecipe dceLetArm dceSweepP dceSweepPFlat,
    fun kt sym _ hΓ _ hm hmL hwf ih => by
      frecipe dceAddrArm wf_roAddr dceSweepP dceSweepPFlat (TFlat.roAddr sym),
    fun kt sym _ hΓ _ hm hmL hwf ih => by
      frecipe dceAddrArm wf_fnAddr dceSweepP dceSweepPFlat (TFlat.fnAddr sym),
    fun kt t a _ hΓ _ hm hmL hwf ih => by frecipe dceLoadArm dceSweepP dceSweepPFlat,
    fun kt v a _ hΓ _ hm hmL hwf ih => by frecipe dceStoreArm dceSweepP dceSweepPFlat,
    @fun _ _ _ _ _ _ _ _ _ _ _ hint kt f bs args _ hΓ _ hm hmL hwf ih => by
      frecipe dceCallArm dceSweepP dceSweepPFlat,
    fun kt tbl bs idx args _ hΓ _ hm hmL hwf ih => by
      frecipe dceCall2Arm wf_callTable idx dceSweepP dceSweepPFlat (TFlat.callTable tbl bs _ _),
    fun kt fn bs args _ hΓ _ hm hmL hwf ih => by
      frecipe dceCall2Arm wf_callInd fn dceSweepP dceSweepPFlat (TFlat.callInd _ bs _),
    fun kt size align ts _ _ hΓ _ hm hmL hwf ihb ihk => by
      obtain ⟨hb, hk⟩ := wf_stackalloc hwf
      cases kt with
      | node2 ktb ktk =>
        dsimp only [denote, dceSweepP, dceSweepPFlat, toTFlat]
        have hmLb : TrieCtxMatch 1 (Trie.empty.insert 0 ⟨ts, NLabel.keepAll (0 : KL ts)⟩)
            ([⟨ts, NLabel.keepAll 0⟩] : List ((ts : List Ty) × NLabel KL ts)) := by
          simpa only [insertTupEnv, pushTup, List.length_singleton, Nat.zero_add] using
            trieCtxMatch_insertTupEnv (TrieCtxMatch.empty (f := NLabel KL))
              (ts := [ts]) (NLabel.keepAll 0, ())
        exact congr
          (congrArg (TFlat.stackalloc size align ts)
            (ihb ktb (.cons hΓ) (.cons .nil) (trieCtxMatch_singleton hm i64 _) hmLb hb))
          (ihk ktk (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hmL hk)
      | _ => rfl,
    fun kt c _ _ hΓ _ hm _ hwf iht ihe => by frecipe dceJnzArm dceSweepP dceSweepPFlat,
    fun _ j args hΓ hΔ hm hmL hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨nl, hlk, hres⟩ := lookupL_eq_some_resolveLabel hΔ hmL hj
      dsimp only [denote]; rw [hlk, denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
      cases nl with | mk m l => dsimp only [dceSweepP, dceSweepPFlat, toTFlat]; rw [hres]; rfl,
    fun _ vs' hΓ _ hm _ hwf => by frecipe dceTermArm vs',
    fun _ _ args hΓ _ hm _ hwf => by frecipe dceTermArm args,
    fun _ _ _ _ _ _ => rfl,
    @fun sig _ Δ _ _ _ _ _ outLD _ _ kt bodies k _ hΔ _ hmL hwf ihB ihK => by
      obtain ⟨hb, hk⟩ := wf_group hwf
      cases kt with
      | groupNode kbs ktk =>
        dsimp only [denote, dceSweepP, dceSweepPFlat, toTFlat]
        let wrappedL := DceParam.wrapLabels sig (kbs.masksOf sig)
          (Tup.levels (DceParam.narrowSig sig (kbs.masksOf sig)) outLD)
        rw [ihB kbs (CtxTypes.push wrappedL hΔ) (trieCtxMatch_insertTupEnv hmL wrappedL) hb,
          ihK ktk (CtxTypes.push wrappedL hΔ) (trieCtxMatch_insertTupEnv hmL wrappedL) hk]
      | _ => rfl,
    fun _ _ _ _ _ _ => rfl,
    fun kbs b bs hΓ _ hmV hmL hwf ihb ihbs => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      dsimp only [denoteB, dceSweepBP, dceSweepBPFlat, toTBlocks]
      rw [ihb kbs.hd (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hmL hb,
        ihbs kbs.tl hbs, dceSweepBPFlat]⟩

public section

theorem dcePWithFlat_eq (dl dld : Bool) (rounds : Nat := 0) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    dcePWithFlat dl dld rounds as tf =
      reifyFunc (Func.dcePWith dl dld rounds (denoteFunc (as := as) tf)) := by
  have hΓ : CtxTypes (pushTypes as []) (pushTup (Tup.levels as 0) []) :=
    CtxTypes.push (Tup.levels as 0) .nil
  have hvl : CtxLevels (pushTup (Tup.levels as 0) []) := CtxLevels.pushTup CtxLevels.nil
  have hlen : (pushTup (Tup.levels as 0) []).length = as.length := by
    rw [pushTup_length]; simp
  have hiter := iterN_liveVarsPFlat_eq dl dld tf hΓ hvl .nil TrieCtxMatch.empty hwf rounds .leaf
  rw [hlen] at hiter
  have hr := (liveVarsPFlat_both dl dld).1 tf
    (iterN (fun p => (liveVarsPFlat dl dld p as.length 0 .empty tf).2.1) rounds .leaf)
    hΓ hvl ⟨.nil, TrieCtxMatch.empty⟩ hwf
  rw [hlen] at hr
  dsimp only [dcePWithFlat, Func.dcePWith, denoteFunc]
  simp only [hiter, hr]
  split
  · dsimp only [reifyFunc]
    have hm := trieCtxMatch_initEnv (fun x _ => some x) as
    have hm' : TrieCtxMatch as.length (initEnv (fun x _ => some x) as)
        (pushTup (someTup as (Tup.levels as 0)) []) := by
      rwa [← tupFreshWith_some_eq (Tup.levels as 0) 0]
    have hsweep := dceSweepPFlat_both.1 tf
      (liveVarsPFlat dl dld
        (iterN (fun p => (liveVarsPFlat dl dld p as.length 0 .empty tf).2.1) rounds .leaf)
        as.length 0 .empty tf).2.1
      (CtxTypes.push _ .nil) .nil hm' TrieCtxMatch.empty hwf
      (outVD := as.length) (outLD := 0)
    exact hsweep.symm
  · exact dceWithFlat_eq dl dld tf hwf

theorem denoteFunc_dcePWithFlat (dl dld : Bool) (rounds : Nat := 0) {as rs : List Ty}
    (tf : TFlat rs) (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (dcePWithFlat dl dld rounds as tf) =
      Func.dcePWith dl dld rounds (denoteFunc (as := as) tf) :=
  denoteFunc_of_flat_eq (Func.dcePWith_wf dl dld rounds) tf hwf
    (dcePWithFlat_eq dl dld rounds tf hwf)

theorem dcePWithFlat_wfCheck (dl dld : Bool) (rounds : Nat := 0) {as rs : List Ty}
    (tf : TFlat rs) (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (dcePWithFlat dl dld rounds as tf).wfCheck (pushTypes as []) [] = true :=
  wfCheck_of_flat_eq (Func.dcePWith_wf dl dld rounds) tf hwf
    (dcePWithFlat_eq dl dld rounds tf hwf)

theorem dcePFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    dcePFlat as tf = reifyFunc (Func.dceP (denoteFunc (as := as) tf)) :=
  dcePWithFlat_eq true false 0 tf hwf

flat_pass_corollaries dcePFlat, Func.dceP, Func.dceP_wf,
  dcePFlat_eq, denoteFunc_dcePFlat, dcePFlat_wfCheck,
  dcePFlatFn, dcePFlatFn_toFn, dcePFlatFn_wfCheck

end

end DceParamProofs

end OptFlatCfg
end LeanQbe.T
