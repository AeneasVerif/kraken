module

public import LeanQbe.T.ZeroPeel
public import LeanQbe.T.ZeroPeelLemmas1
public import LeanQbe.T.ZeroPeelLemmas2
public import LeanQbe.T.ZeroPeelLemmas3
public import LeanQbe.T.Wf
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.GroupLfpLemmas
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.PassFlatKit
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import Kraken.Mem

/-!
# Helper Lemmas for `LeanQbe.T.ZeroPeel` (Part 4: `widenFillExt` Wrap + Counted Unrolling)

Exports `widenFillExt_wp`, `widenFillExt_callsOk`, `unrollCountedSingle_wf`,
`unrollCountedSingle_wp`, `unrollCountedSingle_callsOk`, `constUnrollSingle_wf`,
`constUnrollSingle_wp`, and `constUnrollSingle_callsOk`.
-/

set_option autoImplicit false
namespace LeanQbe.T
open Std Std.ExtHashMap
namespace ZeroPeel

open PassFlatKit (pushTup_singleton)

/-! ## Section 1: `widenFillExt_wp` & `widenFillExt_callsOk` -/

private def mkFB : (is32 : Bool) → Bool → Arg K (.bits (if is32 then 32 else 64)) → FillBound
  | true => .b32
  | false => .b64

private theorem widenFillExt_wp_case {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes GOuter vs) {unrollN : Nat} (hu1 : 1 ≤ unrollN) (hu64 : unrollN ≤ 64)
    (is32 : Bool) {initArg : Arg K (.bits (if is32 then 32 else 64))} {isLt : Bool}
    {bnd : Arg K (.bits (if is32 then 32 else 64))} {stores : List StoreSpec}
    {body : TFlat rs} {m : Mem 64}
    (hwf1 : TFlat.wfCheck (pushTypes [.bits (if is32 then 32 else 64)] GOuter)
      (pushTypes [[.bits (if is32 then 32 else 64)]] DOuter) body = true)
    (hwf2 : TFlat.wfCheck (rs := rs) GOuter (pushTypes [[.bits (if is32 then 32 else 64)]] DOuter)
      (.jump (rs := rs) (ts := [.bits (if is32 then 32 else 64)]) 0 (initArg, ())) = true)
    (hm : matchMultiFillBody is32 #[] body = some (mkFB is32 isLt bnd, stores))
    (hLen1 : 1 ≤ stores.length) (_hLen8 : stores.length ≤ 8)
    (hwp : wp Γ Q X (denote Val Cont
      (.group (sig := [[.bits (if is32 then 32 else 64)]]) (.cons body .nil)
        (.jump (ts := [.bits (if is32 then 32 else 64)]) 0 (initArg, ()))) vs ls) m) :
    wp Γ Q X (denote Val Cont
      (.group (sig := [[.bits (if is32 then 32 else 64)]]) (.cons body .nil)
        (mkMultiWideWrapper (if is32 then 32 else 64) isLt initArg bnd stores
          (computeMultiStepK unrollN stores))) vs ls) m := by
  let w := if is32 then 32 else 64
  have hwEq : w = 32 ∨ w = 64 := by cases is32 <;> simp [w]
  have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
  have hRelV := ctxRel_refl_vs (vs := vs); have hRelL := ctxRel_refl_ls (ls := ls)
  have hEmpty : SymExtEnvWf GOuter [] #[] := ⟨rfl, fun _ h => by cases h⟩
  rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf2
  have hInitWf : checkArg GOuter (.bits w) initArg = true := by
    simpa [pushTypes, checkArgs, w] using hwf2.2
  have hmWf := matchMultiFillBody_wf (GOuter := GOuter)
    (D := [if is32 then i32 else i64] :: DOuter) (is32 := is32) body hEmpty
    (show body.wfCheck ([] ++ (if is32 then i32 else i64) :: GOuter)
        ([if is32 then i32 else i64] :: DOuter) = true by
      cases is32 <;> simpa [pushTypes] using hwf1) hm
  have hBndWf : checkArg GOuter (.bits w) bnd = true := by cases is32 <;> exact hmWf.1.2
  have hStep := computeMultiStepK_spec unrollN stores hu1 hu64 hLen1
    (fun s hs => (hmWf.2 s hs).2.2)
  obtain ⟨initA, hdInit⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hInitWf)
  obtain ⟨bndA, hdBnd⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hBndWf)
  let bodies : Tup Cont [[.bits w]] → Blocks Val Cont rs [[.bits w]] := fun Js =>
    denoteB Val Cont (.cons (ts := [.bits w]) body .nil) vs (pushTup Js ls)
  have hWfB (Js₁ Js₂ : Tup Cont [[.bits w]]) :
      WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
        (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls) (bodies Js₁) (bodies Js₂) :=
    denoteB_wf (.cons (ts := [.bits w]) body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [denote_group_eq] at hwp ⊢
  rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := [.bits w]) 0 (initArg, ())) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))]
    at hwp
  rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
    denote_wf (mkMultiWideWrapper w isLt initArg bnd stores (computeMultiStepK unrollN stores))
      hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))]
  let JLoop : Cont [.bits w] := (lfp Γ Q X bodies).fst
  have hPushJs : pushTup (lfp Γ Q X bodies) ls = ⟨[.bits w], JLoop⟩ :: ls := by
    cases hEq : lfp Γ Q X bodies with | mk jl u => cases u; dsimp only [JLoop]; rw [hEq]; rfl
  have hJInit : JLoop (initA.val, ()) m := by
    rw [hPushJs, denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hdInit] at hwp
    simpa [wp_jump, vals, Arg.val] using hwp
  cases is32 with
  | true =>
    obtain ⟨isLt', bnd', ss, hFb, hF2, hBodyMatched⟩ :=
      matchMultiFillBody_spec (Γ := Γ) (Q := Q) (X := X) (vsOuter := vs) (ls := ls)
        (is32 := true) (JLoop := JLoop) hCtxV body hEmpty
        (by simpa [pushTypes] using hwf1) hm
    dsimp only [mkFB] at hFb; cases hFb
    have hStepScal : ∀ (i' : BitVec 32) (m' : Mem 64),
        i'.toNat < bndA.val.toNat → JLoop (i', ()) m' →
        ScalarChainOk m' (bv64OfW i') ss ∧
        JLoop (i' + BitVec.ofNat 32 1, ()) (applyScalarChain m' (bv64OfW i') ss) := by
      intro i' m' hiLt hJi
      have hUnr := lfp_unroll_single hG hD hWfB (i', ()) m' hJi
      change wp Γ Q X ((denoteB Val Cont (.cons (ts := [.bits 32]) body .nil) vs
        (pushTup (lfp Γ Q X bodies) ls)).get Member.here (i', ())) m' at hUnr
      rw [hPushJs, denoteB_cons_eq] at hUnr
      have hCmpT : cmpBoundOk true isLt i' bndA.val := by
        have hLe := Nat.le_of_lt hiLt
        dsimp only [cmpBoundOk]; cases isLt
        · exact decide_eq_true (BitVec.le_def.mpr hLe)
        · exact decide_eq_true (BitVec.lt_def.mpr hiLt)
      simpa [bv64OfW_32, incLoopVal] using
        hBodyMatched [] i' m' bndA symExtEnvMatch_empty hdBnd hCmpT hUnr
    rw [hPushJs]; dsimp only [mkMultiWideWrapper]; rw [denote_group_eq]
    exact widenFillExt_loop_wp hwEq hu1 hu64 hdInit hdBnd hLen1 hStep hF2 hJInit hStepScal rfl
  | false =>
    obtain ⟨isLt', bnd', ss, hFb, hF2, hBodyMatched⟩ :=
      matchMultiFillBody_spec (Γ := Γ) (Q := Q) (X := X) (vsOuter := vs) (ls := ls)
        (is32 := false) (JLoop := JLoop) hCtxV body hEmpty
        (by simpa [pushTypes] using hwf1) hm
    dsimp only [mkFB] at hFb; cases hFb
    have hStepScal : ∀ (i' : BitVec 64) (m' : Mem 64),
        i'.toNat < bndA.val.toNat → JLoop (i', ()) m' →
        ScalarChainOk m' (bv64OfW i') ss ∧
        JLoop (i' + BitVec.ofNat 64 1, ()) (applyScalarChain m' (bv64OfW i') ss) := by
      intro i' m' hiLt hJi
      have hUnr := lfp_unroll_single hG hD hWfB (i', ()) m' hJi
      change wp Γ Q X ((denoteB Val Cont (.cons (ts := [.bits 64]) body .nil) vs
        (pushTup (lfp Γ Q X bodies) ls)).get Member.here (i', ())) m' at hUnr
      rw [hPushJs, denoteB_cons_eq] at hUnr
      have hCmpT : cmpBoundOk false isLt i' bndA.val := by
        have hLe := Nat.le_of_lt hiLt
        dsimp only [cmpBoundOk]; cases isLt
        · exact decide_eq_true (BitVec.le_def.mpr hLe)
        · exact decide_eq_true (BitVec.lt_def.mpr hiLt)
      simpa [bv64OfW_64, incLoopVal] using
        hBodyMatched [] i' m' bndA symExtEnvMatch_empty hdBnd hCmpT hUnr
    rw [hPushJs]; dsimp only [mkMultiWideWrapper]; rw [denote_group_eq]
    exact widenFillExt_loop_wp hwEq hu1 hu64 hdInit hdBnd hLen1 hStep hF2 hJInit hStepScal rfl

public theorem widenFillExt_wp {Γ : Env} {rs ts0 : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes GOuter vs) (_hCtxL : CtxTypes DOuter ls)
    {unrollN : Nat} {body k res : TFlat rs} {m : Mem 64}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hw : widenFillExt unrollN ts0 body k = some res)
    (hwp : wp Γ Q X (denote Val Cont (.group (@TBlocks.cons rs ts0 [] body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont res vs ls) m := by
  obtain ⟨hu1, hu64, hCase⟩ := widenFillExt_eq_some hw
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  rcases hCase with ⟨rfl, initArg, isLt, bnd, stores, rfl, hm, h1, h8, rfl⟩ |
      ⟨rfl, initArg, isLt, bnd, stores, rfl, hm, h1, h8, rfl⟩
  · exact widenFillExt_wp_case hCtxV hu1 hu64 true hwf.1 hwf.2 hm h1 h8 hwp
  · exact widenFillExt_wp_case hCtxV hu1 hu64 false hwf.1 hwf.2 hm
      (Nat.le_trans (by decide) h1) h8 hwp

private theorem mkSeqStoresGo_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (fill64 : BitVec 64) (cont : Nat → TFlat rs)
    (hCont : ∀ d, PassFlatKit.callsOkTF allowed exits (cont d)) :
    ∀ (m r : Nat), PassFlatKit.callsOkTF allowed exits (mkSeqStoresGo fill64 m r cont)
  | m, 0 => hCont (m - 1)
  | m, r + 1 => by
    dsimp only [mkSeqStoresGo]
    simp only [PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_store]
    exact mkSeqStoresGo_callsOk fill64 cont hCont (m + 1) r

private theorem mkSeqStores_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (fill64 : BitVec 64) (cont : Nat → TFlat rs)
    (hCont : ∀ d, PassFlatKit.callsOkTF allowed exits (cont d)) :
    ∀ n64, PassFlatKit.callsOkTF allowed exits (mkSeqStores fill64 n64 cont)
  | 0 => by simp [mkSeqStores]
  | r + 1 => by
    dsimp only [mkSeqStores]; simp only [PassFlatKit.callsOkTF_store]
    exact mkSeqStoresGo_callsOk fill64 cont hCont 1 r

private theorem emitWideStreams_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (w stepK : Nat) :
    (stores : List StoreSpec) → ∀ (d iD i64D : Nat),
      PassFlatKit.callsOkTF allowed exits (emitWideStreams (rs := rs) w stepK stores d iD i64D)
  | [], _, _, _ => by simp [emitWideStreams]
  | st :: rest, d, iD, i64D => by
    dsimp only [emitWideStreams]
    have hAfterOff : ∀ d1 iD1 i64D1 idx,
        PassFlatKit.callsOkTF allowed exits
          (if (st.shift == 0) = true then
            TFlat.let_ (op2 (.add i64) (tArgShift d1 st.base) idx)
              (mkSeqStores (rs := rs) st.fill64 (stepK / (8 >>> st.shift)) (fun pushed =>
                emitWideStreams w stepK rest (d1 + 1 + pushed)
                  (iD1 + 1 + pushed) (i64D1 + 1 + pushed)))
          else
            TFlat.let_ (op2 (.shl i64) idx (.imm (BitVec.ofNat 64 st.shift)))
              (TFlat.let_ (op2 (.add i64) (tArgShift (d1 + 1) st.base) (.var 0))
                (mkSeqStores (rs := rs) st.fill64 (stepK / (8 >>> st.shift)) (fun pushed =>
                  emitWideStreams w stepK rest (d1 + 1 + 1 + pushed)
                    (iD1 + 1 + 1 + pushed) (i64D1 + 1 + 1 + pushed))))) := by
      intro d1 iD1 i64D1 _; split
      · simp only [PassFlatKit.callsOkTF_let]
        exact mkSeqStores_callsOk st.fill64 _ (fun p => emitWideStreams_callsOk w stepK rest _ _ _)
          _
      · simp only [PassFlatKit.callsOkTF_let]
        exact mkSeqStores_callsOk st.fill64 _ (fun p => emitWideStreams_callsOk w stepK rest _ _ _)
          _
    cases st.off?
    · exact hAfterOff d iD i64D _
    · simp only [PassFlatKit.callsOkTF_let]; exact hAfterOff _ _ _ _

private theorem mkPairChecks_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (w : Nat) (initArg : Arg K (.bits w)) :
    (pairs : List ((Nat × Nat) × (Nat × Nat))) → (d : Nat) →
      PassFlatKit.callsOkTF allowed exits (mkPairChecks (rs := rs) w initArg pairs d)
  | [], _ => by simp [mkPairChecks]
  | _ :: rest, d => by
    dsimp only [mkPairChecks]
    simp only [PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_jnz, PassFlatKit.callsOkTF_jump,
      and_true]
    exact mkPairChecks_callsOk w initArg rest (d + 3)

private theorem mkStreamBounds_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (w : Nat) (initArg : Arg K (.bits w)) (rL iL : Nat) :
    (stores : List StoreSpec) → (d : Nat) → (ivs : List (Nat × Nat)) →
      PassFlatKit.callsOkTF allowed exits (mkStreamBounds (rs := rs) w initArg rL iL stores d ivs)
  | [], d, ivs => mkPairChecks_callsOk w initArg (allIdxPairs ivs) d
  | st :: rest, d, ivs => by
    dsimp only [mkStreamBounds]
    cases st.off? <;> cases hS : st.shift == 0 <;>
      simp only [Bool.false_eq_true, ite_true, ite_false,
        PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_jnz,
        PassFlatKit.callsOkTF_jump, and_true] <;>
      exact mkStreamBounds_callsOk w initArg rL iL rest _ _

private theorem mkMultiWideWrapper_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (w : Nat) (isLt : Bool) (initArg bound : Arg K (.bits w))
    (stores : List StoreSpec) (stepK : Nat) :
    PassFlatKit.callsOkTF allowed exits
      (mkMultiWideWrapper (rs := rs) w isLt initArg bound stores stepK) := by
  dsimp only [mkMultiWideWrapper, mkMultiWideBody, mkDisjointCheck]
  simp only [PassFlatKit.callsOkTF_group, PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil,
    PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_jnz, PassFlatKit.callsOkTF_jump, and_true]
  refine ⟨by split <;> simp [emitWideStreams_callsOk], ?_⟩
  split
  · cases isLt <;> simp
  · cases isLt <;>
      · simp only [PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_jnz,
          PassFlatKit.callsOkTF_jump, and_true]
        split <;> try split
        · simp [mkStreamBounds_callsOk (rs := rs)]
        · simp [mkStreamBounds_callsOk (rs := rs)]
        · simp

public theorem widenFillExt_callsOk {allowed : List SigEntry} {exits : List Sym} {rs ts0 : List Ty}
    {unrollN : Nat} {body k res : TFlat rs}
    (hb : PassFlatKit.callsOkTF allowed exits body)
    (hw : widenFillExt unrollN ts0 body k = some res) :
    PassFlatKit.callsOkTF allowed exits res := by
  obtain ⟨_, _, hCase⟩ := widenFillExt_eq_some hw
  rcases hCase with ⟨rfl, initArg, isLt, bnd, stores, rfl, _, _, _, rfl⟩ |
      ⟨rfl, initArg, isLt, bnd, stores, rfl, _, _, _, rfl⟩ <;>
    simp [hb, mkMultiWideWrapper_callsOk]

public abbrev IvTy (is32 : Bool) : Ty := if is32 then i32 else i64

@[expose] public def mkFBTy : (is32 : Bool) → Bool → Arg K (IvTy is32) → FillBound
  | true => .b32
  | false => .b64

@[expose] public def bvToNatW : {is32 : Bool} → Val (IvTy is32) → Nat
  | true, v => v.toNat
  | false, v => v.toNat

public theorem bvToNatW_lt : ∀ {is32 : Bool} (v : Val (IvTy is32)),
    bvToNatW v < 2 ^ (if is32 then 32 else 64)
  | true, v => v.isLt
  | false, v => v.isLt

/-! ## Section 2: `stripJnzTrue` & `inlineJumpTarget` Helpers -/

public theorem wfCheckB_cons_nil {rs : List Ty} (G : List Ty) (D : List (List Ty))
    (ts : List Ty) (b : TFlat rs) :
    (TBlocks.cons (ts := ts) b .nil).wfCheck G D = b.wfCheck (pushTypes ts G) D := by
  rw [wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true]

public theorem wfCheck_stripJnzTrue {rs : List Ty} :
    (tf : TFlat rs) → (G : List Ty) → (D : List (List Ty)) →
    tf.wfCheck G D = true → (stripJnzTrue tf).wfCheck G D = true
  | .let_ _ k, G, D, h => by
    dsimp only [stripJnzTrue]; rw [wfCheck_let_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfCheck_stripJnzTrue k _ D h.2⟩
  | .jnz _ _ _, G, D, h => by
    dsimp only [stripJnzTrue]; rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    exact h.1.2
  | .load _ _ _, _, _, h | .store _ _ _, _, _, h | .call _ _ _ _, _, _, h
  | .jump _ _, _, _, h | .ret _, _, _, h | .exit _ _, _, _, h
  | .hlt, _, _, h | .group _ _, _, _, h => h

public theorem callsOk_stripJnzTrue {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} : (tf : TFlat rs) →
    PassFlatKit.callsOkTF allowed exits tf →
    PassFlatKit.callsOkTF allowed exits (stripJnzTrue tf)
  | .let_ _ k, h => by
    dsimp only [stripJnzTrue]; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact callsOk_stripJnzTrue k h
  | .jnz _ _ _, h => by
    dsimp only [stripJnzTrue]; simp only [PassFlatKit.callsOkTF_jnz] at h
    exact h.1
  | .load _ _ _, h | .store _ _ _, h | .call _ _ _ _, h
  | .jump _ _, h | .ret _, h | .exit _ _, h | .hlt, h | .group _ _, h => h

public theorem callsOk_stripJnzFalse {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} : (tf : TFlat rs) →
    PassFlatKit.callsOkTF allowed exits tf →
    PassFlatKit.callsOkTF allowed exits (stripJnzFalse tf)
  | .let_ _ k, h => by
    dsimp only [stripJnzFalse]; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact callsOk_stripJnzFalse k h
  | .jnz _ _ _, h => by
    dsimp only [stripJnzFalse]; simp only [PassFlatKit.callsOkTF_jnz] at h
    exact h.2
  | .load _ _ _, h | .store _ _ _, h | .call _ _ _ _, h
  | .jump _ _, h | .ret _, h | .exit _ _, h | .hlt, h | .group _ _, h => h

mutual
public theorem callsOk_unshiftLabelsTFlat {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (dl : Nat) : (tf : TFlat rs) →
    PassFlatKit.callsOkTF allowed exits tf →
    PassFlatKit.callsOkTF allowed exits (unshiftLabelsTFlat dl tf)
  | .let_ _ k, h => by
    unfold unshiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact callsOk_unshiftLabelsTFlat dl k h
  | .load _ _ k, h => by
    unfold unshiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_load] at h ⊢
    exact callsOk_unshiftLabelsTFlat dl k h
  | .store _ _ k, h => by
    unfold unshiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_store] at h ⊢
    exact callsOk_unshiftLabelsTFlat dl k h
  | .call _ _ _ k, h => by
    unfold unshiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_call] at h ⊢
    exact ⟨h.1, callsOk_unshiftLabelsTFlat dl k h.2⟩
  | .jnz _ t e, h => by
    unfold unshiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_jnz] at h ⊢
    exact ⟨callsOk_unshiftLabelsTFlat dl t h.1, callsOk_unshiftLabelsTFlat dl e h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => by unfold unshiftLabelsTFlat; trivial
  | .exit _ _, h => by unfold unshiftLabelsTFlat; exact h
  | .group (sig := sig) bs k, h => by
    unfold unshiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_group] at h ⊢
    exact ⟨callsOkB_unshiftLabelsTBlocks (dl + sig.length) bs h.1,
      callsOk_unshiftLabelsTFlat (dl + sig.length) k h.2⟩

private theorem callsOkB_unshiftLabelsTBlocks {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (dl : Nat) : {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    PassFlatKit.callsOkBs allowed exits bs →
    PassFlatKit.callsOkBs allowed exits (unshiftLabelsTBlocks dl bs)
  | _, .nil, _ => by unfold unshiftLabelsTBlocks; simp [PassFlatKit.callsOkBs_nil]
  | _, .cons b bs, h => by
    unfold unshiftLabelsTBlocks; simp only [PassFlatKit.callsOkBs_cons] at h ⊢
    exact ⟨callsOk_unshiftLabelsTFlat dl b h.1, callsOkB_unshiftLabelsTBlocks dl bs h.2⟩
end

private theorem wfCheck_checkJoinEntry0 {rs : List Ty} {GOuter : List Ty} {is32 : Bool} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array SymExt} →
    {DPre DMid DPost : List (List Ty)} → 1 ≤ DPre.length →
    checkJoinEntry0 is32 env DPre.length tf = true →
    tf.wfCheck (GLocal ++ (if is32 then i32 else i64) :: GOuter)
      (DPre ++ [if is32 then i32 else i64] :: DPost) = true →
    tf.wfCheck (GLocal ++ (if is32 then i32 else i64) :: GOuter)
      (DPre ++ [if is32 then i32 else i64] :: (DMid ++ DPost)) = true
  | .let_ (ts := ts) _ k, GLocal, _, DPre, DMid, DPost, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    rw [wfCheck_let_eq, Bool.and_eq_true] at hwf ⊢
    have hRec := wfCheck_checkJoinEntry0 k (GLocal := pushTypes ts GLocal) (DMid := DMid)
      (DPost := DPost) h1 hc.2 (by rw [← pushTypes_append]; exact hwf.2)
    rw [← pushTypes_append] at hRec
    exact ⟨hwf.1, hRec⟩
  | .load t _ k, GLocal, _, DPre, DMid, DPost, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc
    rw [wfCheck_load_eq, Bool.and_eq_true] at hwf ⊢
    have hRec := wfCheck_checkJoinEntry0 k (GLocal := t :: GLocal) (DMid := DMid)
      (DPost := DPost) h1 hc (by rw [List.cons_append]; exact hwf.2)
    rw [List.cons_append] at hRec
    exact ⟨hwf.1, hRec⟩
  | .store _ _ k, _, _, _, _, _, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc
    rw [wfCheck_store_eq, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, wfCheck_checkJoinEntry0 k h1 hc hwf.2⟩
  | .jnz _ t e, _, _, _, _, _, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨hwf.1.1, wfCheck_checkJoinEntry0 t h1 hc.1 hwf.1.2⟩,
      wfCheck_checkJoinEntry0 e h1 hc.2 hwf.2⟩
  | .jump j args, _, _, DPre, DMid, DPost, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc
    by_cases hj0 : j == 0
    · rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf ⊢
      have hEq0 : j = 0 := beq_iff_eq.mp hj0; subst hEq0
      rcases DPre with _ | ⟨d0, dr⟩; · simp at h1
      simp only [List.cons_append, listGet?_cons_zero_eq] at hwf ⊢; exact hwf
    · rw [ite_eq_right (by simp [hj0])] at hc
      by_cases hjT : j == DPre.length
      · have hEqT : j = DPre.length := beq_iff_eq.mp hjT; subst hEqT
        rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf ⊢
        have hL1 : listGet? (DPre ++ [if is32 then i32 else i64] :: DPost) DPre.length =
            some [if is32 then i32 else i64] := by
          rw [listGet?_append_drop DPre _ DPre.length (Nat.le_refl _), Nat.sub_self,
            listGet?_cons_zero_eq]
        have hL2 : listGet? (DPre ++ [if is32 then i32 else i64] :: (DMid ++ DPost)) DPre.length =
            some [if is32 then i32 else i64] := by
          rw [listGet?_append_drop DPre _ DPre.length (Nat.le_refl _), Nat.sub_self,
            listGet?_cons_zero_eq]
        rw [hL1] at hwf; rw [hL2]; exact hwf
      · rw [ite_eq_right (by simp [hjT])] at hc; cases hc
  | .call _ _ _ _, _, _, _, _, _, _, hc, _ | .ret _, _, _, _, _, _, _, hc, _
  | .exit _ _, _, _, _, _, _, _, hc, _ | .hlt, _, _, _, _, _, _, hc, _
  | .group _ _, _, _, _, _, _, _, hc, _ => by
    dsimp only [checkJoinEntry0] at hc; cases hc

public theorem checkTrueArmCounted_group_one {rs : List Ty} (is32 : Bool)
    (env : Array SymExt) (l : Nat) (ts1 : List Ty) (b1 k1 : TFlat rs) :
    checkTrueArmCounted is32 env l (.group (sig := [ts1]) (.cons b1 .nil) k1) =
      (zpJumps 0 b1 == 0 &&
        checkTrueArmCounted is32 (env ++ (ts1.map fun _ => .other).toArray) (l + 1) b1 &&
        checkJoinEntry0 is32 env (l + 1) k1) := rfl

public theorem wfCheck_checkTrueArmCounted {rs : List Ty} {GOuter : List Ty} {is32 : Bool} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array SymExt} →
    {DPre DMid DPost : List (List Ty)} →
    checkTrueArmCounted is32 env DPre.length tf = true →
    tf.wfCheck (GLocal ++ (if is32 then i32 else i64) :: GOuter)
      (DPre ++ [if is32 then i32 else i64] :: DPost) = true →
    tf.wfCheck (GLocal ++ (if is32 then i32 else i64) :: GOuter)
      (DPre ++ [if is32 then i32 else i64] :: (DMid ++ DPost)) = true
  | .let_ (ts := ts) _ k, GLocal, _, DPre, DMid, DPost, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    rw [wfCheck_let_eq, Bool.and_eq_true] at hwf ⊢
    have hRec := wfCheck_checkTrueArmCounted k (GLocal := pushTypes ts GLocal) (DMid := DMid)
      (DPost := DPost) hc.2 (by rw [← pushTypes_append]; exact hwf.2)
    rw [← pushTypes_append] at hRec
    exact ⟨hwf.1, hRec⟩
  | .load t _ k, GLocal, _, DPre, DMid, DPost, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc
    rw [wfCheck_load_eq, Bool.and_eq_true] at hwf ⊢
    have hRec := wfCheck_checkTrueArmCounted k (GLocal := t :: GLocal) (DMid := DMid)
      (DPost := DPost) hc (by rw [List.cons_append]; exact hwf.2)
    rw [List.cons_append] at hRec
    exact ⟨hwf.1, hRec⟩
  | .store _ _ k, _, _, _, _, _, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc
    rw [wfCheck_store_eq, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, wfCheck_checkTrueArmCounted k hc hwf.2⟩
  | .jnz _ t e, _, _, _, _, _, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨hwf.1.1, wfCheck_checkTrueArmCounted t hc.1 hwf.1.2⟩,
      wfCheck_checkTrueArmCounted e hc.2 hwf.2⟩
  | .jump j _, _, _, DPre, DMid, DPost, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    have hEqT : j = DPre.length := beq_iff_eq.mp hc.1; subst hEqT
    rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf ⊢
    have hL1 : listGet? (DPre ++ [if is32 then i32 else i64] :: DPost) DPre.length =
        some [if is32 then i32 else i64] := by
      rw [listGet?_append_drop DPre _ DPre.length (Nat.le_refl _), Nat.sub_self,
        listGet?_cons_zero_eq]
    have hL2 : listGet? (DPre ++ [if is32 then i32 else i64] :: (DMid ++ DPost)) DPre.length =
        some [if is32 then i32 else i64] := by
      rw [listGet?_append_drop DPre _ DPre.length (Nat.le_refl _), Nat.sub_self,
        listGet?_cons_zero_eq]
    rw [hL1] at hwf; rw [hL2]; exact hwf
  | .group (sig := [ts1]) (.cons b1 .nil) k, GLocal, env, DPre, DMid, DPost, hc, hwf => by
    rw [checkTrueArmCounted_group_one] at hc; rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true] at hwf ⊢
    have hb := wfCheck_checkTrueArmCounted b1 (GLocal := pushTypes ts1 GLocal)
      (DPre := ts1 :: DPre) (DMid := DMid) (DPost := DPost) hc.1.2
      (by rw [← pushTypes_append]; exact hwf.1)
    have hk := wfCheck_checkJoinEntry0 k (GLocal := GLocal) (DPre := ts1 :: DPre) (DMid := DMid)
      (DPost := DPost) (by simp) hc.2 (by simpa [pushTypes] using hwf.2)
    rw [← pushTypes_append] at hb
    exact ⟨hb, by simpa [pushTypes] using hk⟩
  | .group .nil _, _, _, _, _, _, hc, _
  | .group (.cons _ (.cons _ _)) _, _, _, _, _, _, hc, _
  | .call _ _ _ _, _, _, _, _, _, hc, _ | .ret _, _, _, _, _, _, hc, _
  | .exit _ _, _, _, _, _, _, hc, _ | .hlt, _, _, _, _, _, hc, _ => by
    change false = true at hc; cases hc

mutual
private theorem wfCheck_inlineJumpTarget {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    {GOuter : List Ty} {DOuter : List (List Ty)}
    (hNext : nextBody.wfCheck (ivTy :: GOuter) ([ivTy] :: DOuter) = true) :
    (tf : TFlat rs) → (GLocal : List Ty) → (DPre : List (List Ty)) →
    tf.wfCheck (GLocal ++ ivTy :: GOuter) (DPre ++ [ivTy] :: DOuter) = true →
    (inlineJumpTarget nextBody ivTy DPre.length GLocal.length tf).wfCheck
      (GLocal ++ ivTy :: GOuter) (DPre ++ [ivTy] :: DOuter) = true
  | .let_ (ts := ts) op k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_let_eq, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have hk := wfCheck_inlineJumpTarget nextBody ivTy hNext k (pushTypes ts GLocal) DPre
      (by rw [← pushTypes_append]; exact h.2)
    rwa [← pushTypes_append, pushTypes_length] at hk
  | .load t a k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_load_eq, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have hk := wfCheck_inlineJumpTarget nextBody ivTy hNext k (t :: GLocal) DPre h.2
    rwa [List.length_cons] at hk
  | .store v a k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_store_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfCheck_inlineJumpTarget nextBody ivTy hNext k GLocal DPre h.2⟩
  | .call f bs args k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_call_eq, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have hk := wfCheck_inlineJumpTarget nextBody ivTy hNext k (pushTypes bs GLocal) DPre
      (by rw [← pushTypes_append]; exact h.2)
    rwa [← pushTypes_append, pushTypes_length] at hk
  | .jnz c t e, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, wfCheck_inlineJumpTarget nextBody ivTy hNext t GLocal DPre h.1.2⟩,
      wfCheck_inlineJumpTarget nextBody ivTy hNext e GLocal DPre h.2⟩
  | .jump (ts := ts) j args, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]
    by_cases hj : (j == DPre.length) = true
    · have hjEq : j = DPre.length := beq_iff_eq.mp hj; subst hjEq
      rw [ite_eq_left hj]
      rw [wfCheck_jump_eq, Bool.and_eq_true, listGet?_append_drop DPre _ DPre.length
        (Nat.le_refl _), Nat.sub_self, listGet?_cons_zero_eq] at h
      dsimp only at h
      have hTs : ts = [ivTy] := by
        cases hdec : listTyDecEq [ivTy] ts with
        | isTrue heq => exact heq.symm
        | isFalse _ => rw [hdec] at h; cases h.1
      rw [dite_eq_left hTs]; subst hTs
      refine wfCheck_letBindTup args [] (GLocal ++ ivTy :: GOuter) _ h.2 ?_
      have hSh := wfCheck_shiftTFlat [ivTy] (GLocal ++ [ivTy]) GOuter
        (DPre ++ [ivTy] :: DOuter) (shiftLabelsTFlat 0 DPre.length nextBody)
      rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
      rw [List.append_assoc] at hSh; simp only [List.singleton_append] at hSh
      rw [List.nil_append, pushTypes_cons_eq, pushTypes_nil_eq, hSh]
      have hShL := wfCheck_shiftLabelsTFlat (ivTy :: GOuter) [] DPre ([ivTy] :: DOuter) nextBody
      rw [List.length_nil, List.nil_append, List.nil_append] at hShL
      rw [hShL]; exact hNext
    · rw [ite_eq_right hj]; exact h
  | .ret _, _, _, h | .exit _ _, _, _, h | .hlt, _, _, h => h
  | .group (sig := sig) bs k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_group_eq, Bool.and_eq_true] at h ⊢
    have hb := wfCheckB_inlineJumpTargetB nextBody ivTy hNext bs GLocal (pushTypes sig DPre)
      (by rw [← pushTypes_append]; exact h.1)
    have hk := wfCheck_inlineJumpTarget nextBody ivTy hNext k GLocal (pushTypes sig DPre)
      (by rw [← pushTypes_append]; exact h.2)
    rw [pushTypes_length] at hb hk
    rw [← pushTypes_append] at hb hk
    exact ⟨hb, hk⟩

private theorem wfCheckB_inlineJumpTargetB {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    {GOuter : List Ty} {DOuter : List (List Ty)}
    (hNext : nextBody.wfCheck (ivTy :: GOuter) ([ivTy] :: DOuter) = true) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → (GLocal : List Ty) → (DPre : List (List Ty)) →
    bs.wfCheck (GLocal ++ ivTy :: GOuter) (DPre ++ [ivTy] :: DOuter) = true →
    (inlineJumpTargetB nextBody ivTy DPre.length GLocal.length bs).wfCheck
      (GLocal ++ ivTy :: GOuter) (DPre ++ [ivTy] :: DOuter) = true
  | _, .nil, _, _, _ => rfl
  | _, .cons (ts := ts) b bs, GLocal, DPre, h => by
    dsimp only [inlineJumpTargetB]; rw [wfCheckB_cons_eq, Bool.and_eq_true] at h ⊢
    have hb := wfCheck_inlineJumpTarget nextBody ivTy hNext b (pushTypes ts GLocal) DPre
      (by rw [← pushTypes_append]; exact h.1)
    rw [pushTypes_length, ← pushTypes_append] at hb
    exact ⟨hb, wfCheckB_inlineJumpTargetB nextBody ivTy hNext bs GLocal DPre h.2⟩
end

public theorem wfCheck_mkUnrollChain {rs : List Ty} (stepBody : TFlat rs) (ivTy : Ty)
    {GOuter : List Ty} {DOuter : List (List Ty)}
    (hStep : stepBody.wfCheck (ivTy :: GOuter) ([ivTy] :: DOuter) = true) :
    ∀ u : Nat, (mkUnrollChain stepBody ivTy u).wfCheck (ivTy :: GOuter) ([ivTy] :: DOuter) = true
  | 0 => by
    dsimp only [mkUnrollChain]
    rw [wfCheck_jump_eq, listGet?_cons_zero_eq]; dsimp only [checkArgs, checkArg, listGet?]
    cases listTyDecEq [ivTy] [ivTy] with
    | isFalse h => exact absurd rfl h
    | isTrue _ =>
      cases tyDecEq ivTy ivTy with
      | isFalse h => exact absurd rfl h
      | isTrue _ => rfl
  | u + 1 => by
    dsimp only [mkUnrollChain]
    exact wfCheck_inlineJumpTarget (mkUnrollChain stepBody ivTy u) ivTy
      (wfCheck_mkUnrollChain stepBody ivTy hStep u) stepBody [] [] hStep

private theorem checkArgs_cast_cons {G ts1 ts2 : List Ty} (h : ts1 = ts2)
    (a : Tup (Arg K) ts1) : checkArgs G (h ▸ a) = checkArgs G a := by
  subst h; rfl

private theorem wfCheck_checkJoinEntry0_elim {rs : List Ty} {GOuter : List Ty} {is32 : Bool}
    {nextBody : TFlat rs} {DPost : List (List Ty)}
    (hNext : nextBody.wfCheck (IvTy is32 :: GOuter) DPost = true) :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array SymExt} → {DPre : List (List Ty)} →
    1 ≤ DPre.length →
    checkJoinEntry0 is32 env DPre.length tf = true →
    tf.wfCheck (GLocal ++ IvTy is32 :: GOuter) (DPre ++ [IvTy is32] :: DPost) = true →
    (inlineJumpTarget nextBody (IvTy is32) DPre.length GLocal.length tf).wfCheck
      (GLocal ++ IvTy is32 :: GOuter) (DPre ++ DPost) = true
  | .let_ (ts := ts) _ k, GLocal, _, DPre, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]; rw [wfCheck_let_eq, Bool.and_eq_true] at hwf ⊢
    refine ⟨hwf.1, ?_⟩
    have hk := wfCheck_checkJoinEntry0_elim hNext k (GLocal := pushTypes ts GLocal)
      h1 hc.2 (by rw [← pushTypes_append]; exact hwf.2)
    rwa [← pushTypes_append, pushTypes_length] at hk
  | .load t _ k, GLocal, _, DPre, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc
    dsimp only [inlineJumpTarget]; rw [wfCheck_load_eq, Bool.and_eq_true] at hwf ⊢
    refine ⟨hwf.1, ?_⟩
    have hk := wfCheck_checkJoinEntry0_elim hNext k (GLocal := t :: GLocal)
      h1 hc (by rw [List.cons_append]; exact hwf.2)
    rwa [List.cons_append, List.length_cons] at hk
  | .store _ _ k, _, _, _, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc
    dsimp only [inlineJumpTarget]; rw [wfCheck_store_eq, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, wfCheck_checkJoinEntry0_elim hNext k h1 hc hwf.2⟩
  | .jnz _ t e, _, _, _, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨hwf.1.1, wfCheck_checkJoinEntry0_elim hNext t h1 hc.1 hwf.1.2⟩,
      wfCheck_checkJoinEntry0_elim hNext e h1 hc.2 hwf.2⟩
  | .jump (ts := ts) j args, GLocal, _, DPre, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc
    by_cases hj0 : (j == 0) = true
    · have hEq0 : j = 0 := beq_iff_eq.mp hj0; subst hEq0
      dsimp only [inlineJumpTarget]
      rw [ite_eq_right (by simp [Nat.ne_of_lt h1])]
      rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf ⊢
      rcases DPre with _ | ⟨d0, dr⟩; · simp at h1
      simp only [List.cons_append, listGet?_cons_zero_eq] at hwf ⊢; exact hwf
    · rw [ite_eq_right hj0] at hc
      by_cases hjT : (j == DPre.length) = true
      · have hEqT : j = DPre.length := beq_iff_eq.mp hjT; subst hEqT
        rw [ite_eq_left hjT] at hc
        rcases ts with _ | ⟨t0, _ | ⟨t1, tr⟩⟩
        · cases hc
        · cases t0 with
          | bits w =>
            dsimp only at hc; rw [Bool.and_eq_true] at hc
            have hw : w = if is32 then 32 else 64 := by simp_all
            have hTs : [Ty.bits w] = [IvTy is32] := by cases is32 <;> simp [IvTy, hw]
            dsimp only [inlineJumpTarget]
            rw [ite_eq_left hjT, dite_eq_left hTs]
            rw [wfCheck_jump_eq, Bool.and_eq_true,
              listGet?_append_drop DPre _ DPre.length (Nat.le_refl _),
              Nat.sub_self, listGet?_cons_zero_eq] at hwf
            have hAw : checkArgs (GLocal ++ IvTy is32 :: GOuter) (hTs ▸ args) = true := by
              rw [checkArgs_cast_cons]; exact hwf.2
            refine wfCheck_letBindTup (D := DPre ++ DPost) (hTs ▸ args) []
              (GLocal ++ IvTy is32 :: GOuter) _ hAw ?_
            have hSh := wfCheck_shiftTFlat [IvTy is32] (GLocal ++ [IvTy is32]) GOuter
              (DPre ++ DPost) (shiftLabelsTFlat 0 DPre.length nextBody)
            rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
            rw [List.append_assoc] at hSh; simp only [List.singleton_append] at hSh
            rw [List.nil_append, pushTypes_cons_eq, pushTypes_nil_eq, hSh]
            have hShL := wfCheck_shiftLabelsTFlat (IvTy is32 :: GOuter) [] DPre DPost nextBody
            rw [List.length_nil, List.nil_append, List.nil_append] at hShL
            rw [hShL]; exact hNext
          | bool | float _ | pair _ _ => cases hc
        · simp at hc
      · rw [ite_eq_right hjT] at hc; cases hc
  | .call _ _ _ _, _, _, _, _, hc, _ | .ret _, _, _, _, _, hc, _
  | .exit _ _, _, _, _, _, hc, _ | .hlt, _, _, _, _, hc, _
  | .group _ _, _, _, _, _, hc, _ => by
    dsimp only [checkJoinEntry0] at hc; cases hc

private theorem wfCheck_checkTrueArmCounted_elim {rs : List Ty} {GOuter : List Ty} {is32 : Bool}
    {nextBody : TFlat rs} {DPost : List (List Ty)}
    (hNext : nextBody.wfCheck (IvTy is32 :: GOuter) DPost = true) :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array SymExt} → {DPre : List (List Ty)} →
    checkTrueArmCounted is32 env DPre.length tf = true →
    tf.wfCheck (GLocal ++ IvTy is32 :: GOuter) (DPre ++ [IvTy is32] :: DPost) = true →
    (inlineJumpTarget nextBody (IvTy is32) DPre.length GLocal.length tf).wfCheck
      (GLocal ++ IvTy is32 :: GOuter) (DPre ++ DPost) = true
  | .let_ (ts := ts) _ k, GLocal, _, DPre, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]; rw [wfCheck_let_eq, Bool.and_eq_true] at hwf ⊢
    refine ⟨hwf.1, ?_⟩
    have hk := wfCheck_checkTrueArmCounted_elim hNext k (GLocal := pushTypes ts GLocal)
      hc.2 (by rw [← pushTypes_append]; exact hwf.2)
    rwa [← pushTypes_append, pushTypes_length] at hk
  | .load t _ k, GLocal, _, DPre, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc
    dsimp only [inlineJumpTarget]; rw [wfCheck_load_eq, Bool.and_eq_true] at hwf ⊢
    refine ⟨hwf.1, ?_⟩
    have hk := wfCheck_checkTrueArmCounted_elim hNext k (GLocal := t :: GLocal)
      hc (by rw [List.cons_append]; exact hwf.2)
    rwa [List.cons_append, List.length_cons] at hk
  | .store _ _ k, _, _, _, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc
    dsimp only [inlineJumpTarget]; rw [wfCheck_store_eq, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, wfCheck_checkTrueArmCounted_elim hNext k hc hwf.2⟩
  | .jnz _ t e, _, _, _, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨hwf.1.1, wfCheck_checkTrueArmCounted_elim hNext t hc.1 hwf.1.2⟩,
      wfCheck_checkTrueArmCounted_elim hNext e hc.2 hwf.2⟩
  | .jump (ts := ts) j args, GLocal, _, DPre, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    have hEqT : j = DPre.length := beq_iff_eq.mp hc.1; subst hEqT
    rcases ts with _ | ⟨t0, _ | ⟨t1, tr⟩⟩
    · cases hc.2
    · cases t0 with
      | bits w =>
        have hc2 := hc.2; dsimp only at hc2; rw [Bool.and_eq_true] at hc2
        have hw : w = if is32 then 32 else 64 := by simp_all
        have hTs : [Ty.bits w] = [IvTy is32] := by cases is32 <;> simp [IvTy, hw]
        dsimp only [inlineJumpTarget]
        rw [ite_eq_left hc.1, dite_eq_left hTs]
        rw [wfCheck_jump_eq, Bool.and_eq_true,
          listGet?_append_drop DPre _ DPre.length (Nat.le_refl _),
          Nat.sub_self, listGet?_cons_zero_eq] at hwf
        have hAw : checkArgs (GLocal ++ IvTy is32 :: GOuter) (hTs ▸ args) = true := by
          rw [checkArgs_cast_cons]; exact hwf.2
        refine wfCheck_letBindTup (D := DPre ++ DPost) (hTs ▸ args) []
          (GLocal ++ IvTy is32 :: GOuter) _ hAw ?_
        have hSh := wfCheck_shiftTFlat [IvTy is32] (GLocal ++ [IvTy is32]) GOuter
          (DPre ++ DPost) (shiftLabelsTFlat 0 DPre.length nextBody)
        rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
        rw [List.append_assoc] at hSh; simp only [List.singleton_append] at hSh
        rw [List.nil_append, pushTypes_cons_eq, pushTypes_nil_eq, hSh]
        have hShL := wfCheck_shiftLabelsTFlat (IvTy is32 :: GOuter) [] DPre DPost nextBody
        rw [List.length_nil, List.nil_append, List.nil_append] at hShL
        rw [hShL]; exact hNext
      | bool | float _ | pair _ _ => cases hc.2
    · have h2 := hc.2; simp at h2
  | .group (sig := [ts1]) (.cons b1 .nil) k, GLocal, env, DPre, hc, hwf => by
    rw [checkTrueArmCounted_group_one] at hc; rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget, inlineJumpTargetB]
    rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true] at hwf ⊢
    have hb := wfCheck_checkTrueArmCounted_elim hNext b1 (GLocal := pushTypes ts1 GLocal)
      (DPre := ts1 :: DPre) hc.1.2 (by rw [← pushTypes_append]; exact hwf.1)
    have hk := wfCheck_checkJoinEntry0_elim hNext k (GLocal := GLocal) (DPre := ts1 :: DPre)
      (by simp) hc.2 (by simpa [pushTypes] using hwf.2)
    rw [← pushTypes_append, pushTypes_length] at hb
    exact ⟨by simpa [pushTypes] using hb, by simpa [pushTypes] using hk⟩
  | .group .nil _, _, _, _, hc, _
  | .group (.cons _ (.cons _ _)) _, _, _, _, hc, _
  | .call _ _ _ _, _, _, _, hc, _ | .ret _, _, _, _, hc, _
  | .exit _ _, _, _, _, hc, _ | .hlt, _, _, _, hc, _ => by
    change false = true at hc; cases hc

public theorem wfCheck_mkConstUnrollChain {rs : List Ty} {is32 : Bool}
    {stepBody exitBody : TFlat rs} {GOuter : List Ty} {DOuter : List (List Ty)}
    (hArm : checkTrueArmCounted is32 #[] 0 stepBody = true)
    (hStep : stepBody.wfCheck (IvTy is32 :: GOuter) ([IvTy is32] :: DOuter) = true)
    (hExit : exitBody.wfCheck (IvTy is32 :: GOuter) DOuter = true) :
    ∀ u : Nat,
      (mkConstUnrollChain stepBody exitBody (IvTy is32) u).wfCheck
        (IvTy is32 :: GOuter) DOuter = true
  | 0 => hExit
  | u + 1 =>
    wfCheck_checkTrueArmCounted_elim (wfCheck_mkConstUnrollChain hArm hStep hExit u)
      stepBody (GLocal := []) (DPre := []) hArm hStep

end ZeroPeel
end LeanQbe.T
