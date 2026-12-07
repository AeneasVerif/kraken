module

public import LeanQbe.T.ZeroPeel
public import LeanQbe.T.Wf
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.PassFlatKit
public import Kraken.Mem
import LeanQbe.T.ZeroPeelLemmas1
import LeanQbe.T.ZeroPeelLemmas2
import LeanQbe.T.ZeroPeelLemmas3
import LeanQbe.T.ZeroPeelLemmas4
import LeanQbe.T.GroupLfpLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas

/-!
# Soundness & Well-Formedness of `ZeroPeel.unrollBoundedStep`

Proves `unrollBoundedStep_wf`, `unrollBoundedStep_wp`, and `unrollBoundedStep_callsOk`
for bounded-step loop unrolling with 2-parameter `i64` join-block outlining.
-/

set_option autoImplicit false

namespace LeanQbe.T
open Std Std.ExtHashMap
namespace ZeroPeel
open PassFlatKit (pushTup_singleton callsOkTF callsOkBs)

/-! ## Local Helpers -/

private theorem CtxTypes_pushTup {α : Type} {f : α → Type} :
    ∀ {ts : List α} (xs : Tup f ts) {G : List α} {vs : List ((a : α) × f a)},
      CtxTypes G vs → CtxTypes (pushTypes ts G) (pushTup xs vs)
  | [], _, _, _, h => h
  | _ :: _, (_, xs), _, _, h => CtxTypes_pushTup xs (.cons h)

private theorem lookupL_0 {L : List Ty → Type} {ts : List Ty} (l : L ts)
    (ls : List ((ts' : List Ty) × L ts')) : lookupL (⟨ts, l⟩ :: ls) ts 0 = some l := by
  dsimp only [lookupL]; rw [listGet?_cons_zero_eq]; dsimp only; exact castListTy_self ts l

private theorem lookupL_1 {L : List Ty → Type} {ts ts0 : List Ty} (l0 : L ts0) (l : L ts)
    (ls : List ((ts' : List Ty) × L ts')) :
    lookupL (⟨ts0, l0⟩ :: ⟨ts, l⟩ :: ls) ts 1 = some l := by
  dsimp only [lookupL, listGet?]; exact castListTy_self ts l

private theorem letBindTup_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} :
    {ts : List Ty} → (args : Tup (Arg K) ts) → (d : Nat) → {body : TFlat rs} →
    callsOkTF allowed exits body → callsOkTF allowed exits (letBindTup args d body)
  | [], _, _, _, h => h
  | _ :: _, (_, as), d, _, h => by
    simp only [letBindTup, PassFlatKit.callsOkTF_let]
    exact letBindTup_callsOk as (d + 1) h

private theorem inlineJump0_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (body : TFlat rs) (ts0 : List Ty) (hb : callsOkTF allowed exits body) :
    ∀ (d : Nat) (k : TFlat rs),
      callsOkTF allowed exits k → callsOkTF allowed exits (inlineJump0 body ts0 d k)
  | _, .let_ _ k, hk | _, .load _ _ k, hk | _, .store _ _ k, hk => by
    simp [inlineJump0] at hk ⊢
    exact inlineJump0_callsOk body ts0 hb _ k hk
  | _, .call _ _ _ k, hk => by
    simp [inlineJump0] at hk ⊢
    exact ⟨hk.1, inlineJump0_callsOk body ts0 hb _ k hk.2⟩
  | d, .jnz _ t e, hk => by
    simp [inlineJump0] at hk ⊢
    exact ⟨inlineJump0_callsOk body ts0 hb d t hk.1, inlineJump0_callsOk body ts0 hb d e hk.2⟩
  | d, .jump _ _, _ => by
    dsimp only [inlineJump0]; split
    · split; exact letBindTup_callsOk _ 0 (callsOk_shiftTFlat ts0.length d body hb)
      simp
    · simp
  | _, .ret _, _ | _, .hlt, _ => by simp [inlineJump0]
  | _, .exit _ _, hk | _, .group _ _, hk => hk

/-! ## Section 1: WF Lemmas for `unrollBoundedStep` -/

private theorem checkArg_listGet?_some {G : List Ty} {t : Ty} {i : Nat}
    (h : checkArg G t (.var i) = true) : listGet? G i = some t := by
  dsimp only [checkArg] at h
  cases hg : listGet? G i with
  | none => rw [hg] at h; cases h
  | some u =>
    rw [hg] at h; dsimp only at h
    cases hdec : tyDecEq u t with
    | isFalse _ => rw [hdec] at h; cases h
    | isTrue heq => subst heq; rfl

private theorem checkArg_append_left {G1 G2 : List Ty} {t : Ty} {i : Nat}
    (h : checkArg G1 t (.var i) = true) : checkArg (G1 ++ G2) t (.var i) = true := by
  have hget := checkArg_listGet?_some h
  have hlt : i < G1.length := (List.getElem?_eq_some_iff.mp (listGet?_eq_getElem? G1 i ▸ hget)).1
  dsimp only [checkArg]
  rw [listGet?_eq_getElem?, List.getElem?_append_left hlt, ← listGet?_eq_getElem?, hget]
  dsimp only; cases tyDecEq t t with | isTrue _ => rfl | isFalse hc => exact absurd rfl hc

private theorem remapArg2_wf {GExtra GLoc GOuter : List Ty} {i0 i1 : Nat} {t : Ty}
    {a a' : Arg K t}
    (hr : remapArg2 GLoc.length i0 i1 GExtra.length a = some a')
    (ha : checkArg (GExtra ++ GLoc ++ GOuter) t a = true) :
    checkArg (GExtra ++ i64 :: i64 :: GOuter) t a' = true := by
  cases a with
  | imm v => dsimp only [remapArg2] at hr; cases hr; rfl
  | var idx =>
    dsimp only [remapArg2] at hr
    by_cases hlt : idx < GExtra.length
    · rw [ite_eq_left hlt] at hr; cases hr
      dsimp only [checkArg] at ha ⊢
      rw [listGet?_eq_getElem?, List.append_assoc, List.getElem?_append_left hlt] at ha
      rw [listGet?_eq_getElem?, List.getElem?_append_left hlt]; exact ha
    · rw [ite_eq_right hlt] at hr
      have hGe0 : GExtra.length ≤ idx := Nat.le_of_not_lt hlt
      by_cases hrel : idx - GExtra.length < GLoc.length
      · rw [ite_eq_left hrel] at hr
        by_cases ht : (t == i64) = true
        · rw [ite_eq_left ht] at hr
          have htEq : t = i64 := beq_iff_eq.mp ht; subst htEq
          split at hr
          · cases hr
            dsimp only [checkArg]
            rw [listGet?_append_drop GExtra _ (GExtra.length + 1) (by omega),
              show GExtra.length + 1 - GExtra.length = 1 by omega,
              listGet?_cons_succ_eq, listGet?_cons_zero_eq]; rfl
          · split at hr
            · cases hr
              dsimp only [checkArg]
              rw [listGet?_append_drop GExtra _ GExtra.length (Nat.le_refl _),
                Nat.sub_self, listGet?_cons_zero_eq]; rfl
            · cases hr
        · rw [ite_eq_right ht] at hr; cases hr
      · rw [ite_eq_right hrel] at hr; cases hr
        dsimp only [checkArg] at ha ⊢
        have hGe2 : GLoc.length ≤ idx - GExtra.length := Nat.le_of_not_lt hrel
        have hGe1 : GExtra.length + GLoc.length ≤ idx := by omega
        rw [listGet?_append_drop (GExtra ++ GLoc) GOuter idx
          (by rw [List.length_append]; exact hGe1),
          List.length_append] at ha
        rw [listGet?_append_drop GExtra _ (GExtra.length + 2 + (idx - GExtra.length - GLoc.length))
          (by omega)]
        rw [show GExtra.length + 2 + (idx - GExtra.length - GLoc.length) - GExtra.length =
          (idx - (GExtra.length + GLoc.length)) + 2 by omega]
        rw [listGet?_cons_succ_eq, listGet?_cons_succ_eq]; exact ha

private theorem remapTup2_wf {GExtra GLoc GOuter : List Ty} {i0 i1 : Nat} :
    {ts : List Ty} → {args args' : Tup (Arg K) ts} →
    remapTup2 GLoc.length i0 i1 GExtra.length args = some args' →
    checkArgs (GExtra ++ GLoc ++ GOuter) args = true →
    checkArgs (GExtra ++ i64 :: i64 :: GOuter) args' = true
  | [], (), (), _, _ => rfl
  | _ :: _, (a, rest), _, hr, ha => by
    dsimp only [remapTup2] at hr
    cases h1 : remapArg2 GLoc.length i0 i1 GExtra.length a with
    | none => simp [h1] at hr
    | some a' =>
      cases h2 : remapTup2 GLoc.length i0 i1 GExtra.length rest with
      | none => simp [h1, h2] at hr
      | some rest' =>
        simp only [h1, h2, Option.some.injEq] at hr; subst hr
        dsimp only [checkArgs] at ha ⊢; rw [Bool.and_eq_true] at ha ⊢
        exact ⟨remapArg2_wf h1 ha.1, remapTup2_wf h2 ha.2⟩

mutual
private theorem remapTFlat2_wf {rs : List Ty} {GLoc GOuter : List Ty} {D : List (List Ty)}
    {i0 i1 : Nat} :
    (tf : TFlat rs) → (GExtra : List Ty) → {tf' : TFlat rs} →
    remapTFlat2 GLoc.length i0 i1 GExtra.length tf = some tf' →
    tf.wfCheck (GExtra ++ GLoc ++ GOuter) D = true →
    tf'.wfCheck (GExtra ++ i64 :: i64 :: GOuter) D = true
  | .let_ (ts := ts) op k, GExtra, _, hr, hwf => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapTup2 GLoc.length i0 i1 GExtra.length op.args with
    | none => simp [h1] at hr
    | some args' =>
      cases h2 : remapTFlat2 GLoc.length i0 i1 (GExtra.length + ts.length) k with
      | none => simp [h1, h2] at hr
      | some k' =>
        simp only [h1, h2, Option.some.injEq] at hr; subst hr
        rw [wfCheck_let_eq, Bool.and_eq_true] at hwf ⊢
        have hk := remapTFlat2_wf (GLoc := GLoc) (GOuter := GOuter) k (pushTypes ts GExtra)
          (by rw [pushTypes_length]; exact h2)
          (by rw [← pushTypes_append, ← pushTypes_append]; exact hwf.2)
        rw [← pushTypes_append] at hk
        exact ⟨remapTup2_wf h1 hwf.1, hk⟩
  | .load t a k, GExtra, _, hr, hwf => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapArg2 GLoc.length i0 i1 GExtra.length a with
    | none => simp [h1] at hr
    | some a' =>
      cases h2 : remapTFlat2 GLoc.length i0 i1 (GExtra.length + 1) k with
      | none => simp [h1, h2] at hr
      | some k' =>
        simp only [h1, h2, Option.some.injEq] at hr; subst hr
        rw [wfCheck_load_eq, Bool.and_eq_true] at hwf ⊢
        exact ⟨remapArg2_wf h1 hwf.1, remapTFlat2_wf k (t :: GExtra) h2 hwf.2⟩
  | .store v a k, GExtra, _, hr, hwf => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapArg2 GLoc.length i0 i1 GExtra.length v with
    | none => simp [h1] at hr
    | some v' =>
      cases h2 : remapArg2 GLoc.length i0 i1 GExtra.length a with
      | none => simp [h1, h2] at hr
      | some a' =>
        cases h3 : remapTFlat2 GLoc.length i0 i1 GExtra.length k with
        | none => simp [h1, h2, h3] at hr
        | some k' =>
          simp only [h1, h2, h3, Option.some.injEq] at hr; subst hr
          rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf ⊢
          exact ⟨⟨remapArg2_wf h1 hwf.1.1, remapArg2_wf h2 hwf.1.2⟩,
            remapTFlat2_wf k GExtra h3 hwf.2⟩
  | .call f bs args k, GExtra, _, hr, hwf => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapTup2 GLoc.length i0 i1 GExtra.length args with
    | none => simp [h1] at hr
    | some args' =>
      cases h2 : remapTFlat2 GLoc.length i0 i1 (GExtra.length + bs.length) k with
      | none => simp [h1, h2] at hr
      | some k' =>
        simp only [h1, h2, Option.some.injEq] at hr; subst hr
        rw [wfCheck_call_eq, Bool.and_eq_true] at hwf ⊢
        have hk := remapTFlat2_wf (GLoc := GLoc) (GOuter := GOuter) k (pushTypes bs GExtra)
          (by rw [pushTypes_length]; exact h2)
          (by rw [← pushTypes_append, ← pushTypes_append]; exact hwf.2)
        rw [← pushTypes_append] at hk
        exact ⟨remapTup2_wf h1 hwf.1, hk⟩
  | .jnz c t e, GExtra, _, hr, hwf => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapArg2 GLoc.length i0 i1 GExtra.length c with
    | none => simp [h1] at hr
    | some c' =>
      cases h2 : remapTFlat2 GLoc.length i0 i1 GExtra.length t with
      | none => simp [h1, h2] at hr
      | some t' =>
        cases h3 : remapTFlat2 GLoc.length i0 i1 GExtra.length e with
        | none => simp [h1, h2, h3] at hr
        | some e' =>
          simp only [h1, h2, h3, Option.some.injEq] at hr; subst hr
          rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf ⊢
          exact ⟨⟨remapArg2_wf h1 hwf.1.1, remapTFlat2_wf t GExtra h2 hwf.1.2⟩,
            remapTFlat2_wf e GExtra h3 hwf.2⟩
  | .jump j args, GExtra, _, hr, hwf => by
    dsimp only [remapTFlat2] at hr
    rcases Option.map_eq_some_iff.mp hr with ⟨args', h1, rfl⟩
    rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, remapTup2_wf h1 hwf.2⟩
  | .ret vs, GExtra, _, hr, hwf => by
    dsimp only [remapTFlat2] at hr
    rcases Option.map_eq_some_iff.mp hr with ⟨vs', h1, rfl⟩
    rw [wfCheck_ret_eq] at hwf ⊢; exact remapTup2_wf h1 hwf
  | .exit f args, GExtra, _, hr, hwf => by
    dsimp only [remapTFlat2] at hr
    rcases Option.map_eq_some_iff.mp hr with ⟨args', h1, rfl⟩
    rw [wfCheck_exit_eq] at hwf ⊢; exact remapTup2_wf h1 hwf
  | .hlt, _, _, hr, _ => by dsimp only [remapTFlat2] at hr; cases hr; rfl
  | .group bs k, GExtra, _, hr, hwf => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapTBlocks2 GLoc.length i0 i1 GExtra.length bs with
    | none => simp [h1] at hr
    | some bs' =>
      cases h2 : remapTFlat2 GLoc.length i0 i1 GExtra.length k with
      | none => simp [h1, h2] at hr
      | some k' =>
        simp only [h1, h2, Option.some.injEq] at hr; subst hr
        rw [wfCheck_group_eq, Bool.and_eq_true] at hwf ⊢
        exact ⟨remapTBlocks2_wf bs GExtra h1 hwf.1, remapTFlat2_wf k GExtra h2 hwf.2⟩

private theorem remapTBlocks2_wf {rs : List Ty} {GLoc GOuter : List Ty} {D : List (List Ty)}
    {i0 i1 : Nat} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → (GExtra : List Ty) →
    {bs' : TBlocks rs sig} →
    remapTBlocks2 GLoc.length i0 i1 GExtra.length bs = some bs' →
    bs.wfCheck (GExtra ++ GLoc ++ GOuter) D = true →
    bs'.wfCheck (GExtra ++ i64 :: i64 :: GOuter) D = true
  | _, .nil, _, _, hr, _ => by dsimp only [remapTBlocks2] at hr; cases hr; rfl
  | _, .cons (ts := ts) b bs, GExtra, _, hr, hwf => by
    dsimp only [remapTBlocks2] at hr
    cases h1 : remapTFlat2 GLoc.length i0 i1 (GExtra.length + ts.length) b with
    | none => simp [h1] at hr
    | some b' =>
      cases h2 : remapTBlocks2 GLoc.length i0 i1 GExtra.length bs with
      | none => simp [h1, h2] at hr
      | some bs' =>
        simp only [h1, h2, Option.some.injEq] at hr; subst hr
        rw [wfCheckB_cons_eq, Bool.and_eq_true] at hwf ⊢
        have hb := remapTFlat2_wf (GLoc := GLoc) (GOuter := GOuter) b (pushTypes ts GExtra)
          (by rw [pushTypes_length]; exact h1)
          (by rw [← pushTypes_append, ← pushTypes_append]; exact hwf.1)
        rw [← pushTypes_append] at hb
        exact ⟨hb, remapTBlocks2_wf bs GExtra h2 hwf.2⟩
end

mutual
private theorem zpJumps_remapTFlat2 {rs : List Ty} {span i0 i1 : Nat} :
    (tf : TFlat rs) → (extra l : Nat) → {tf' : TFlat rs} →
    remapTFlat2 span i0 i1 extra tf = some tf' → zpJumps l tf' = zpJumps l tf
  | .let_ (ts := ts) op k, extra, l, _, hr => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapTup2 span i0 i1 extra op.args <;> simp [h1] at hr
    cases h2 : remapTFlat2 span i0 i1 (extra + ts.length) k <;> simp [h2] at hr
    subst hr; dsimp only [zpJumps]; exact zpJumps_remapTFlat2 k (extra + ts.length) l h2
  | .load _ a k, extra, l, _, hr => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapArg2 span i0 i1 extra a <;> simp [h1] at hr
    cases h2 : remapTFlat2 span i0 i1 (extra + 1) k <;> simp [h2] at hr
    subst hr; dsimp only [zpJumps]; exact zpJumps_remapTFlat2 k (extra + 1) l h2
  | .store v a k, extra, l, _, hr => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapArg2 span i0 i1 extra v <;> simp [h1] at hr
    cases h2 : remapArg2 span i0 i1 extra a <;> simp [h2] at hr
    cases h3 : remapTFlat2 span i0 i1 extra k <;> simp [h3] at hr
    subst hr; dsimp only [zpJumps]; exact zpJumps_remapTFlat2 k extra l h3
  | .call _ bs args k, extra, l, _, hr => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapTup2 span i0 i1 extra args <;> simp [h1] at hr
    cases h2 : remapTFlat2 span i0 i1 (extra + bs.length) k <;> simp [h2] at hr
    subst hr; dsimp only [zpJumps]; exact zpJumps_remapTFlat2 k (extra + bs.length) l h2
  | .jnz c t e, extra, l, _, hr => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapArg2 span i0 i1 extra c <;> simp [h1] at hr
    cases h2 : remapTFlat2 span i0 i1 extra t <;> simp [h2] at hr
    cases h3 : remapTFlat2 span i0 i1 extra e <;> simp [h3] at hr
    subst hr; dsimp only [zpJumps]
    rw [zpJumps_remapTFlat2 t extra l h2, zpJumps_remapTFlat2 e extra l h3]
  | .jump j args, extra, l, _, hr => by
    dsimp only [remapTFlat2] at hr
    rcases Option.map_eq_some_iff.mp hr with ⟨_, _, rfl⟩; rfl
  | .ret vs, extra, _, _, hr => by
    dsimp only [remapTFlat2] at hr
    rcases Option.map_eq_some_iff.mp hr with ⟨_, _, rfl⟩; rfl
  | .exit _ args, extra, _, _, hr => by
    dsimp only [remapTFlat2] at hr
    rcases Option.map_eq_some_iff.mp hr with ⟨_, _, rfl⟩; rfl
  | .hlt, _, _, _, hr => by dsimp only [remapTFlat2] at hr; cases hr; rfl
  | .group (sig := sig) bs k, extra, l, _, hr => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapTBlocks2 span i0 i1 extra bs <;> simp [h1] at hr
    cases h2 : remapTFlat2 span i0 i1 extra k <;> simp [h2] at hr
    subst hr; dsimp only [zpJumps]
    rw [zpJumpsB_remapTBlocks2 bs extra (l + sig.length) h1,
      zpJumps_remapTFlat2 k extra (l + sig.length) h2]

private theorem zpJumpsB_remapTBlocks2 {rs : List Ty} {span i0 i1 : Nat} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → (extra l : Nat) → {bs' : TBlocks rs sig} →
    remapTBlocks2 span i0 i1 extra bs = some bs' → zpJumpsB l bs' = zpJumpsB l bs
  | _, .nil, _, _, _, hr => by dsimp only [remapTBlocks2] at hr; cases hr; rfl
  | _, .cons (ts := ts) b bs, extra, l, _, hr => by
    dsimp only [remapTBlocks2] at hr
    cases h1 : remapTFlat2 span i0 i1 (extra + ts.length) b <;> simp [h1] at hr
    cases h2 : remapTBlocks2 span i0 i1 extra bs <;> simp [h2] at hr
    subst hr; dsimp only [zpJumpsB]
    rw [zpJumps_remapTFlat2 b (extra + ts.length) l h1, zpJumpsB_remapTBlocks2 bs extra l h2]
end

private theorem wfCheck_outlineSpine {rs : List Ty} {ts0 : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} :
    (tf : TFlat rs) → (localTys : List Ty) → {doneBlk skel : TFlat rs} →
    outlineSpine localTys tf = some (doneBlk, skel) →
    tf.wfCheck (localTys ++ GOuter) (ts0 :: DOuter) = true →
    doneBlk.wfCheck (i64 :: i64 :: GOuter) ([i64, i64] :: DOuter) = true ∧
    skel.wfCheck (localTys ++ GOuter) (ts0 :: [i64, i64] :: DOuter) = true
  | .let_ (ts := ts) op k, localTys, doneBlk, skel, ho, hwf => by
    dsimp only [outlineSpine] at ho
    rcases Option.map_eq_some_iff.mp ho with ⟨⟨d', k'⟩, hRec, hPair⟩
    cases hPair; rw [wfCheck_let_eq, Bool.and_eq_true] at hwf ⊢
    obtain ⟨hd, hk⟩ := wfCheck_outlineSpine k (pushTypes ts localTys) hRec
      (by rw [← pushTypes_append]; exact hwf.2)
    rw [← pushTypes_append] at hk; exact ⟨hd, hwf.1, hk⟩
  | .load t a k, localTys, doneBlk, skel, ho, hwf => by
    dsimp only [outlineSpine] at ho
    rcases Option.map_eq_some_iff.mp ho with ⟨⟨d', k'⟩, hRec, hPair⟩
    cases hPair; rw [wfCheck_load_eq, Bool.and_eq_true] at hwf ⊢
    obtain ⟨hd, hk⟩ := wfCheck_outlineSpine k (t :: localTys) hRec hwf.2
    exact ⟨hd, hwf.1, hk⟩
  | .store v a k, localTys, doneBlk, skel, ho, hwf => by
    dsimp only [outlineSpine] at ho
    rcases Option.map_eq_some_iff.mp ho with ⟨⟨d', k'⟩, hRec, hPair⟩
    cases hPair; rw [wfCheck_store_eq, Bool.and_eq_true] at hwf ⊢
    obtain ⟨hd, hk⟩ := wfCheck_outlineSpine k localTys hRec hwf.2
    exact ⟨hd, hwf.1, hk⟩
  | .jnz c t e, localTys, doneBlk, skel, ho, hwf => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf
    have hDoneSwitch : ∀ (e0 : TFlat rs) (i0 i1 : Nat),
        zpJumps 0 e0 = 0 → e0.wfCheck (localTys ++ GOuter) (ts0 :: DOuter) = true →
        remapTFlat2 localTys.length i0 i1 0 e0 = some doneBlk →
        doneBlk.wfCheck (i64 :: i64 :: GOuter) ([i64, i64] :: DOuter) = true := by
      intro e0 i0 i1 hz he0 hr
      have h1 := remapTFlat2_wf (GOuter := GOuter) (D := ts0 :: DOuter) e0 [] hr he0
      have hz' : zpJumps 0 doneBlk = 0 := (zpJumps_remapTFlat2 e0 0 0 hr).trans hz
      have hu1 := wfCheck_unshiftLabelsTFlat (i64 :: i64 :: GOuter) ts0 [] DOuter doneBlk hz'
      have hu2 := wfCheck_unshiftLabelsTFlat (i64 :: i64 :: GOuter) [i64, i64] [] DOuter doneBlk hz'
      dsimp only [List.length, List.nil_append] at hu1 hu2
      rw [← hu2, hu1]; exact h1
    have hJmp1 : ∀ (i0 i1 : Nat),
        checkArg localTys i64 (.var i0) = true → checkArg localTys i64 (.var i1) = true →
        (TFlat.jump (rs := rs) (ts := [i64, i64]) 1 (.var i0, .var i1, ())).wfCheck
          (localTys ++ GOuter) (ts0 :: [i64, i64] :: DOuter) = true := by
      intro i0 i1 h0 h1
      rw [wfCheck_jump_eq, listGet?_cons_succ_eq, listGet?_cons_zero_eq]; dsimp only
      rw [Bool.and_eq_true]
      refine ⟨by cases listTyDecEq [i64, i64] [i64, i64] with
        | isTrue _ => rfl | isFalse h => exact absurd rfl h, ?_⟩
      rw [checkArgs_pair_eq, Bool.and_eq_true]
      exact ⟨checkArg_append_left h0, checkArg_append_left h1⟩
    dsimp only [outlineSpine] at ho
    split at ho
    · rename_i hc1; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hc1
      split at ho
      · split at ho
        · rename_i i0 i1 _
          split at ho
          · rename_i hChk; rw [Bool.and_eq_true] at hChk
            split at ho
            · rename_i d' hr; cases ho
              refine ⟨hDoneSwitch e i0 i1 hc1.2 hwf.2 hr, ?_⟩
              rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
              have ht := wfCheck_shiftLabelsTFlat (localTys ++ GOuter) [ts0] [[i64, i64]] DOuter t
              dsimp only [List.length, List.singleton_append] at ht
              exact ⟨⟨hwf.1.1, ht.trans hwf.1.2⟩, hJmp1 i0 i1 hChk.1 hChk.2⟩
            · cases ho
          · cases ho
        · cases ho
      · rcases Option.map_eq_some_iff.mp ho with ⟨⟨d', t'⟩, hRec, hPair⟩; cases hPair
        obtain ⟨hd, ht'⟩ := wfCheck_outlineSpine t localTys hRec hwf.1.2
        have he := wfCheck_shiftLabelsTFlat (localTys ++ GOuter) [ts0] [[i64, i64]] DOuter e
        dsimp only [List.length, List.singleton_append] at he
        rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨hd, ⟨hwf.1.1, ht'⟩, he.trans hwf.2⟩
    · split at ho
      · rename_i hc2; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hc2
        split at ho
        · split at ho
          · rename_i i0 i1 _
            split at ho
            · rename_i hChk; rw [Bool.and_eq_true] at hChk
              split at ho
              · rename_i d' hr; cases ho
                refine ⟨hDoneSwitch t i0 i1 hc2.2 hwf.1.2 hr, ?_⟩
                rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
                have he := wfCheck_shiftLabelsTFlat (localTys ++ GOuter) [ts0] [[i64, i64]] DOuter e
                dsimp only [List.length, List.singleton_append] at he
                exact ⟨⟨hwf.1.1, hJmp1 i0 i1 hChk.1 hChk.2⟩, he.trans hwf.2⟩
              · cases ho
            · cases ho
          · cases ho
        · rcases Option.map_eq_some_iff.mp ho with ⟨⟨d', e'⟩, hRec, hPair⟩; cases hPair
          obtain ⟨hd, he'⟩ := wfCheck_outlineSpine e localTys hRec hwf.2
          have ht := wfCheck_shiftLabelsTFlat (localTys ++ GOuter) [ts0] [[i64, i64]] DOuter t
          dsimp only [List.length, List.singleton_append] at ht
          rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
          exact ⟨hd, ⟨hwf.1.1, ht.trans hwf.1.2⟩, he'⟩
      · cases ho
  | .call _ _ _ _, _, _, _, ho, _ | .jump _ _, _, _, _, ho, _
  | .ret _, _, _, _, ho, _ | .exit _ _, _, _, _, ho, _
  | .hlt, _, _, _, ho, _ | .group _ _, _, _, _, ho, _ => by
    dsimp only [outlineSpine] at ho; cases ho

private theorem hasGroup_letBindTup {rs : List Ty} {body : TFlat rs} (hb : hasGroup body = false) :
    {ts : List Ty} → (args : Tup (Arg K) ts) → (d : Nat) →
    hasGroup (letBindTup args d body) = false
  | [], (), _ => hb
  | _ :: _, (_, rest), d => hasGroup_letBindTup hb rest (d + 1)

private theorem hasGroup_shiftTFlat {rs : List Ty} (cut k : Nat) :
    (tf : TFlat rs) → hasGroup (shiftTFlat cut k tf) = hasGroup tf
  | .let_ _ cont | .load _ _ cont | .store _ _ cont | .call _ _ _ cont => by
    unfold shiftTFlat; dsimp only [hasGroup]; exact hasGroup_shiftTFlat _ k cont
  | .jnz _ t e => by
    unfold shiftTFlat; dsimp only [hasGroup]
    rw [hasGroup_shiftTFlat cut k t, hasGroup_shiftTFlat cut k e]
  | .jump _ _ | .ret _ | .exit _ _ | .hlt | .group _ _ => by
    unfold shiftTFlat; rfl

private theorem hasGroup_inlineJump0 {rs : List Ty} {body : TFlat rs} {ts0 : List Ty}
    (hb : hasGroup body = false) :
    ∀ (d : Nat) (k : TFlat rs), hasGroup k = false →
      hasGroup (inlineJump0 body ts0 d k) = false
  | d, .let_ (ts := ts) _ cont, hk => hasGroup_inlineJump0 hb (d + ts.length) cont hk
  | d, .load _ _ cont, hk => hasGroup_inlineJump0 hb (d + 1) cont hk
  | d, .store _ _ cont, hk => hasGroup_inlineJump0 hb d cont hk
  | d, .call _ bs _ cont, hk => hasGroup_inlineJump0 hb (d + bs.length) cont hk
  | d, .jnz _ t e, hk => by
    dsimp only [hasGroup] at hk; rw [Bool.or_eq_false_iff] at hk
    dsimp only [inlineJump0, hasGroup]
    rw [hasGroup_inlineJump0 hb d t hk.1, hasGroup_inlineJump0 hb d e hk.2]; rfl
  | d, .jump _ _, _ => by
    dsimp only [inlineJump0]; split
    · split
      · exact hasGroup_letBindTup (by rw [hasGroup_shiftTFlat]; exact hb) _ 0
      · rfl
    · rfl
  | _, .ret _, _ | _, .exit _ _, _ | _, .hlt, _ => rfl
  | _, .group _ _, hk => by cases hk

private theorem wfCheck_inlineJump0N {rs : List Ty} {ts0 : List Ty} {G : List Ty}
    {D : List (List Ty)} {body : TFlat rs}
    (hbody : body.wfCheck (pushTypes ts0 G) (ts0 :: D) = true) (hbGrp : hasGroup body = false) :
    ∀ (n : Nat) (k : TFlat rs), hasGroup k = false → k.wfCheck G (ts0 :: D) = true →
      (inlineJump0N body ts0 n k).wfCheck G (ts0 :: D) = true
  | 0, _, _, hk => hk
  | n + 1, k, hkGrp, hk =>
    wfCheck_inlineJump0N hbody hbGrp n (inlineJump0 body ts0 0 k)
      (hasGroup_inlineJump0 hbGrp 0 k hkGrp)
      (wfCheck_inlineJump0 hbody k (GLocal := []) hkGrp hk)

private theorem unrollBoundedStep_eq_some {cfg : ZeroPeelConfig} {constEnv : ConstEnv}
    {rs ts0 : List Ty} {body k res : TFlat rs}
    (hu : unrollBoundedStep cfg constEnv ts0 body k = some res) :
    ∃ (initArgs : Tup (Arg K) ts0) (trip : Nat),
      k = .jump (ts := ts0) 0 initArgs ∧
      ((∃ doneBlk bodySkel,
          outlineSpine (pushTypes ts0 []) body = some (doneBlk, bodySkel) ∧
          hasGroup bodySkel = false ∧
          res = .group (sig := [[i64, i64]]) (.cons doneBlk .nil)
            (.group (sig := [ts0]) (.cons bodySkel .nil)
              (inlineJump0N bodySkel ts0 trip (.jump (ts := ts0) 0 initArgs)))) ∨
       (hasGroup body = false ∧
        res = .group (sig := [ts0]) (.cons body .nil)
          (inlineJump0N body ts0 trip (.jump (ts := ts0) 0 initArgs)))) := by
  dsimp only [unrollBoundedStep] at hu
  split at hu; · cases hu
  cases k with
  | jump j args =>
    by_cases hj0 : j = 0
    · subst hj0
      split at hu
      · rename_i hJumpEq; cases hJumpEq
        split at hu
        · rename_i hTs; subst hTs
          split at hu
          · split at hu
            · split at hu
              · split at hu
                · rename_i trip _
                  split at hu
                  · split at hu
                    · rename_i doneBlk bodySkel ho
                      split at hu
                      · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
                        cases hu
                        exact ⟨args, trip, rfl, Or.inl ⟨doneBlk, bodySkel, ho, hc.1.1, rfl⟩⟩
                      · cases hu
                    · split at hu
                      · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
                        cases hu
                        exact ⟨args, trip, rfl, Or.inr ⟨hc.1.1, rfl⟩⟩
                      · cases hu
                  · cases hu
                · cases hu
              · cases hu
            · cases hu
          · cases hu
        · cases hu
      · cases hu
    · cases j
      · exact absurd rfl hj0
      · cases hu
  | let_ _ _ | load _ _ _ | store _ _ _ | call _ _ _ _ | jnz _ _ _ | ret _
  | exit _ _ | hlt | group _ _ => cases hu

public theorem unrollBoundedStep_wf {cfg : ZeroPeelConfig} {constEnv : ConstEnv}
    {rs ts0 : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hu : unrollBoundedStep cfg constEnv ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  obtain ⟨initArgs, trip, rfl, hCase⟩ := unrollBoundedStep_eq_some hu
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  rcases hCase with ⟨doneBlk, bodySkel, ho, hSkelGrp, rfl⟩ | ⟨hBodyGrp, rfl⟩
  · have hBodyWf : body.wfCheck (pushTypes ts0 [] ++ GOuter) (ts0 :: DOuter) = true := by
      rw [← pushTypes_append, List.nil_append]; exact hwf.1
    obtain ⟨hDoneWf, hSkelWf⟩ := wfCheck_outlineSpine body (pushTypes ts0 []) ho hBodyWf
    rw [← pushTypes_append, List.nil_append] at hSkelWf
    have hkWf : (TFlat.jump (rs := rs) (ts := ts0) 0 initArgs).wfCheck GOuter
        (ts0 :: [i64, i64] :: DOuter) = true := by
      have hk := hwf.2; rw [wfCheck_jump_eq] at hk ⊢; exact hk
    rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true,
      wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true]
    exact ⟨hDoneWf, hSkelWf, wfCheck_inlineJump0N hSkelWf hSkelGrp trip _ rfl hkWf⟩
  · rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true]
    exact ⟨hwf.1, wfCheck_inlineJump0N hwf.1 hBodyGrp trip _ rfl hwf.2⟩

/-! ## Section 5: Full-Function WF, WP, CallsOk & Module Correctness -/


/-! ## Section 2: WP Soundness for `unrollBoundedStep` -/

private theorem denoteArg_remapArg2 (V : Ty → Type) {vsExtra vsLoc vsOuter : List ((t : Ty) × V t)}
    {i0 i1 : Nat} {v0 v1 : V i64}
    (h0 : listGet? vsLoc i0 = some ⟨i64, v0⟩) (h1 : listGet? vsLoc i1 = some ⟨i64, v1⟩)
    {t : Ty} {a a' : Arg K t}
    (hr : remapArg2 vsLoc.length i0 i1 vsExtra.length a = some a') :
    denoteArg (vsExtra ++ ⟨i64, v1⟩ :: ⟨i64, v0⟩ :: vsOuter) a' =
      denoteArg (vsExtra ++ vsLoc ++ vsOuter) a := by
  cases a with
  | imm c => dsimp only [remapArg2] at hr; cases hr; rfl
  | var idx =>
    dsimp only [remapArg2] at hr
    by_cases hlt : idx < vsExtra.length
    · rw [ite_eq_left hlt] at hr; cases hr
      dsimp only [denoteArg, lookupV]
      rw [listGet?_eq_getElem?, listGet?_eq_getElem?, List.append_assoc,
        List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [ite_eq_right hlt] at hr
      have hGe0 : vsExtra.length ≤ idx := Nat.le_of_not_lt hlt
      by_cases hrel : idx - vsExtra.length < vsLoc.length
      · rw [ite_eq_left hrel] at hr
        have hRelLt : idx - vsExtra.length < vsLoc.length := hrel
        by_cases ht : (t == i64) = true
        · rw [ite_eq_left ht] at hr
          have htEq : t = i64 := beq_iff_eq.mp ht; subst htEq
          by_cases he0 : (idx - vsExtra.length == i0) = true
          · rw [ite_eq_left he0] at hr; cases hr
            have hi0 : idx - vsExtra.length = i0 := beq_iff_eq.mp he0
            dsimp only [denoteArg, lookupV]
            rw [listGet?_append_drop vsExtra _ (vsExtra.length + 1) (by omega),
              show vsExtra.length + 1 - vsExtra.length = 1 by omega,
              listGet?_cons_succ_eq, listGet?_cons_zero_eq]
            rw [List.append_assoc, listGet?_append_drop vsExtra _ idx hGe0, hi0,
              listGet?_eq_getElem?, List.getElem?_append_left (hi0 ▸ hRelLt),
              ← listGet?_eq_getElem?, h0]
          · rw [ite_eq_right he0] at hr
            by_cases he1 : (idx - vsExtra.length == i1) = true
            · rw [ite_eq_left he1] at hr; cases hr
              have hi1 : idx - vsExtra.length = i1 := beq_iff_eq.mp he1
              dsimp only [denoteArg, lookupV]
              rw [listGet?_append_drop vsExtra _ vsExtra.length (Nat.le_refl _),
                Nat.sub_self, listGet?_cons_zero_eq]
              rw [List.append_assoc, listGet?_append_drop vsExtra _ idx hGe0, hi1,
                listGet?_eq_getElem?, List.getElem?_append_left (hi1 ▸ hRelLt),
                ← listGet?_eq_getElem?, h1]
            · rw [ite_eq_right he1] at hr; cases hr
        · rw [ite_eq_right ht] at hr; cases hr
      · rw [ite_eq_right hrel] at hr; cases hr
        dsimp only [denoteArg, lookupV]
        have hGe2 : vsLoc.length ≤ idx - vsExtra.length := Nat.le_of_not_lt hrel
        have hGe : vsExtra.length + vsLoc.length ≤ idx := by omega
        rw [listGet?_append_drop (vsExtra ++ vsLoc) vsOuter idx
          (by rw [List.length_append]; exact hGe), List.length_append]
        rw [listGet?_append_drop vsExtra _
          (vsExtra.length + 2 + (idx - vsExtra.length - vsLoc.length))
          (by omega)]
        rw [show vsExtra.length + 2 + (idx - vsExtra.length - vsLoc.length) - vsExtra.length =
          (idx - (vsExtra.length + vsLoc.length)) + 2 by omega]
        rw [listGet?_cons_succ_eq, listGet?_cons_succ_eq]

private theorem denoteArgs_remapTup2 (V : Ty → Type) {vsExtra vsLoc vsOuter : List ((t : Ty) × V t)}
    {i0 i1 : Nat} {v0 v1 : V i64}
    (h0 : listGet? vsLoc i0 = some ⟨i64, v0⟩) (h1 : listGet? vsLoc i1 = some ⟨i64, v1⟩) :
    {ts : List Ty} → {args args' : Tup (Arg K) ts} →
    remapTup2 vsLoc.length i0 i1 vsExtra.length args = some args' →
    denoteArgs (vsExtra ++ ⟨i64, v1⟩ :: ⟨i64, v0⟩ :: vsOuter) args' =
      denoteArgs (vsExtra ++ vsLoc ++ vsOuter) args
  | [], (), (), _ => rfl
  | _ :: _, (a, rest), _, hr => by
    dsimp only [remapTup2] at hr
    cases h1' : remapArg2 vsLoc.length i0 i1 vsExtra.length a <;> simp [h1'] at hr
    cases h2' : remapTup2 vsLoc.length i0 i1 vsExtra.length rest <;> simp [h2'] at hr
    subst hr; rw [denoteArgs_cons_eq, denoteArgs_cons_eq,
      denoteArg_remapArg2 V h0 h1 h1', denoteArgs_remapTup2 V h0 h1 h2']

mutual
private theorem denote_remapTFlat2 (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    {vsLoc vsOuter : List ((t : Ty) × V t)} {i0 i1 : Nat} {v0 v1 : V i64}
    (h0 : listGet? vsLoc i0 = some ⟨i64, v0⟩) (h1 : listGet? vsLoc i1 = some ⟨i64, v1⟩) :
    (tf : TFlat rs) → (vsExtra : List ((t : Ty) × V t)) →
    (ls : List ((ts : List Ty) × L ts)) → {tf' : TFlat rs} →
    remapTFlat2 vsLoc.length i0 i1 vsExtra.length tf = some tf' →
    denote V L tf' (vsExtra ++ ⟨i64, v1⟩ :: ⟨i64, v0⟩ :: vsOuter) ls =
      denote V L tf (vsExtra ++ vsLoc ++ vsOuter) ls
  | .let_ (ts := ts) op k, vsExtra, ls, _, hr => by
    dsimp only [remapTFlat2] at hr
    cases ha : remapTup2 vsLoc.length i0 i1 vsExtra.length op.args <;> simp [ha] at hr
    cases hk : remapTFlat2 vsLoc.length i0 i1 (vsExtra.length + ts.length) k <;> simp [hk] at hr
    subst hr; rw [denote_let_eq, denote_let_eq, denoteArgs_remapTup2 V h0 h1 ha]
    cases denoteArgs (vsExtra ++ vsLoc ++ vsOuter) op.args with
    | none => rfl
    | some _ =>
      dsimp only; congr 1; funext res
      have hRec := denote_remapTFlat2 V L (vsOuter := vsOuter) h0 h1 k (pushTup res vsExtra) ls
        (by rw [pushTup_length]; exact hk)
      simpa [pushTup_append_assoc] using hRec
  | .load t a k, vsExtra, ls, _, hr => by
    dsimp only [remapTFlat2] at hr
    cases ha : remapArg2 vsLoc.length i0 i1 vsExtra.length a <;> simp [ha] at hr
    cases hk : remapTFlat2 vsLoc.length i0 i1 (vsExtra.length + 1) k <;> simp [hk] at hr
    subst hr; rw [denote_load_eq, denote_load_eq, denoteArg_remapArg2 V h0 h1 ha]
    cases denoteArg (vsExtra ++ vsLoc ++ vsOuter) a with
    | none => rfl
    | some _ =>
      dsimp only; congr 1; funext v
      exact denote_remapTFlat2 V L h0 h1 k (⟨t, v⟩ :: vsExtra) ls hk
  | .store v a k, vsExtra, ls, _, hr => by
    dsimp only [remapTFlat2] at hr
    cases hv : remapArg2 vsLoc.length i0 i1 vsExtra.length v <;> simp [hv] at hr
    cases ha : remapArg2 vsLoc.length i0 i1 vsExtra.length a <;> simp [ha] at hr
    cases hk : remapTFlat2 vsLoc.length i0 i1 vsExtra.length k <;> simp [hk] at hr
    subst hr; rw [denote_store_eq, denote_store_eq, denoteArg_remapArg2 V h0 h1 hv,
      denoteArg_remapArg2 V h0 h1 ha, denote_remapTFlat2 V L h0 h1 k vsExtra ls hk]
  | .call f bs args k, vsExtra, ls, _, hr => by
    dsimp only [remapTFlat2] at hr
    cases ha : remapTup2 vsLoc.length i0 i1 vsExtra.length args <;> simp [ha] at hr
    cases hk : remapTFlat2 vsLoc.length i0 i1 (vsExtra.length + bs.length) k <;> simp [hk] at hr
    subst hr; rw [denote_call_eq, denote_call_eq, denoteArgs_remapTup2 V h0 h1 ha]
    cases denoteArgs (vsExtra ++ vsLoc ++ vsOuter) args with
    | none => rfl
    | some _ =>
      dsimp only; congr 1; funext res
      have hRec := denote_remapTFlat2 V L (vsOuter := vsOuter) h0 h1 k (pushTup res vsExtra) ls
        (by rw [pushTup_length]; exact hk)
      simpa [pushTup_append_assoc] using hRec
  | .jnz c t e, vsExtra, ls, _, hr => by
    dsimp only [remapTFlat2] at hr
    cases hc : remapArg2 vsLoc.length i0 i1 vsExtra.length c <;> simp [hc] at hr
    cases ht : remapTFlat2 vsLoc.length i0 i1 vsExtra.length t <;> simp [ht] at hr
    cases he : remapTFlat2 vsLoc.length i0 i1 vsExtra.length e <;> simp [he] at hr
    subst hr; rw [denote_jnz_eq, denote_jnz_eq, denoteArg_remapArg2 V h0 h1 hc,
      denote_remapTFlat2 V L h0 h1 t vsExtra ls ht, denote_remapTFlat2 V L h0 h1 e vsExtra ls he]
  | .jump j args, vsExtra, ls, _, hr => by
    dsimp only [remapTFlat2] at hr
    rcases Option.map_eq_some_iff.mp hr with ⟨args', ha, rfl⟩
    rw [denote_jump_eq, denote_jump_eq, denoteArgs_remapTup2 V h0 h1 ha]
  | .ret vs', vsExtra, ls, _, hr => by
    dsimp only [remapTFlat2] at hr
    rcases Option.map_eq_some_iff.mp hr with ⟨vs'', ha, rfl⟩
    rw [denote_ret_eq, denote_ret_eq, denoteArgs_remapTup2 V h0 h1 ha]
  | .exit f args, vsExtra, ls, _, hr => by
    dsimp only [remapTFlat2] at hr
    rcases Option.map_eq_some_iff.mp hr with ⟨args', ha, rfl⟩
    rw [denote_exit_eq, denote_exit_eq, denoteArgs_remapTup2 V h0 h1 ha]
  | .hlt, _, _, _, hr => by dsimp only [remapTFlat2] at hr; cases hr; rfl
  | .group bs k, vsExtra, ls, _, hr => by
    dsimp only [remapTFlat2] at hr
    cases hb : remapTBlocks2 vsLoc.length i0 i1 vsExtra.length bs <;> simp [hb] at hr
    cases hk : remapTFlat2 vsLoc.length i0 i1 vsExtra.length k <;> simp [hk] at hr
    subst hr; rw [denote_group_eq, denote_group_eq]; congr 1
    · funext Js; exact denoteB_remapTBlocks2 V L h0 h1 bs vsExtra (pushTup Js ls) hb
    · funext Js; exact denote_remapTFlat2 V L h0 h1 k vsExtra (pushTup Js ls) hk

private theorem denoteB_remapTBlocks2 (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    {vsLoc vsOuter : List ((t : Ty) × V t)} {i0 i1 : Nat} {v0 v1 : V i64}
    (h0 : listGet? vsLoc i0 = some ⟨i64, v0⟩) (h1 : listGet? vsLoc i1 = some ⟨i64, v1⟩) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → (vsExtra : List ((t : Ty) × V t)) →
    (ls : List ((ts : List Ty) × L ts)) → {bs' : TBlocks rs sig} →
    remapTBlocks2 vsLoc.length i0 i1 vsExtra.length bs = some bs' →
    denoteB V L bs' (vsExtra ++ ⟨i64, v1⟩ :: ⟨i64, v0⟩ :: vsOuter) ls =
      denoteB V L bs (vsExtra ++ vsLoc ++ vsOuter) ls
  | _, .nil, _, _, _, hr => by dsimp only [remapTBlocks2] at hr; cases hr; rfl
  | _, .cons (ts := ts) b bs, vsExtra, ls, _, hr => by
    dsimp only [remapTBlocks2] at hr
    cases hb : remapTFlat2 vsLoc.length i0 i1 (vsExtra.length + ts.length) b <;> simp [hb] at hr
    cases hbs : remapTBlocks2 vsLoc.length i0 i1 vsExtra.length bs <;> simp [hbs] at hr
    subst hr; rw [denoteB_cons_eq, denoteB_cons_eq]; congr 1
    · funext xs
      have hRec := denote_remapTFlat2 V L (vsOuter := vsOuter) h0 h1 b (pushTup xs vsExtra) ls
        (by rw [pushTup_length]; exact hb)
      simpa [pushTup_append_assoc] using hRec
    · exact denoteB_remapTBlocks2 V L h0 h1 bs vsExtra ls hbs
end

private theorem ctxTypes_get?_i64 {G : List Ty} {vs : List ((t : Ty) × Val t)}
    (hCtx : CtxTypes G vs) {i : Nat} (hChk : checkArg G i64 (.var i) = true) :
    ∃ v : Val i64, listGet? vs i = some ⟨i64, v⟩ := by
  have hG := checkArg_listGet?_some hChk
  induction hCtx generalizing i with
  | nil => cases hG
  | @cons t G' v vs' _ ih =>
    cases i with
    | zero =>
      rw [listGet?_cons_zero_eq] at hG; cases hG
      exact ⟨v, listGet?_cons_zero_eq _ _⟩
    | succ i' =>
      rw [listGet?_cons_succ_eq] at hG
      obtain ⟨v', hv'⟩ := ih (by dsimp only [checkArg]; rw [hG]; rfl) hG
      exact ⟨v', by rw [listGet?_cons_succ_eq]; exact hv'⟩

private theorem outlineSpine_wp {Γ : Env} {rs ts0 : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {doneBlk : TFlat rs} {JSkel : Cont ts0} {JDone : Cont [i64, i64]}
    (hDoneClosed : ∀ v0 v1 m',
      wp Γ Q X (denote Val Cont doneBlk (⟨i64, v1⟩ :: ⟨i64, v0⟩ :: vsOuter)
        (⟨[i64, i64], JDone⟩ :: lsOuter)) m' → JDone (v0, v1, ()) m') :
    (tf : TFlat rs) → (localTys : List Ty) → (vsLoc : List ((t : Ty) × Val t)) →
    {skel : TFlat rs} → {m : Mem 64} →
    CtxTypes localTys vsLoc →
    outlineSpine localTys tf = some (doneBlk, skel) →
    wp Γ Q X (denote Val Cont tf (vsLoc ++ vsOuter) (⟨ts0, JSkel⟩ :: lsOuter)) m →
    wp Γ Q X (denote Val Cont skel (vsLoc ++ vsOuter)
      (⟨ts0, JSkel⟩ :: ⟨[i64, i64], JDone⟩ :: lsOuter)) m
  | .let_ op k, localTys, vsLoc, skel, m, hCtx, ho, hwp => by
    dsimp only [outlineSpine] at ho
    rcases Option.map_eq_some_iff.mp ho with ⟨⟨d', k'⟩, hRec, hPair⟩; cases hPair
    rw [denote_let_eq] at hwp ⊢
    cases hda : denoteArgs (vsLoc ++ vsOuter) op.args with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_let] at hwp ⊢
      exact Op.wp_mono (fun r hr => by
        rw [pushTup_append_assoc] at hr ⊢
        exact outlineSpine_wp hDoneClosed k _ (pushTup r vsLoc)
          (CtxTypes_pushTup r hCtx) hRec hr) hwp
  | .load t a k, localTys, vsLoc, skel, m, hCtx, ho, hwp => by
    dsimp only [outlineSpine] at ho
    rcases Option.map_eq_some_iff.mp ho with ⟨⟨d', k'⟩, hRec, hPair⟩; cases hPair
    rw [denote_load_eq] at hwp ⊢
    cases hda : denoteArg (vsLoc ++ vsOuter) a with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_load] at hwp ⊢
      obtain ⟨v, hv, hk⟩ := hwp
      exact ⟨v, hv, outlineSpine_wp hDoneClosed k (t :: localTys) (⟨t, v⟩ :: vsLoc)
        (.cons hCtx) hRec hk⟩
  | .store v a k, localTys, vsLoc, skel, m, hCtx, ho, hwp => by
    dsimp only [outlineSpine] at ho
    rcases Option.map_eq_some_iff.mp ho with ⟨⟨d', k'⟩, hRec, hPair⟩; cases hPair
    rw [denote_store_eq] at hwp ⊢
    cases hdv : denoteArg (vsLoc ++ vsOuter) v with
    | none => rw [hdv] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      cases hda : denoteArg (vsLoc ++ vsOuter) a with
      | none => rw [hdv, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some _ =>
        rw [hdv, hda] at hwp; dsimp only at hwp ⊢; rw [wp_store] at hwp ⊢
        exact ⟨hwp.1, outlineSpine_wp hDoneClosed k localTys vsLoc hCtx hRec hwp.2⟩
  | .jnz c t e, localTys, vsLoc, skel, m, hCtx, ho, hwp => by
    have hLen : localTys.length = vsLoc.length := (CtxTypes_length hCtx).symm
    have hJumpArm : ∀ (e0 : TFlat rs) (i0 i1 : Nat),
        zpJumps 0 e0 = 0 →
        checkArg localTys i64 (.var i0) = true → checkArg localTys i64 (.var i1) = true →
        remapTFlat2 localTys.length i0 i1 0 e0 = some doneBlk →
        wp Γ Q X (denote Val Cont e0 (vsLoc ++ vsOuter) (⟨ts0, JSkel⟩ :: lsOuter)) m →
        wp Γ Q X (denote Val Cont (.jump (ts := [i64, i64]) 1 (.var i0, .var i1, ()))
          (vsLoc ++ vsOuter) (⟨ts0, JSkel⟩ :: ⟨[i64, i64], JDone⟩ :: lsOuter)) m := by
      intro e0 i0 i1 hz h0 h1 hr he0
      obtain ⟨v0, hv0⟩ := ctxTypes_get?_i64 hCtx h0
      obtain ⟨v1, hv1⟩ := ctxTypes_get?_i64 hCtx h1
      have hLt0 : i0 < vsLoc.length :=
        (List.getElem?_eq_some_iff.mp (listGet?_eq_getElem? vsLoc i0 ▸ hv0)).1
      have hLt1 : i1 < vsLoc.length :=
        (List.getElem?_eq_some_iff.mp (listGet?_eq_getElem? vsLoc i1 ▸ hv1)).1
      have hd0 : denoteArg (vsLoc ++ vsOuter) (.var i0 : Arg K i64) = some (.var v0) := by
        dsimp only [denoteArg, lookupV]
        rw [listGet?_eq_getElem?, List.getElem?_append_left hLt0, ← listGet?_eq_getElem?, hv0]
        dsimp only; rw [PassFlatKit.castTy_self]
      have hd1 : denoteArg (vsLoc ++ vsOuter) (.var i1 : Arg K i64) = some (.var v1) := by
        dsimp only [denoteArg, lookupV]
        rw [listGet?_eq_getElem?, List.getElem?_append_left hLt1, ← listGet?_eq_getElem?, hv1]
        dsimp only; rw [PassFlatKit.castTy_self]
      rw [denote_jump_eq, denoteArgs_pair_eq, lookupL_1, hd0, hd1]; dsimp only; rw [wp_jump]
      refine hDoneClosed v0 v1 m ?_
      have hz' : zpJumps 0 doneBlk = 0 := (zpJumps_remapTFlat2 e0 0 0 hr).trans hz
      have hu1 := denote_unshiftLabelsTFlat Val Cont JDone doneBlk
        (⟨i64, v1⟩ :: ⟨i64, v0⟩ :: vsOuter) [] lsOuter hz'
      have hu2 := denote_unshiftLabelsTFlat Val Cont JSkel doneBlk
        (⟨i64, v1⟩ :: ⟨i64, v0⟩ :: vsOuter) [] lsOuter hz'
      dsimp only [List.length, List.nil_append] at hu1 hu2
      rw [← hu1, hu2]
      have hRem := denote_remapTFlat2 Val Cont (vsOuter := vsOuter) hv0 hv1 e0 []
        (⟨ts0, JSkel⟩ :: lsOuter) (hLen ▸ hr)
      dsimp only [List.nil_append] at hRem; rw [hRem]; exact he0
    have hShArm : ∀ (u : TFlat rs),
        denote Val Cont (shiftLabelsTFlat 1 1 u) (vsLoc ++ vsOuter)
          (⟨ts0, JSkel⟩ :: ⟨[i64, i64], JDone⟩ :: lsOuter) =
        denote Val Cont u (vsLoc ++ vsOuter) (⟨ts0, JSkel⟩ :: lsOuter) := fun u => by
      have hS := denote_shiftLabelsTFlat Val Cont u (vsLoc ++ vsOuter)
        [⟨ts0, JSkel⟩] [⟨[i64, i64], JDone⟩] lsOuter
      simpa using hS
    dsimp only [outlineSpine] at ho
    split at ho
    · rename_i hc1; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hc1
      split at ho
      · split at ho
        · rename_i i0 i1 _
          split at ho
          · rename_i hChk; rw [Bool.and_eq_true] at hChk
            split at ho
            · rename_i d' hr; cases ho
              rw [denote_jnz_eq] at hwp ⊢
              cases hdc : denoteArg (vsLoc ++ vsOuter) c with
              | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
              | some _ =>
                rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
                exact ⟨fun ht => by rw [hShArm]; exact hwp.1 ht,
                  fun hf => hJumpArm e i0 i1 hc1.2 hChk.1 hChk.2 hr (hwp.2 hf)⟩
            · cases ho
          · cases ho
        · cases ho
      · rcases Option.map_eq_some_iff.mp ho with ⟨⟨d', t'⟩, hRec, hPair⟩; cases hPair
        rw [denote_jnz_eq] at hwp ⊢
        cases hdc : denoteArg (vsLoc ++ vsOuter) c with
        | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
        | some _ =>
          rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
          exact ⟨fun ht => outlineSpine_wp hDoneClosed t localTys vsLoc hCtx hRec (hwp.1 ht),
            fun hf => by rw [hShArm]; exact hwp.2 hf⟩
    · split at ho
      · rename_i hc2; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hc2
        split at ho
        · split at ho
          · rename_i i0 i1 _
            split at ho
            · rename_i hChk; rw [Bool.and_eq_true] at hChk
              split at ho
              · rename_i d' hr; cases ho
                rw [denote_jnz_eq] at hwp ⊢
                cases hdc : denoteArg (vsLoc ++ vsOuter) c with
                | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
                | some _ =>
                  rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
                  exact ⟨fun ht => hJumpArm t i0 i1 hc2.2 hChk.1 hChk.2 hr (hwp.1 ht),
                    fun hf => by rw [hShArm]; exact hwp.2 hf⟩
              · cases ho
            · cases ho
          · cases ho
        · rcases Option.map_eq_some_iff.mp ho with ⟨⟨d', e'⟩, hRec, hPair⟩; cases hPair
          rw [denote_jnz_eq] at hwp ⊢
          cases hdc : denoteArg (vsLoc ++ vsOuter) c with
          | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
          | some _ =>
            rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
            exact ⟨fun ht => by rw [hShArm]; exact hwp.1 ht,
              fun hf => outlineSpine_wp hDoneClosed e localTys vsLoc hCtx hRec (hwp.2 hf)⟩
      · cases ho
  | .call _ _ _ _, _, _, _, _, _, ho, _ | .jump _ _, _, _, _, _, _, ho, _
  | .ret _, _, _, _, _, _, ho, _ | .exit _ _, _, _, _, _, _, ho, _
  | .hlt, _, _, _, _, _, ho, _ | .group _ _, _, _, _, _, _, ho, _ => by
    dsimp only [outlineSpine] at ho; cases ho

private theorem inlineJump0N_wp {Γ : Env} {rs ts0 : List Ty} {Q : Post rs} {X : XPost}
    {G : List Ty} {D : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hvs : CtxTypes G vs) (hls : CtxTypes D ls)
    {body : TFlat rs} {JStar : Cont ts0}
    (hBodyWf : body.wfCheck (pushTypes ts0 G) (ts0 :: D) = true) (hbGrp : hasGroup body = false)
    (hUnroll : ∀ xs m, JStar xs m →
      wp Γ Q X (denote Val Cont body (pushTup xs vs) (⟨ts0, JStar⟩ :: ls)) m) :
    ∀ (n : Nat) (k : TFlat rs) {m : Mem 64},
      hasGroup k = false → k.wfCheck G (ts0 :: D) = true →
      wp Γ Q X (denote Val Cont k vs (⟨ts0, JStar⟩ :: ls)) m →
      wp Γ Q X (denote Val Cont (inlineJump0N body ts0 n k) vs (⟨ts0, JStar⟩ :: ls)) m
  | 0, _, _, _, _, hwp => hwp
  | n + 1, k, _, hkGrp, hkWf, hwp =>
    inlineJump0N_wp hvs hls hBodyWf hbGrp hUnroll n (inlineJump0 body ts0 0 k)
      (hasGroup_inlineJump0 hbGrp 0 k hkGrp)
      (wfCheck_inlineJump0 hBodyWf k (GLocal := []) hkGrp hkWf)
      (inlineJump0_wp hvs hls hUnroll k (GLocal := []) (vsLocal := []) .nil hkGrp hkWf hwp)

public theorem unrollBoundedStep_wp {Γ : Env} {rs ts0 : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes GOuter vs) (hCtxL : CtxTypes DOuter ls)
    {cfg : ZeroPeelConfig} {cenv : ConstEnv} {body k res : TFlat rs} {m : Mem 64}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hu : unrollBoundedStep cfg cenv ts0 body k = some res)
    (hwp : wp Γ Q X (denote Val Cont (.group (@TBlocks.cons rs ts0 [] body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont res vs ls) m := by
  obtain ⟨initArgs, trip, rfl, hCase⟩ := unrollBoundedStep_eq_some hu
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
  have hRV := ctxRel_refl_vs (vs := vs); have hRL := ctxRel_refl_ls (ls := ls)
  let k0 : TFlat rs := .jump (ts := ts0) 0 initArgs
  let bodiesOrig : Tup Cont [ts0] → Blocks Val Cont rs [ts0] :=
    fun Js => denoteB Val Cont (.cons body .nil) vs (pushTup Js ls)
  have hWfOrig (Js₁ Js₂ : Tup Cont [ts0]) :=
    denoteB_wf (@TBlocks.cons rs ts0 [] body .nil) hRV (ctxRel_pushTup Js₁ Js₂ hRL)
  rw [denote_group_eq] at hwp
  rw [wp_group_iff hG hD hWfOrig (fun Js₁ Js₂ =>
    denote_wf k0 hRV (ctxRel_pushTup Js₁ Js₂ hRL))] at hwp
  let JOrig : Cont ts0 := (lfp Γ Q X bodiesOrig).fst
  have hPushOrig : pushTup (lfp Γ Q X bodiesOrig) ls = ⟨ts0, JOrig⟩ :: ls := by
    cases hEq : lfp Γ Q X bodiesOrig with | mk jl u => cases u; dsimp only [JOrig]; rw [hEq]; rfl
  rcases hCase with ⟨doneBlk, bodySkel, ho, hSkelGrp, rfl⟩ | ⟨hBodyGrp, rfl⟩
  · have hBodyWf : body.wfCheck (pushTypes ts0 [] ++ GOuter) (ts0 :: DOuter) = true := by
      rw [← pushTypes_append, List.nil_append]; exact hwf.1
    obtain ⟨_, hSkelWf⟩ := wfCheck_outlineSpine body (pushTypes ts0 []) ho hBodyWf
    rw [← pushTypes_append, List.nil_append] at hSkelWf
    let bodiesDone : Tup Cont [[i64, i64]] → Blocks Val Cont rs [[i64, i64]] :=
      fun Js => denoteB Val Cont (.cons doneBlk .nil) vs (pushTup Js ls)
    have hWfDone (Js₁ Js₂ : Tup Cont [[i64, i64]]) :=
      denoteB_wf (@TBlocks.cons rs [i64, i64] [] doneBlk .nil) hRV (ctxRel_pushTup Js₁ Js₂ hRL)
    let innerG : TFlat rs := .group (sig := [ts0]) (.cons bodySkel .nil)
      (inlineJump0N bodySkel ts0 trip k0)
    rw [denote_group_eq]
    rw [wp_group_iff hG hD hWfDone (fun Js₁ Js₂ =>
      denote_wf innerG hRV (ctxRel_pushTup Js₁ Js₂ hRL))]
    let JDone : Cont [i64, i64] := (lfp Γ Q X bodiesDone).fst
    have hPushDone : pushTup (lfp Γ Q X bodiesDone) ls = ⟨[i64, i64], JDone⟩ :: ls := by
      cases hEq : lfp Γ Q X bodiesDone with | mk jl u => cases u; dsimp only [JDone]; rw [hEq]; rfl
    have hDoneClosed : ∀ v0 v1 m',
        wp Γ Q X (denote Val Cont doneBlk (⟨i64, v1⟩ :: ⟨i64, v0⟩ :: vs)
          (⟨[i64, i64], JDone⟩ :: ls)) m' → JDone (v0, v1, ()) m' := by
      intro v0 v1 m' hd
      have hCl := lfp_closed (Γ := Γ) (Q := Q) (X := X) hG hD hWfDone
      rw [closed_iff] at hCl
      refine hCl .here (v0, v1, ()) m' ?_
      change wp Γ Q X (denote Val Cont doneBlk (⟨i64, v1⟩ :: ⟨i64, v0⟩ :: vs)
        (pushTup (lfp Γ Q X bodiesDone) ls)) m'
      rwa [hPushDone]
    rw [hPushDone]; dsimp only [innerG]
    let ls1 := ⟨[i64, i64], JDone⟩ :: ls
    have hD1 := ctx_monoD_of_ls (ls := ls1); have hRL1 := ctxRel_refl_ls (ls := ls1)
    let bodiesSkel : Tup Cont [ts0] → Blocks Val Cont rs [ts0] :=
      fun Js => denoteB Val Cont (.cons bodySkel .nil) vs (pushTup Js ls1)
    have hWfSkel (Js₁ Js₂ : Tup Cont [ts0]) :=
      denoteB_wf (@TBlocks.cons rs ts0 [] bodySkel .nil) hRV (ctxRel_pushTup Js₁ Js₂ hRL1)
    rw [denote_group_eq]
    rw [wp_group_iff hG hD1 hWfSkel (fun Js₁ Js₂ =>
      denote_wf (inlineJump0N bodySkel ts0 trip k0) hRV (ctxRel_pushTup Js₁ Js₂ hRL1))]
    let JSkel : Cont ts0 := (lfp Γ Q X bodiesSkel).fst
    have hPushSkel : pushTup (lfp Γ Q X bodiesSkel) ls1 = ⟨ts0, JSkel⟩ :: ls1 := by
      cases hEq : lfp Γ Q X bodiesSkel with | mk jl u => cases u; dsimp only [JSkel]; rw [hEq]; rfl
    have hClOrig : Closed Γ Q X (bodiesOrig (JSkel, ())) (JSkel, ()) := by
      rw [closed_iff]; intro _ i xs m' hb
      cases i with
      | there j => exact nomatch j
      | here =>
        change wp Γ Q X (denote Val Cont body (pushTup xs vs) (⟨ts0, JSkel⟩ :: ls)) m' at hb
        have hSk := outlineSpine_wp (JSkel := JSkel) (JDone := JDone) hDoneClosed body
          (pushTypes ts0 []) (pushTup xs []) (CtxTypes_pushTup xs .nil) ho
          (by rw [← pushTup_append, List.nil_append]; exact hb)
        rw [← pushTup_append, List.nil_append] at hSk
        have hClS := lfp_closed (Γ := Γ) (Q := Q) (X := X) hG hD1 hWfSkel
        rw [closed_iff] at hClS
        refine hClS .here xs m' ?_
        change wp Γ Q X (denote Val Cont bodySkel (pushTup xs vs)
          (pushTup (lfp Γ Q X bodiesSkel) ls1)) m'
        rwa [hPushSkel]
    have hK0Skel : wp Γ Q X (denote Val Cont k0 vs (⟨ts0, JSkel⟩ :: ls1)) m := by
      rw [hPushOrig] at hwp
      dsimp only [k0] at hwp ⊢; rw [denote_jump_eq] at hwp ⊢
      rw [lookupL_0] at hwp ⊢
      cases hda : denoteArgs vs initArgs with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some _ =>
        rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_jump] at hwp ⊢
        exact lfp_le hClOrig .here _ m hwp
    have hUnrollSkel : ∀ xs m', JSkel xs m' →
        wp Γ Q X (denote Val Cont bodySkel (pushTup xs vs) (⟨ts0, JSkel⟩ :: ls1)) m' := by
      intro xs m' hJS
      have hU := lfp_unroll_single hG hD1 hWfSkel xs m' hJS
      change wp Γ Q X ((denoteB Val Cont (.cons bodySkel .nil) vs
        (pushTup (lfp Γ Q X bodiesSkel) ls1)).get .here xs) m' at hU
      rwa [hPushSkel, denoteB_cons_eq] at hU
    have hk0Wf : k0.wfCheck GOuter (ts0 :: [i64, i64] :: DOuter) = true := by
      have hk := hwf.2; dsimp only [k0]; rw [wfCheck_jump_eq] at hk ⊢; exact hk
    rw [hPushSkel]
    exact inlineJump0N_wp hCtxV (.cons hCtxL) hSkelWf hSkelGrp hUnrollSkel trip k0 rfl hk0Wf hK0Skel
  · rw [denote_group_eq]
    rw [wp_group_iff hG hD hWfOrig (fun Js₁ Js₂ =>
      denote_wf (inlineJump0N body ts0 trip k0) hRV (ctxRel_pushTup Js₁ Js₂ hRL))]
    rw [hPushOrig] at hwp ⊢
    have hUnrollOrig : ∀ xs m', JOrig xs m' →
        wp Γ Q X (denote Val Cont body (pushTup xs vs) (⟨ts0, JOrig⟩ :: ls)) m' := by
      intro xs m' hJO
      have hU := lfp_unroll_single hG hD hWfOrig xs m' hJO
      change wp Γ Q X ((denoteB Val Cont (.cons body .nil) vs
        (pushTup (lfp Γ Q X bodiesOrig) ls)).get .here xs) m' at hU
      rwa [hPushOrig, denoteB_cons_eq] at hU
    exact inlineJump0N_wp hCtxV hCtxL hwf.1 hBodyGrp hUnrollOrig trip k0 rfl hwf.2 hwp


/-! ## Section 3: Call-Closure for `unrollBoundedStep` -/

mutual
private theorem remapTFlat2_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {span i0 i1 : Nat} : (tf : TFlat rs) → (extra : Nat) → {tf' : TFlat rs} →
    remapTFlat2 span i0 i1 extra tf = some tf' →
    callsOkTF allowed exits tf → callsOkTF allowed exits tf'
  | .let_ (ts := ts) op k, extra, _, hr, h => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapTup2 span i0 i1 extra op.args <;> simp [h1] at hr
    cases h2 : remapTFlat2 span i0 i1 (extra + ts.length) k <;> simp [h2] at hr
    subst hr; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact remapTFlat2_callsOk k (extra + ts.length) h2 h
  | .load _ a k, extra, _, hr, h => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapArg2 span i0 i1 extra a <;> simp [h1] at hr
    cases h2 : remapTFlat2 span i0 i1 (extra + 1) k <;> simp [h2] at hr
    subst hr; simp only [PassFlatKit.callsOkTF_load] at h ⊢
    exact remapTFlat2_callsOk k (extra + 1) h2 h
  | .store v a k, extra, _, hr, h => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapArg2 span i0 i1 extra v <;> simp [h1] at hr
    cases h2 : remapArg2 span i0 i1 extra a <;> simp [h2] at hr
    cases h3 : remapTFlat2 span i0 i1 extra k <;> simp [h3] at hr
    subst hr; simp only [PassFlatKit.callsOkTF_store] at h ⊢
    exact remapTFlat2_callsOk k extra h3 h
  | .call _ bs args k, extra, _, hr, h => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapTup2 span i0 i1 extra args <;> simp [h1] at hr
    cases h2 : remapTFlat2 span i0 i1 (extra + bs.length) k <;> simp [h2] at hr
    subst hr; simp only [PassFlatKit.callsOkTF_call] at h ⊢
    exact ⟨h.1, remapTFlat2_callsOk k (extra + bs.length) h2 h.2⟩
  | .jnz c t e, extra, _, hr, h => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapArg2 span i0 i1 extra c <;> simp [h1] at hr
    cases h2 : remapTFlat2 span i0 i1 extra t <;> simp [h2] at hr
    cases h3 : remapTFlat2 span i0 i1 extra e <;> simp [h3] at hr
    subst hr; simp only [PassFlatKit.callsOkTF_jnz] at h ⊢
    exact ⟨remapTFlat2_callsOk t extra h2 h.1, remapTFlat2_callsOk e extra h3 h.2⟩
  | .jump _ _, _, _, hr, _ => by
    dsimp only [remapTFlat2] at hr
    rcases Option.map_eq_some_iff.mp hr with ⟨_, _, rfl⟩; simp
  | .ret _, _, _, hr, _ => by
    dsimp only [remapTFlat2] at hr
    rcases Option.map_eq_some_iff.mp hr with ⟨_, _, rfl⟩; simp
  | .exit _ _, _, _, hr, h => by
    dsimp only [remapTFlat2] at hr
    rcases Option.map_eq_some_iff.mp hr with ⟨_, _, rfl⟩; exact h
  | .hlt, _, _, hr, _ => by dsimp only [remapTFlat2] at hr; cases hr; simp
  | .group bs k, extra, _, hr, h => by
    dsimp only [remapTFlat2] at hr
    cases h1 : remapTBlocks2 span i0 i1 extra bs <;> simp [h1] at hr
    cases h2 : remapTFlat2 span i0 i1 extra k <;> simp [h2] at hr
    subst hr; simp only [PassFlatKit.callsOkTF_group] at h ⊢
    exact ⟨remapTBlocks2_callsOk bs extra h1 h.1, remapTFlat2_callsOk k extra h2 h.2⟩

private theorem remapTBlocks2_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {span i0 i1 : Nat} : {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    (extra : Nat) → {bs' : TBlocks rs sig} → remapTBlocks2 span i0 i1 extra bs = some bs' →
    callsOkBs allowed exits bs → callsOkBs allowed exits bs'
  | _, .nil, _, _, hr, _ => by dsimp only [remapTBlocks2] at hr; cases hr; trivial
  | _, .cons (ts := ts) b bs, extra, _, hr, h => by
    dsimp only [remapTBlocks2] at hr
    cases h1 : remapTFlat2 span i0 i1 (extra + ts.length) b <;> simp [h1] at hr
    cases h2 : remapTBlocks2 span i0 i1 extra bs <;> simp [h2] at hr
    subst hr; simp only [PassFlatKit.callsOkBs_cons] at h ⊢
    exact ⟨remapTFlat2_callsOk b (extra + ts.length) h1 h.1, remapTBlocks2_callsOk bs extra h2 h.2⟩
end

private theorem outlineSpine_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} : (tf : TFlat rs) → (localTys : List Ty) → {doneBlk skel : TFlat rs} →
    outlineSpine localTys tf = some (doneBlk, skel) →
    callsOkTF allowed exits tf →
    callsOkTF allowed exits doneBlk ∧ callsOkTF allowed exits skel
  | .let_ (ts := ts) _ k, localTys, _, _, ho, h => by
    dsimp only [outlineSpine] at ho
    rcases Option.map_eq_some_iff.mp ho with ⟨⟨_, _⟩, hRec, hPair⟩; cases hPair
    simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact outlineSpine_callsOk k (pushTypes ts localTys) hRec h
  | .load t _ k, localTys, _, _, ho, h => by
    dsimp only [outlineSpine] at ho
    rcases Option.map_eq_some_iff.mp ho with ⟨⟨_, _⟩, hRec, hPair⟩; cases hPair
    simp only [PassFlatKit.callsOkTF_load] at h ⊢
    exact outlineSpine_callsOk k (t :: localTys) hRec h
  | .store _ _ k, localTys, _, _, ho, h => by
    dsimp only [outlineSpine] at ho
    rcases Option.map_eq_some_iff.mp ho with ⟨⟨_, _⟩, hRec, hPair⟩; cases hPair
    simp only [PassFlatKit.callsOkTF_store] at h ⊢
    exact outlineSpine_callsOk k localTys hRec h
  | .jnz _ t e, localTys, _, _, ho, h => by
    simp only [PassFlatKit.callsOkTF_jnz] at h
    dsimp only [outlineSpine] at ho
    split at ho
    · split at ho
      · split at ho
        · split at ho
          · split at ho
            · rename_i hr; cases ho
              exact ⟨remapTFlat2_callsOk e 0 hr h.2,
                by simp [callsOk_shiftLabelsTFlat 1 1 t h.1]⟩
            · cases ho
          · cases ho
        · cases ho
      · rcases Option.map_eq_some_iff.mp ho with ⟨⟨_, _⟩, hRec, hPair⟩; cases hPair
        obtain ⟨hd, ht'⟩ := outlineSpine_callsOk t localTys hRec h.1
        exact ⟨hd, by simp [ht', callsOk_shiftLabelsTFlat 1 1 e h.2]⟩
    · split at ho
      · split at ho
        · split at ho
          · split at ho
            · split at ho
              · rename_i hr; cases ho
                exact ⟨remapTFlat2_callsOk t 0 hr h.1,
                  by simp [callsOk_shiftLabelsTFlat 1 1 e h.2]⟩
              · cases ho
            · cases ho
          · cases ho
        · rcases Option.map_eq_some_iff.mp ho with ⟨⟨_, _⟩, hRec, hPair⟩; cases hPair
          obtain ⟨hd, he'⟩ := outlineSpine_callsOk e localTys hRec h.2
          exact ⟨hd, by simp [he', callsOk_shiftLabelsTFlat 1 1 t h.1]⟩
      · cases ho
  | .call _ _ _ _, _, _, _, ho, _ | .jump _ _, _, _, _, ho, _
  | .ret _, _, _, _, ho, _ | .exit _ _, _, _, _, ho, _
  | .hlt, _, _, _, ho, _ | .group _ _, _, _, _, ho, _ => by
    dsimp only [outlineSpine] at ho; cases ho

private theorem inlineJump0N_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (body : TFlat rs) (ts0 : List Ty) (hb : callsOkTF allowed exits body) :
    ∀ (n : Nat) (k : TFlat rs), callsOkTF allowed exits k →
      callsOkTF allowed exits (inlineJump0N body ts0 n k)
  | 0, _, hk => hk
  | n + 1, k, hk => inlineJump0N_callsOk body ts0 hb n _ (inlineJump0_callsOk body ts0 hb 0 k hk)

public theorem unrollBoundedStep_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs ts0 : List Ty} {cfg : ZeroPeelConfig} {cenv : ConstEnv} {body k res : TFlat rs}
    (hb : callsOkTF allowed exits body)
    (hu : unrollBoundedStep cfg cenv ts0 body k = some res) :
    callsOkTF allowed exits res := by
  obtain ⟨initArgs, trip, rfl, hCase⟩ := unrollBoundedStep_eq_some hu
  rcases hCase with ⟨doneBlk, bodySkel, ho, _, rfl⟩ | ⟨_, rfl⟩
  · obtain ⟨hd, hs⟩ := outlineSpine_callsOk body (pushTypes ts0 []) ho hb
    simp only [PassFlatKit.callsOkTF_group, PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil,
      hd, hs, inlineJump0N_callsOk bodySkel ts0 hs trip (.jump (ts := ts0) 0 initArgs)
        (by simp [PassFlatKit.callsOkTF_jump]), and_self]
  · simp only [PassFlatKit.callsOkTF_group, PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil,
      hb, inlineJump0N_callsOk body ts0 hb trip (.jump (ts := ts0) 0 initArgs)
        (by simp [PassFlatKit.callsOkTF_jump]), and_self]


end ZeroPeel
end LeanQbe.T
