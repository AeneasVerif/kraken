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
# Soundness & Well-Formedness of `ZeroPeel.tryPeelSwitchPrefix`

Proves `tryPeelSwitchPrefix_wf`, `tryPeelSwitchPrefix_wp`, and `tryPeelSwitchPrefix_callsOk`
for counted switch-prefix peeling with a shared exit join block.
-/

set_option autoImplicit false

namespace LeanQbe.T
open Std Std.ExtHashMap
namespace ZeroPeel
open PassFlatKit (pushTup_singleton callsOkTF callsOkBs)

/-! ## Section 1: WF Lemmas for `tryPeelSwitchPrefix` -/

private theorem specCmpOp_wf {w lo d : Nat} {G : List Ty} {ts : List Ty} (op : Op K ts)
    (h : checkArgs G op.args = true) : checkArgs G (specCmpOp w lo d op).args = true := by
  rcases op with ⟨code, args⟩
  cases code with
  | cmp o tc m hm =>
    cases tc with
    | bits w' =>
      subst hm; rcases args with ⟨a, b, ⟨⟩⟩
      dsimp only [specCmpOp, specCmpOpBits]
      by_cases hw : (w' == w) = true
      · rw [ite_eq_left hw]
        cases a with
        | var i =>
          cases b with
          | var _ => exact h
          | imm c =>
            dsimp only
            by_cases hi : (i == d) = true
            · rw [ite_eq_left hi]; cases evalCmpIvGe o lo c.toNat true <;> first | rfl | exact h
            · rw [ite_eq_right hi]; exact h
        | imm c =>
          cases b with
          | imm _ => exact h
          | var i =>
            dsimp only
            by_cases hi : (i == d) = true
            · rw [ite_eq_left hi]; cases evalCmpIvGe o lo c.toNat false <;> first | rfl | exact h
            · rw [ite_eq_right hi]; exact h
      · rw [ite_eq_right hw]; exact h
    | bool | float _ | pair _ _ => exact h
  | _ => exact h

mutual
private theorem wfCheck_specIvGeConst (w lo : Nat) {rs : List Ty} :
    (d : Nat) → (tf : TFlat rs) → (G : List Ty) → (D : List (List Ty)) →
    tf.wfCheck G D = true → (specIvGeConst w lo d tf).wfCheck G D = true
  | d, .let_ (ts := ts) op k, G, D, h => by
    dsimp only [specIvGeConst]; rw [wfCheck_let_eq, Bool.and_eq_true] at h ⊢
    exact ⟨specCmpOp_wf op h.1, wfCheck_specIvGeConst w lo (d + ts.length) k _ D h.2⟩
  | d, .roAddr _ k, G, D, h | d, .fnAddr _ k, G, D, h =>
    wfCheck_specIvGeConst w lo (d + 1) k (i64 :: G) D h
  | d, .load t _ k, G, D, h => by
    dsimp only [specIvGeConst]; rw [wfCheck_load_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfCheck_specIvGeConst w lo (d + 1) k (t :: G) D h.2⟩
  | d, .store _ _ k, G, D, h => by
    dsimp only [specIvGeConst]; rw [wfCheck_store_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfCheck_specIvGeConst w lo d k G D h.2⟩
  | d, .call _ bs _ k _, G, D, h => by
    dsimp only [specIvGeConst]; rw [wfCheck_call_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfCheck_specIvGeConst w lo (d + bs.length) k (pushTypes bs G) D h.2⟩
  | d, .callTable _ bs _ _ k, G, D, h => by
    dsimp only [specIvGeConst]; rw [wfCheck_callTable_eq, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfCheck_specIvGeConst w lo (d + bs.length) k (pushTypes bs G) D h.2⟩
  | d, .callInd _ bs _ k, G, D, h => by
    dsimp only [specIvGeConst]; rw [wfCheck_callInd_eq, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfCheck_specIvGeConst w lo (d + bs.length) k (pushTypes bs G) D h.2⟩
  | d, .stackalloc _ _ ts b k, G, D, h => by
    dsimp only [specIvGeConst]; rw [wfCheck_stackalloc_eq, Bool.and_eq_true] at h ⊢
    exact ⟨wfCheck_specIvGeConst w lo (d + 1) b (i64 :: G) [ts] h.1,
      wfCheck_specIvGeConst w lo (d + ts.length) k (pushTypes ts G) D h.2⟩
  | d, .jnz _ t e, G, D, h => by
    dsimp only [specIvGeConst]; rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, wfCheck_specIvGeConst w lo d t G D h.1.2⟩,
      wfCheck_specIvGeConst w lo d e G D h.2⟩
  | _, .jump _ _, _, _, h | _, .ret _, _, _, h | _, .exit _ _, _, _, h | _, .hlt, _, _, h => h
  | d, .group bs k, G, D, h => by
    dsimp only [specIvGeConst]; rw [wfCheck_group_eq, Bool.and_eq_true] at h ⊢
    exact ⟨wfCheckB_specIvGeConstB w lo d bs G _ h.1, wfCheck_specIvGeConst w lo d k G _ h.2⟩

private theorem wfCheckB_specIvGeConstB (w lo : Nat) {rs : List Ty} :
    (d : Nat) → {sig : List (List Ty)} → (bs : TBlocks rs sig) → (G : List Ty) →
    (D : List (List Ty)) → bs.wfCheck G D = true →
    (specIvGeConstB w lo d bs).wfCheck G D = true
  | _, _, .nil, _, _, h => h
  | d, _, .cons (ts := ts) b bs, G, D, h => by
    dsimp only [specIvGeConstB]; rw [wfCheckB_cons_eq, Bool.and_eq_true] at h ⊢
    exact ⟨wfCheck_specIvGeConst w lo (d + ts.length) b (pushTypes ts G) D h.1,
      wfCheckB_specIvGeConstB w lo d bs G D h.2⟩
end

private theorem wfCheck_checkJoinEntry0_ins {rs : List Ty} {GOuter : List Ty} {is32 : Bool} :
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
    have hRec := wfCheck_checkJoinEntry0_ins k (GLocal := pushTypes ts GLocal) (DMid := DMid)
      (DPost := DPost) h1 hc.2 (by rw [← pushTypes_append]; exact hwf.2)
    rw [← pushTypes_append] at hRec; exact ⟨hwf.1, hRec⟩
  | .load t _ k, GLocal, _, DPre, DMid, DPost, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc; rw [wfCheck_load_eq, Bool.and_eq_true] at hwf ⊢
    have hRec := wfCheck_checkJoinEntry0_ins k (GLocal := t :: GLocal) (DMid := DMid)
      (DPost := DPost) h1 hc (by rw [List.cons_append]; exact hwf.2)
    rw [List.cons_append] at hRec; exact ⟨hwf.1, hRec⟩
  | .store _ _ k, _, _, _, _, _, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc; rw [wfCheck_store_eq, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, wfCheck_checkJoinEntry0_ins k h1 hc hwf.2⟩
  | .jnz _ t e, _, _, _, _, _, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨hwf.1.1, wfCheck_checkJoinEntry0_ins t h1 hc.1 hwf.1.2⟩,
      wfCheck_checkJoinEntry0_ins e h1 hc.2 hwf.2⟩
  | .jump j _, _, _, DPre, DMid, DPost, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc
    by_cases hj0 : j == 0
    · rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf ⊢
      have hEq0 : j = 0 := beq_iff_eq.mp hj0; subst hEq0
      rcases DPre with _ | ⟨_, _⟩; · cases h1
      rw [List.cons_append, listGet?_cons_zero_eq] at hwf ⊢; exact hwf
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
  | .roAddr _ _, _, _, _, _, _, _, hc, _ | .fnAddr _ _, _, _, _, _, _, _, hc, _
  | .call _ _ _ _ _, _, _, _, _, _, _, hc, _ | .callTable _ _ _ _ _, _, _, _, _, _, _, hc, _
  | .callInd _ _ _ _, _, _, _, _, _, _, hc, _
  | .stackalloc _ _ _ _ _, _, _, _, _, _, _, hc, _ | .ret _, _, _, _, _, _, _, hc, _
  | .exit _ _, _, _, _, _, _, _, hc, _ | .hlt, _, _, _, _, _, _, hc, _
  | .group _ _, _, _, _, _, _, _, hc, _ => by dsimp only [checkJoinEntry0] at hc; cases hc

private theorem wfCheck_checkTrueArmCounted_ins {rs : List Ty} {GOuter : List Ty} {is32 : Bool} :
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
    have hRec := wfCheck_checkTrueArmCounted_ins k (GLocal := pushTypes ts GLocal) (DMid := DMid)
      (DPost := DPost) hc.2 (by rw [← pushTypes_append]; exact hwf.2)
    rw [← pushTypes_append] at hRec; exact ⟨hwf.1, hRec⟩
  | .load t _ k, GLocal, _, DPre, DMid, DPost, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc; rw [wfCheck_load_eq, Bool.and_eq_true] at hwf ⊢
    have hRec := wfCheck_checkTrueArmCounted_ins k (GLocal := t :: GLocal) (DMid := DMid)
      (DPost := DPost) hc (by rw [List.cons_append]; exact hwf.2)
    rw [List.cons_append] at hRec; exact ⟨hwf.1, hRec⟩
  | .store _ _ k, _, _, _, _, _, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc; rw [wfCheck_store_eq, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, wfCheck_checkTrueArmCounted_ins k hc hwf.2⟩
  | .jnz _ t e, _, _, _, _, _, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨hwf.1.1, wfCheck_checkTrueArmCounted_ins t hc.1 hwf.1.2⟩,
      wfCheck_checkTrueArmCounted_ins e hc.2 hwf.2⟩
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
    change (zpJumps 0 b1 == 0 &&
      checkTrueArmCounted is32 (env ++ (ts1.map fun _ => .other).toArray) (DPre.length + 1) b1 &&
      checkJoinEntry0 is32 env (DPre.length + 1) k) = true at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true]
      at hwf ⊢
    have hb := wfCheck_checkTrueArmCounted_ins b1 (GLocal := pushTypes ts1 GLocal)
      (DPre := ts1 :: DPre) (DMid := DMid) (DPost := DPost) hc.1.2
      (by rw [← pushTypes_append]; exact hwf.1)
    have hk := wfCheck_checkJoinEntry0_ins k (GLocal := GLocal) (DPre := ts1 :: DPre) (DMid := DMid)
      (DPost := DPost) (Nat.succ_pos _) hc.2 (by dsimp only [pushTypes] at hwf; exact hwf.2)
    rw [← pushTypes_append] at hb; exact ⟨hb, hk⟩
  | .group .nil _, _, _, _, _, _, hc, _ | .group (.cons _ (.cons _ _)) _, _, _, _, _, _, hc, _
  | .roAddr _ _, _, _, _, _, _, hc, _ | .fnAddr _ _, _, _, _, _, _, hc, _
  | .call _ _ _ _ _, _, _, _, _, _, hc, _ | .callTable _ _ _ _ _, _, _, _, _, _, hc, _
  | .callInd _ _ _ _, _, _, _, _, _, hc, _
  | .stackalloc _ _ _ _ _, _, _, _, _, _, hc, _ | .ret _, _, _, _, _, _, hc, _
  | .exit _ _, _, _, _, _, _, hc, _ | .hlt, _, _, _, _, _, hc, _ => by
    change false = true at hc; cases hc

mutual
private theorem wfCheck_inlineJumpTarget_loc {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    {GOuter : List Ty} {DOuter : List (List Ty)}
    (hNext : nextBody.wfCheck (ivTy :: GOuter) ([ivTy] :: DOuter) = true) :
    (tf : TFlat rs) → (GLocal : List Ty) → (DPre : List (List Ty)) →
    tf.wfCheck (GLocal ++ ivTy :: GOuter) (DPre ++ [ivTy] :: DOuter) = true →
    (inlineJumpTarget nextBody ivTy DPre.length GLocal.length tf).wfCheck
      (GLocal ++ ivTy :: GOuter) (DPre ++ [ivTy] :: DOuter) = true
  | .let_ (ts := ts) _ k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_let_eq, Bool.and_eq_true] at h ⊢
    have hk := wfCheck_inlineJumpTarget_loc nextBody ivTy hNext k (pushTypes ts GLocal) DPre
      (by rw [← pushTypes_append]; exact h.2)
    rw [← pushTypes_append, pushTypes_length] at hk; exact ⟨h.1, hk⟩
  | .roAddr _ k, GLocal, DPre, h | .fnAddr _ k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget, TFlat.wfCheck] at h ⊢
    have hk := wfCheck_inlineJumpTarget_loc nextBody ivTy hNext k (i64 :: GLocal) DPre h
    rwa [List.length_cons] at hk
  | .load t _ k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_load_eq, Bool.and_eq_true] at h ⊢
    have hk := wfCheck_inlineJumpTarget_loc nextBody ivTy hNext k (t :: GLocal) DPre h.2
    rw [List.length_cons] at hk; exact ⟨h.1, hk⟩
  | .store _ _ k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_store_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfCheck_inlineJumpTarget_loc nextBody ivTy hNext k GLocal DPre h.2⟩
  | .call _ bs _ k _, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_call_eq, Bool.and_eq_true] at h ⊢
    have hk := wfCheck_inlineJumpTarget_loc nextBody ivTy hNext k (pushTypes bs GLocal) DPre
      (by rw [← pushTypes_append]; exact h.2)
    rw [← pushTypes_append, pushTypes_length] at hk; exact ⟨h.1, hk⟩
  | .callTable _ bs _ _ k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]
    rw [wfCheck_callTable_eq, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    have hk := wfCheck_inlineJumpTarget_loc nextBody ivTy hNext k (pushTypes bs GLocal) DPre
      (by rw [← pushTypes_append]; exact h.2)
    rw [← pushTypes_append, pushTypes_length] at hk; exact ⟨h.1, hk⟩
  | .callInd _ bs _ k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]
    rw [wfCheck_callInd_eq, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    have hk := wfCheck_inlineJumpTarget_loc nextBody ivTy hNext k (pushTypes bs GLocal) DPre
      (by rw [← pushTypes_append]; exact h.2)
    rw [← pushTypes_append, pushTypes_length] at hk; exact ⟨h.1, hk⟩
  | .stackalloc _ _ ts _ k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]
    rw [wfCheck_stackalloc_eq, Bool.and_eq_true] at h ⊢
    have hk := wfCheck_inlineJumpTarget_loc nextBody ivTy hNext k (pushTypes ts GLocal) DPre
      (by rw [← pushTypes_append]; exact h.2)
    rw [← pushTypes_append, pushTypes_length] at hk; exact ⟨h.1, hk⟩
  | .jnz _ t e, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, wfCheck_inlineJumpTarget_loc nextBody ivTy hNext t GLocal DPre h.1.2⟩,
      wfCheck_inlineJumpTarget_loc nextBody ivTy hNext e GLocal DPre h.2⟩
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
    have hb := wfCheckB_inlineJumpTargetB_loc nextBody ivTy hNext bs GLocal (pushTypes sig DPre)
      (by rw [← pushTypes_append]; exact h.1)
    have hk := wfCheck_inlineJumpTarget_loc nextBody ivTy hNext k GLocal (pushTypes sig DPre)
      (by rw [← pushTypes_append]; exact h.2)
    rw [pushTypes_length, ← pushTypes_append] at hb hk; exact ⟨hb, hk⟩

private theorem wfCheckB_inlineJumpTargetB_loc {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    {GOuter : List Ty} {DOuter : List (List Ty)}
    (hNext : nextBody.wfCheck (ivTy :: GOuter) ([ivTy] :: DOuter) = true) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → (GLocal : List Ty) → (DPre : List (List Ty)) →
    bs.wfCheck (GLocal ++ ivTy :: GOuter) (DPre ++ [ivTy] :: DOuter) = true →
    (inlineJumpTargetB nextBody ivTy DPre.length GLocal.length bs).wfCheck
      (GLocal ++ ivTy :: GOuter) (DPre ++ [ivTy] :: DOuter) = true
  | _, .nil, _, _, _ => rfl
  | _, .cons (ts := ts) b bs, GLocal, DPre, h => by
    dsimp only [inlineJumpTargetB]; rw [wfCheckB_cons_eq, Bool.and_eq_true] at h ⊢
    have hb := wfCheck_inlineJumpTarget_loc nextBody ivTy hNext b (pushTypes ts GLocal) DPre
      (by rw [← pushTypes_append]; exact h.1)
    rw [pushTypes_length, ← pushTypes_append] at hb
    exact ⟨hb, wfCheckB_inlineJumpTargetB_loc nextBody ivTy hNext bs GLocal DPre h.2⟩
end

private theorem wfCheck_replaceJnzFalseWithExit {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {is32 : Bool} {fb : FillBound} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array SymExt} →
    matchCountedBody is32 env tf = some fb →
    tf.wfCheck (GLocal ++ (if is32 then i32 else i64) :: GOuter)
      ([if is32 then i32 else i64] :: DOuter) = true →
    (replaceJnzFalseWithExit (if is32 then i32 else i64) 1 GLocal.length tf).wfCheck
      (GLocal ++ (if is32 then i32 else i64) :: GOuter)
      ([if is32 then i32 else i64] :: [if is32 then i32 else i64] :: DOuter) = true
  | .let_ (ts := ts) op k, GLocal, env, hm, hwf => by
    dsimp only [matchCountedBody] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      dsimp only [replaceJnzFalseWithExit]; rw [wfCheck_let_eq, Bool.and_eq_true] at hwf ⊢
      have hk := wfCheck_replaceJnzFalseWithExit k (GLocal := pushTypes ts GLocal) hm
        (by rw [← pushTypes_append]; exact hwf.2)
      rw [← pushTypes_append, pushTypes_length] at hk; exact ⟨hwf.1, hk⟩
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz c t _, GLocal, env, hm, hwf => by
    dsimp only [matchCountedBody] at hm
    by_cases hc : (countJumpTarget 0 t == 1 && checkTrueArmCounted is32 env 0 t) = true
    · rw [Bool.and_eq_true] at hc
      dsimp only [replaceJnzFalseWithExit]
      rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf ⊢
      refine ⟨⟨hwf.1.1, wfCheck_checkTrueArmCounted_ins t (DPre := [])
        (DMid := [[if is32 then i32 else i64]]) (DPost := DOuter) hc.2 hwf.1.2⟩, ?_⟩
      rw [wfCheck_jump_eq, listGet?_cons_succ_eq, listGet?_cons_zero_eq]; dsimp only
      rw [Bool.and_eq_true]
      refine ⟨by cases listTyDecEq [if is32 then i32 else i64] [if is32 then i32 else i64] with
        | isTrue _ => rfl | isFalse h => exact absurd rfl h, ?_⟩
      dsimp only [checkArgs, checkArg]; rw [Bool.and_true]
      rw [listGet?_append_drop GLocal _ GLocal.length (Nat.le_refl _), Nat.sub_self,
        listGet?_cons_zero_eq]; dsimp only
      cases tyDecEq (if is32 then i32 else i64) (if is32 then i32 else i64) with
      | isTrue _ => rfl | isFalse h => exact absurd rfl h
    · rw [ite_eq_right hc] at hm; cases hm
  | .roAddr _ _, _, _, hm, _ | .fnAddr _ _, _, _, hm, _
  | .load _ _ _, _, _, hm, _ | .store _ _ _, _, _, hm, _ | .call _ _ _ _ _, _, _, hm, _
  | .callInd _ _ _ _, _, _, hm, _
  | .jump _ _, _, _, hm, _ | .ret _, _, _, hm, _ | .exit _ _, _, _, hm, _
  | .hlt, _, _, hm, _ | .group _ _, _, _, hm, _ => by dsimp only [matchCountedBody] at hm; cases hm

private theorem wfCheck_mkPeelPrefixChain {rs : List Ty} (bodyExit : TFlat rs) (ivTy : Ty)
    {GOuter : List Ty} {DOuter : List (List Ty)}
    (hBody : bodyExit.wfCheck (ivTy :: GOuter) ([ivTy] :: DOuter) = true) :
    ∀ k : Nat, (mkPeelPrefixChain bodyExit ivTy k).wfCheck
      (ivTy :: GOuter) ([ivTy] :: DOuter) = true
  | 0 => by
    dsimp only [mkPeelPrefixChain]
    rw [wfCheck_jump_eq, listGet?_cons_zero_eq]; dsimp only [checkArgs, checkArg, listGet?]
    cases listTyDecEq [ivTy] [ivTy] with
    | isFalse h => exact absurd rfl h
    | isTrue _ =>
      cases tyDecEq ivTy ivTy with
      | isFalse h => exact absurd rfl h
      | isTrue _ => rfl
  | k + 1 =>
    wfCheck_inlineJumpTarget_loc (mkPeelPrefixChain bodyExit ivTy k) ivTy
      (wfCheck_mkPeelPrefixChain bodyExit ivTy hBody k) bodyExit [] [] hBody

private theorem tryPeelSwitchPrefix_eq_some {cfg : ZeroPeelConfig} {constEnv : ConstEnv}
    {rs ts0 : List Ty} {body k res : TFlat rs}
    (hp : tryPeelSwitchPrefix cfg constEnv ts0 body k = some res) :
    zpJumps 0 (stripJnzFalse body) = 0 ∧
    ((∃ (initArg bnd : Arg K i32) (initVal : BitVec 32) (maxLo peelK : Nat),
        ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 (initArg, ()) ∧
        matchCountedBody true #[] body = some (.b32 true bnd) ∧
        resolveConstVal constEnv initArg = some initVal ∧
        2 ≤ peelK ∧ maxLo = initVal.toNat + peelK ∧ initVal.toNat + peelK < 2 ^ 32 ∧
        let bodyExit := replaceJnzFalseWithExit i32 1 0 body
        res = .group (sig := [[i32]]) (.cons (stripJnzFalse body) .nil)
          (.group (sig := [[i32]]) (.cons (specIvGeConst 32 maxLo 0 bodyExit) .nil)
            (letBindTup (ts := [i32]) (.imm initVal, ()) 0
              (mkPeelPrefixChain bodyExit i32 peelK)))) ∨
     (∃ (initArg bnd : Arg K i64) (initVal : BitVec 64) (maxLo peelK : Nat),
        ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ()) ∧
        matchCountedBody false #[] body = some (.b64 true bnd) ∧
        resolveConstVal constEnv initArg = some initVal ∧
        2 ≤ peelK ∧ maxLo = initVal.toNat + peelK ∧ initVal.toNat + peelK < 2 ^ 64 ∧
        let bodyExit := replaceJnzFalseWithExit i64 1 0 body
        res = .group (sig := [[i64]]) (.cons (stripJnzFalse body) .nil)
          (.group (sig := [[i64]]) (.cons (specIvGeConst 64 maxLo 0 bodyExit) .nil)
            (letBindTup (ts := [i64]) (.imm initVal, ()) 0
              (mkPeelPrefixChain bodyExit i64 peelK))))) := by
  dsimp only [tryPeelSwitchPrefix] at hp
  by_cases hCfg : (cfg.peelBudget == 0 || cfg.switchPeelMax < 2) = true
  · rw [ite_eq_left hCfg] at hp; cases hp
  · rw [ite_eq_right hCfg] at hp
    by_cases hBad : (zpLoops (stripJnzTrue body) > 0 || zpJnz (stripJnzTrue body) < 2 ||
        zpSize (stripJnzTrue body) > 64 || zpJumps 0 (stripJnzFalse body) > 0) = true
    · rw [ite_eq_left hBad] at hp; cases hp
    · rw [ite_eq_right hBad] at hp
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hBad
      refine ⟨by omega, ?_⟩
      have unpArm : ∀ (w : Nat) (initArg : Arg K (.bits w)),
          tryPeelSwitchPrefixArm cfg constEnv w initArg body = some res →
          ∃ (initVal : BitVec w) (maxLo peelK : Nat),
            resolveConstVal constEnv initArg = some initVal ∧
            2 ≤ peelK ∧ maxLo = initVal.toNat + peelK ∧ initVal.toNat + peelK < 2 ^ w ∧
            let bodyExit := replaceJnzFalseWithExit (.bits w) 1 0 body
            res = .group (sig := [[.bits w]]) (.cons (stripJnzFalse body) .nil)
              (.group (sig := [[.bits w]]) (.cons (specIvGeConst w maxLo 0 bodyExit) .nil)
                (letBindTup (ts := [.bits w]) (.imm initVal, ()) 0
                  (mkPeelPrefixChain bodyExit (.bits w) peelK))) := by
        intro w initArg ha; dsimp only [tryPeelSwitchPrefixArm] at ha
        cases hr : resolveConstVal constEnv initArg with
        | none =>
          rw [hr] at ha; cases getJnzTrueWithDepth 0 body with
          | none => cases ha | some p => rcases p with ⟨_, _⟩; cases ha
        | some initVal =>
          rw [hr] at ha
          cases hg : getJnzTrueWithDepth 0 body with
          | none => rw [hg] at ha; cases ha
          | some p =>
            rcases p with ⟨dHdr, tArm⟩
            rw [hg] at ha; dsimp only at ha
            cases hs : scanIvCmp w initVal.toNat cfg.switchPeelMax dHdr tArm with
            | mk hits maxLo =>
              rw [hs] at ha; dsimp only at ha
              by_cases hCond : (hits ≥ 2 && 2 ≤ maxLo - initVal.toNat &&
                  maxLo - initVal.toNat ≤ cfg.switchPeelMax &&
                  initVal.toNat + (maxLo - initVal.toNat) < 2 ^ w &&
                  (maxLo - initVal.toNat) * zpSize (stripJnzTrue body) ≤ 320) = true
              · rw [ite_eq_left hCond] at ha; injection ha with ha
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
                exact ⟨initVal, maxLo, maxLo - initVal.toNat,
                  rfl, hCond.1.1.1.2, by omega, hCond.1.2, ha.symm⟩
              · rw [ite_eq_right hCond] at ha; cases ha
      have hp0 := singleJump0_elim hp; clear hp
      rcases hp0 with ⟨initArg, rfl, rfl, hp⟩ | ⟨initArg, rfl, rfl, hp⟩
      · cases hm : matchCountedBody true #[] body with
        | none => rw [hm] at hp; cases hp
        | some fb =>
          rw [hm] at hp
          cases fb with
          | b64 _ _ => cases hp
          | b32 isLt bnd =>
            cases isLt
            · cases hp
            · obtain ⟨iv, ml, pk, hrv, h2, hml, hlt, hEq⟩ := unpArm 32 initArg hp
              exact Or.inl ⟨initArg, bnd, iv, ml, pk, rfl, rfl, rfl, hrv, h2, hml, hlt, hEq⟩
      · cases hm : matchCountedBody false #[] body with
        | none => rw [hm] at hp; cases hp
        | some fb =>
          rw [hm] at hp
          cases fb with
          | b32 _ _ => cases hp
          | b64 isLt bnd =>
            cases isLt
            · cases hp
            · obtain ⟨iv, ml, pk, hrv, h2, hml, hlt, hEq⟩ := unpArm 64 initArg hp
              exact Or.inr ⟨initArg, bnd, iv, ml, pk, rfl, rfl, rfl, hrv, h2, hml, hlt, hEq⟩

public theorem tryPeelSwitchPrefix_wf {cfg : ZeroPeelConfig} {constEnv : ConstEnv}
    {rs ts0 : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hp : tryPeelSwitchPrefix cfg constEnv ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  obtain ⟨_, hCase⟩ := tryPeelSwitchPrefix_eq_some hp
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  rcases hCase with ⟨_, bnd, initVal, maxLo, peelK, rfl, rfl, hm, _, _, _, _, rfl⟩ |
      ⟨_, bnd, initVal, maxLo, peelK, rfl, rfl, hm, _, _, _, _, rfl⟩
  · have hExit : (stripJnzFalse body).wfCheck (i32 :: GOuter) ([i32] :: DOuter) = true :=
      wfCheck_stripJnzFalse body _ _ hwf.1
    have hBE : (replaceJnzFalseWithExit i32 1 0 body).wfCheck (i32 :: GOuter)
        ([i32] :: [i32] :: DOuter) = true :=
      wfCheck_replaceJnzFalseWithExit (is32 := true) body (GLocal := []) hm hwf.1
    have hTail : (specIvGeConst 32 maxLo 0 (replaceJnzFalseWithExit i32 1 0 body)).wfCheck
        (i32 :: GOuter) ([i32] :: [i32] :: DOuter) = true :=
      wfCheck_specIvGeConst 32 maxLo 0 _ _ _ hBE
    have hChain := wfCheck_mkPeelPrefixChain _ i32 hBE peelK
    rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true,
      wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true]
    exact ⟨hExit, hTail,
      wfCheck_letBindTup (D := [i32] :: [i32] :: DOuter) (ts := [i32]) (.imm initVal, ()) []
        GOuter _ rfl hChain⟩
  · have hExit : (stripJnzFalse body).wfCheck (i64 :: GOuter) ([i64] :: DOuter) = true :=
      wfCheck_stripJnzFalse body _ _ hwf.1
    have hBE : (replaceJnzFalseWithExit i64 1 0 body).wfCheck (i64 :: GOuter)
        ([i64] :: [i64] :: DOuter) = true :=
      wfCheck_replaceJnzFalseWithExit (is32 := false) body (GLocal := []) hm hwf.1
    have hTail : (specIvGeConst 64 maxLo 0 (replaceJnzFalseWithExit i64 1 0 body)).wfCheck
        (i64 :: GOuter) ([i64] :: [i64] :: DOuter) = true :=
      wfCheck_specIvGeConst 64 maxLo 0 _ _ _ hBE
    have hChain := wfCheck_mkPeelPrefixChain _ i64 hBE peelK
    rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true,
      wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true]
    exact ⟨hExit, hTail,
      wfCheck_letBindTup (D := [i64] :: [i64] :: DOuter) (ts := [i64]) (.imm initVal, ()) []
        GOuter _ rfl hChain⟩


/-! ## Section 2: WP Soundness for `tryPeelSwitchPrefix` -/

private theorem lookupV_pushTup_add {V : Ty → Type} :
    {ts : List Ty} → (xs : Tup V ts) → (vs : List ((t : Ty) × V t)) →
    (u : Ty) → (d : Nat) → lookupV (pushTup xs vs) u (d + ts.length) = lookupV vs u d
  | [], (), _, _, _ => rfl
  | _ :: ts, (x, xs), vs, u, d => by
    rw [pushTup_cons_eq, List.length_cons, show d + (ts.length + 1) = (d + 1) + ts.length by omega]
    exact lookupV_pushTup_add xs (⟨_, x⟩ :: vs) u (d + 1)

private theorem evalCmpIvGe_correct {w : Nat} (o : CmpOp) (lo : Nat) (iv c : BitVec w)
    (ivOnLeft : Bool) (hLo : lo ≤ iv.toNat) {bv : Bool}
    (he : evalCmpIvGe o lo c.toNat ivOnLeft = some bv) :
    (if ivOnLeft then o.evalBits iv c else o.evalBits c iv) = bv := by
  cases o <;> cases ivOnLeft <;> dsimp only [evalCmpIvGe, CmpOp.evalBits] at he ⊢ <;>
    try (cases he; done)
  all_goals
    split at he
    · cases he; simp only [Bool.false_eq_true, ↓reduceIte]
      first
      | exact decide_eq_false (fun h => by have := congrArg BitVec.toNat h; omega)
      | exact decide_eq_true (fun h => by have := congrArg BitVec.toNat h; omega)
      | (unfold BitVec.ult; exact decide_eq_false (by omega))
      | (unfold BitVec.ule; exact decide_eq_false (by omega))
      | (unfold BitVec.ult; exact decide_eq_true (by omega))
      | (unfold BitVec.ule; exact decide_eq_true (by omega))
    · cases he

private theorem specCmpOp_wp {w lo d : Nat} {vs : List ((t : Ty) × Val t)} {iv : BitVec w}
    (hIv : lookupV vs (.bits w) d = some iv) (hLo : lo ≤ iv.toNat)
    {ts : List Ty} (op : Op K ts) {valArgs : Tup (Arg Val) op.sig}
    (hda : denoteArgs vs op.args = some valArgs) :
    ∃ valArgs' : Tup (Arg Val) (specCmpOp w lo d op).sig,
      denoteArgs vs (specCmpOp w lo d op).args = some valArgs' ∧
      ∀ P : Tup Val ts → Prop,
        Op.wp ⟨op.code, valArgs⟩ P → Op.wp ⟨(specCmpOp w lo d op).code, valArgs'⟩ P := by
  rcases op with ⟨code, args⟩; dsimp only at valArgs hda
  cases code with
  | cmp o tc m hm =>
    cases tc with
    | bool | float _ | pair _ _ => exact ⟨valArgs, hda, fun _ h => h⟩
    | bits w' =>
      subst hm; rcases args with ⟨a, b, ⟨⟩⟩; rcases valArgs with ⟨va, vb, ⟨⟩⟩
      dsimp only [specCmpOp, specCmpOpBits]
      by_cases hw : (w' == w) = true
      · have hwEq : w' = w := beq_iff_eq.mp hw; subst hwEq
        rw [ite_eq_left hw]
        obtain ⟨hdA, hdB⟩ := denoteArgs_pair_some hda
        cases a with
        | var i =>
          cases b with
          | var _ => exact ⟨(va, vb, ()), hda, fun _ h => h⟩
          | imm c =>
            dsimp only
            by_cases hi : (i == d) = true
            · have hiEq : i = d := beq_iff_eq.mp hi; subst hiEq
              rw [ite_eq_left hi]
              cases he : evalCmpIvGe o lo c.toNat true with
              | none => exact ⟨(va, vb, ()), hda, fun _ h => h⟩
              | some bv =>
                refine ⟨(.imm bv, ()), rfl, fun P hP => ?_⟩
                dsimp only [denoteArg] at hdA hdB
                rw [hIv] at hdA; cases hdA; cases hdB
                dsimp only [Op.wp] at hP ⊢
                rw [OpCode.wp_cmp _ _ rfl] at hP; rw [OpCode.wp_copy]
                have hEval := evalCmpIvGe_correct o lo iv c true hLo he
                simp only [↓reduceIte] at hEval
                dsimp only [liftCmp, vals, Arg.val, Ty.hasFloat] at hP ⊢
                rwa [hEval] at hP
            · rw [ite_eq_right hi]; exact ⟨(va, vb, ()), hda, fun _ h => h⟩
        | imm c =>
          cases b with
          | imm _ => exact ⟨(va, vb, ()), hda, fun _ h => h⟩
          | var i =>
            dsimp only
            by_cases hi : (i == d) = true
            · have hiEq : i = d := beq_iff_eq.mp hi; subst hiEq
              rw [ite_eq_left hi]
              cases he : evalCmpIvGe o lo c.toNat false with
              | none => exact ⟨(va, vb, ()), hda, fun _ h => h⟩
              | some bv =>
                refine ⟨(.imm bv, ()), rfl, fun P hP => ?_⟩
                dsimp only [denoteArg] at hdA hdB
                rw [hIv] at hdB; cases hdA; cases hdB
                dsimp only [Op.wp] at hP ⊢
                rw [OpCode.wp_cmp _ _ rfl] at hP; rw [OpCode.wp_copy]
                have hEval := evalCmpIvGe_correct o lo iv c false hLo he
                simp only [Bool.false_eq_true, ↓reduceIte] at hEval
                dsimp only [liftCmp, vals, Arg.val, Ty.hasFloat] at hP ⊢
                rwa [hEval] at hP
            · rw [ite_eq_right hi]; exact ⟨(va, vb, ()), hda, fun _ h => h⟩
      · rw [ite_eq_right hw]; exact ⟨(va, vb, ()), hda, fun _ h => h⟩
  | _ => exact ⟨valArgs, hda, fun _ h => h⟩

mutual
private theorem specIvGeConst_wp {Γ : Env} {rs : List Ty}
    (w lo : Nat) {iv : BitVec w} (hLo : lo ≤ iv.toNat) :
    (tf : TFlat rs) → (d : Nat) → (vs : List ((t : Ty) × Val t)) →
    (ls₁ ls₂ : List ((ts : List Ty) × Cont ts)) →
    lookupV vs (.bits w) d = some iv → LabelLe ls₁ ls₂ →
    ∀ (Q : Post rs) (X : XPost) (m : Mem 64),
    wp Γ Q X (denote Val Cont tf vs ls₁) m →
    wp Γ Q X (denote Val Cont (specIvGeConst w lo d tf) vs ls₂) m
  | .let_ (ts := ts) op k, d, vs, ls₁, ls₂, hIv, hLs => by
    intro Q X m hwp
    dsimp only [specIvGeConst]; rw [denote_let_eq] at hwp ⊢
    cases hda : denoteArgs vs op.args with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some valArgs =>
      rw [hda] at hwp; dsimp only at hwp; rw [wp_let] at hwp
      obtain ⟨valArgs', hda', hOp⟩ := specCmpOp_wp hIv hLo op hda
      rw [hda']; dsimp only; rw [wp_let]
      exact hOp _ (Op.wp_mono (fun r hr =>
        specIvGeConst_wp w lo hLo k (d + ts.length) (pushTup r vs) ls₁ ls₂
          (by rw [lookupV_pushTup_add]; exact hIv) hLs Q X m hr) hwp)
  | .roAddr _ _, _, _, _, _, _, _ | .fnAddr _ _, _, _, _, _, _, _ => fun _ _ _ hwp => False.elim hwp
  | .load t a k, d, vs, ls₁, ls₂, hIv, hLs => by
    intro Q X m hwp
    dsimp only [specIvGeConst]; rw [denote_load_eq] at hwp ⊢
    cases hda : denoteArg vs a with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_load] at hwp ⊢
      obtain ⟨v, hv, hk⟩ := hwp
      exact ⟨v, hv, specIvGeConst_wp w lo hLo k (d + 1) (⟨t, v⟩ :: vs) ls₁ ls₂ hIv hLs Q X m hk⟩
  | .store v a k, d, vs, ls₁, ls₂, hIv, hLs => by
    intro Q X m hwp
    dsimp only [specIvGeConst]; rw [denote_store_eq] at hwp ⊢
    cases hdv : denoteArg vs v with
    | none => rw [hdv] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      cases hda : denoteArg vs a with
      | none => rw [hdv, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some _ =>
        rw [hdv, hda] at hwp; dsimp only at hwp ⊢; rw [wp_store] at hwp ⊢
        exact ⟨hwp.1, specIvGeConst_wp w lo hLo k d vs ls₁ ls₂ hIv hLs Q X _ hwp.2⟩
  | .call f bs args k _, d, vs, ls₁, ls₂, hIv, hLs => by
    intro Q X m hwp
    dsimp only [specIvGeConst]; rw [denote_call_eq] at hwp ⊢
    cases hda : denoteArgs vs args with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_call_eq] at hwp ⊢
      obtain ⟨P, E, hPre, hPost, hEx⟩ := hwp
      exact ⟨P, E, hPre, fun r m' hp => specIvGeConst_wp w lo hLo k (d + bs.length)
        (pushTup r vs) ls₁ ls₂ (by rw [lookupV_pushTup_add]; exact hIv) hLs Q X m' (hPost r m' hp),
        hEx⟩
  | .callTable tbl bs idx args k, d, vs, ls₁, ls₂, hIv, hLs => by
    intro Q X m hwp
    dsimp only [specIvGeConst]; rw [denote_callTable_eq] at hwp ⊢
    cases hdi : denoteArg vs idx with
    | none => rw [hdi] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      cases hda : denoteArgs vs args with
      | none => rw [hdi, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some _ =>
        rw [hdi, hda] at hwp; dsimp only [wp] at hwp ⊢
        obtain ⟨f, hf, P, E, hPre, hPost, hEx⟩ := hwp
        exact ⟨f, hf, P, E, hPre, fun r m' hp => specIvGeConst_wp w lo hLo k (d + bs.length)
          (pushTup r vs) ls₁ ls₂ (by rw [lookupV_pushTup_add]; exact hIv) hLs Q X m'
          (hPost r m' hp), hEx⟩
  | .callInd fn _ args _, _, vs, _, _, _, _ => by
    intro _ _ _ hwp; rw [denote_callInd_eq] at hwp
    cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
      simp only [hf, ha] at hwp <;> exact False.elim hwp
  | .stackalloc size align ts b k, d, vs, ls₁, ls₂, hIv, hLs => by
    intro Q X m hwp
    dsimp only [specIvGeConst]; rw [denote_stackalloc_eq] at hwp ⊢
    dsimp only [wp] at hwp ⊢
    refine ⟨hwp.1, fun p bs hal hlen m_all hsep done hd₂ => ?_⟩
    have hd₁ : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wp Γ Q X (denote Val Cont k (pushTup res vs) ls₁) m') → done res m_out :=
      fun res m_out ⟨m', hm', hk⟩ =>
        hd₂ res m_out ⟨m', hm',
          specIvGeConst_wp w lo hLo k (d + ts.length) (pushTup res vs) ls₁ ls₂
            (by rw [lookupV_pushTup_add]; exact hIv) hLs Q X m' hk⟩
    exact specIvGeConst_wp w lo hLo b (d + 1) (⟨i64, p⟩ :: vs) [⟨ts, done⟩] [⟨ts, done⟩]
      hIv (labelLe_refl _) _ _ m_all (hwp.2 p bs hal hlen m_all hsep done hd₁)
  | .jnz c t e, d, vs, ls₁, ls₂, hIv, hLs => by
    intro Q X m hwp
    dsimp only [specIvGeConst]; rw [denote_jnz_eq] at hwp ⊢
    cases hdc : denoteArg vs c with
    | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
      exact ⟨fun ht => specIvGeConst_wp w lo hLo t d vs ls₁ ls₂ hIv hLs Q X m (hwp.1 ht),
        fun hf => specIvGeConst_wp w lo hLo e d vs ls₁ ls₂ hIv hLs Q X m (hwp.2 hf)⟩
  | .jump (ts := ts) j args, _, vs, ls₁, ls₂, _, hLs => by
    intro Q X m hwp
    dsimp only [specIvGeConst]; rw [denote_jump_eq] at hwp ⊢
    cases hLk : lookupL ls₁ ts j with
    | none => rw [hLk] at hwp; exact False.elim (wp_hlt_false hwp)
    | some l₁ =>
      cases hda : denoteArgs vs args with
      | none => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some _ =>
        obtain ⟨l₂, hLk₂, hImp⟩ := labelLe_lookupL hLs hLk
        rw [hLk, hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp
        rw [hLk₂]; dsimp only; rw [wp_jump]; exact hImp _ m hwp
  | .ret _, _, _, _, _, _, _ | .exit _ _, _, _, _, _, _, _
  | .hlt, _, _, _, _, _, _ => fun _ _ _ hwp => hwp
  | .group (sig := sig) bs k, d, vs, ls₁, ls₂, hIv, hLs => by
    intro Q X m hwp
    dsimp only [specIvGeConst]
    let bs' := specIvGeConstB w lo d bs; let k' := specIvGeConst w lo d k
    let bodies₁ : Tup Cont sig → Blocks Val Cont rs sig :=
      fun Js => denoteB Val Cont bs vs (pushTup Js ls₁)
    let k₁ : Tup Cont sig → Expr Val Cont rs := fun Js => denote Val Cont k vs (pushTup Js ls₁)
    let bodies₂ : Tup Cont sig → Blocks Val Cont rs sig :=
      fun Js => denoteB Val Cont bs' vs (pushTup Js ls₂)
    let k₂ : Tup Cont sig → Expr Val Cont rs := fun Js => denote Val Cont k' vs (pushTup Js ls₂)
    have hDiag := ctx_diagV_of_vs (vs := vs)
    have hMono1 := ctx_monoD_of_ls (ls := ls₁); have hMono2 := ctx_monoD_of_ls (ls := ls₂)
    have hRV := ctxRel_refl_vs (vs := vs)
    have hRL1 := ctxRel_refl_ls (ls := ls₁); have hRL2 := ctxRel_refl_ls (ls := ls₂)
    have hwfB2 : ∀ Js₁ Js₂, WfB _ (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls₂)
        (bodies₂ Js₁) (bodies₂ Js₂) :=
      fun Js₁ Js₂ => denoteB_wf bs' hRV (ctxRel_pushTup Js₁ Js₂ hRL2)
    rw [denote_group_eq] at hwp ⊢
    change wp Γ Q X (.group bodies₁ k₁) m at hwp
    change wp Γ Q X (.group bodies₂ k₂) m
    rw [wp_group_iff hDiag hMono1 (fun Js₁ Js₂ => denoteB_wf bs hRV (ctxRel_pushTup Js₁ Js₂ hRL1))
      (fun Js₁ Js₂ => denote_wf k hRV (ctxRel_pushTup Js₁ Js₂ hRL1))] at hwp
    rw [wp_group_iff hDiag hMono2 hwfB2
      (fun Js₁ Js₂ => denote_wf k' hRV (ctxRel_pushTup Js₁ Js₂ hRL2))]
    let Js₁ := lfp Γ Q X bodies₁; let Js₂ := lfp Γ Q X bodies₂
    have hCl₁ : Closed Γ Q X (bodies₁ Js₂) Js₂ := by
      rw [closed_iff]; intro _ i xs m' hbi
      exact (closed_iff Γ Q X (bodies₂ Js₂) Js₂).mp (lfp_closed hDiag hMono2 hwfB2) i xs m'
        (specIvGeConstB_wp w lo hLo bs d vs (pushTup Js₂ ls₁) (pushTup Js₂ ls₂) hIv
          (labelLe_pushTup Js₂ hLs) i xs m' Q X hbi)
    exact specIvGeConst_wp w lo hLo k d vs (pushTup Js₁ ls₁) (pushTup Js₂ ls₂) hIv
      (labelLe_pushTup2 (fun i xs m' h => lfp_le hCl₁ i xs m' h) hLs) Q X m hwp

private theorem specIvGeConstB_wp {Γ : Env} {rs : List Ty}
    (w lo : Nat) {iv : BitVec w} (hLo : lo ≤ iv.toNat) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → (d : Nat) →
    (vs : List ((t : Ty) × Val t)) → (ls₁ ls₂ : List ((ts : List Ty) × Cont ts)) →
    lookupV vs (.bits w) d = some iv → LabelLe ls₁ ls₂ →
    ∀ {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) (m : Mem 64)
      (Q : Post rs) (X : XPost),
      wp Γ Q X ((denoteB Val Cont bs vs ls₁).get i xs) m →
      wp Γ Q X ((denoteB Val Cont (specIvGeConstB w lo d bs) vs ls₂).get i xs) m
  | _, .nil, _, _, _, _, _, _, _, i, _, _ => nomatch i
  | ts :: _, .cons b bs, d, vs, ls₁, ls₂, hIv, hLs, _, .here, xs, m => by
    intro Q X hwp
    dsimp only [specIvGeConstB]; rw [denoteB_cons_eq] at hwp ⊢
    exact specIvGeConst_wp w lo hLo b (d + ts.length) (pushTup xs vs) ls₁ ls₂
      (by rw [lookupV_pushTup_add]; exact hIv) hLs Q X m hwp
  | _ :: _, .cons b bs, d, vs, ls₁, ls₂, hIv, hLs, _, .there i, xs, m => by
    intro Q X hwp
    dsimp only [specIvGeConstB]; rw [denoteB_cons_eq] at hwp ⊢
    exact specIvGeConstB_wp w lo hLo bs d vs ls₁ ls₂ hIv hLs i xs m Q X hwp
end

private theorem evalSymOpExt_wp_mono {vsOuter : List ((t : Ty) × Val t)} {is32 : Bool}
    {iVal : Val (if is32 then i32 else i64)} {vsLocal : List ((t : Ty) × Val t)}
    {env : Array SymExt} (hm : SymExtEnvMatch vsOuter is32 iVal vsLocal env)
    {ts : List Ty} (op : Op K ts) {valArgs : Tup (Arg Val) op.sig}
    (hda : denoteArgs (vsLocal ++ ⟨if is32 then i32 else i64, iVal⟩ :: vsOuter) op.args =
      some valArgs)
    {P Q : Tup Val ts → Prop}
    (hStep : ∀ res, SymExtEnvMatch vsOuter is32 iVal (pushTup res vsLocal)
      (env ++ (evalSymOpExt is32 env op).toArray) → P res → Q res)
    (hwp : op.code.wp (vals valArgs) P) : op.code.wp (vals valArgs) Q := by
  have hNone (h1 : evalSymOp1Ext is32 env op = none) : op.code.wp (vals valArgs) Q := by
    have hOth : evalSymOpExt is32 env op = ts.map fun _ => SymExt.other := by
      dsimp only [evalSymOpExt]; rw [h1]; cases ts with | nil => rfl | cons _ tl => cases tl <;> rfl
    refine OpCode.wp_mono op.code (vals valArgs) (fun res hr => hStep res ?_ hr) hwp
    rw [hOth]
    exact symExtEnvMatch_push_other hm res _ (List.length_map ..)
      (fun _ hs => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; rfl)
  rcases op with ⟨code, args⟩; dsimp only at valArgs hda hwp hStep hNone
  cases code with
  | copy t =>
    by_cases h64 : t = i64
    · subst h64; rcases valArgs with ⟨va, ⟨⟩⟩; rw [OpCode.wp_copy] at hwp ⊢
      obtain ⟨res, hEq, hm'⟩ := evalSymOpExt_wp hm ⟨.copy i64, args⟩ hda
        (P := fun r => r = (va.val, ())) rfl
      subst hEq; exact hStep _ hm' hwp
    · by_cases h32 : t = i32
      · subst h32; rcases valArgs with ⟨va, ⟨⟩⟩; rw [OpCode.wp_copy] at hwp ⊢
        obtain ⟨res, hEq, hm'⟩ := evalSymOpExt_wp hm ⟨.copy i32, args⟩ hda
          (P := fun r => r = (va.val, ())) rfl
        subst hEq; exact hStep _ hm' hwp
      · exact hNone (by dsimp only [evalSymOp1Ext]; rw [dite_eq_right h64, dite_eq_right h32])
  | zext m n =>
    by_cases hm32 : m = 32
    · subst hm32
      by_cases hn64 : n = 64
      · subst hn64; rcases valArgs with ⟨va, ⟨⟩⟩; rw [OpCode.wp_zext] at hwp ⊢
        obtain ⟨res, hEq, hm'⟩ := evalSymOpExt_wp hm ⟨.zext 32 64, args⟩ hda
          (P := fun r => r = (va.val.setWidth 64, ())) rfl
        subst hEq; exact hStep _ hm' hwp
      · exact hNone (by dsimp only [evalSymOp1Ext]; simp [hn64])
    · exact hNone (by dsimp only [evalSymOp1Ext]; rw [dite_eq_right hm32])
  | add t =>
    by_cases h64 : t = i64
    · subst h64; rcases valArgs with ⟨va, vb, ⟨⟩⟩; rw [OpCode.wp_add] at hwp ⊢
      dsimp only [lift2, vals, Arg.val, i64, Ty.hasFloat] at hwp ⊢
      obtain ⟨res, hEq, hm'⟩ := evalSymOpExt_wp hm ⟨.add i64, args⟩ hda
        (P := fun r => r = (va.val + vb.val, ())) rfl
      subst hEq; exact hStep _ hm' hwp
    · by_cases h32 : t = i32
      · subst h32; rcases valArgs with ⟨va, vb, ⟨⟩⟩; rw [OpCode.wp_add] at hwp ⊢
        dsimp only [lift2, vals, Arg.val, i32, Ty.hasFloat] at hwp ⊢
        obtain ⟨res, hEq, hm'⟩ := evalSymOpExt_wp hm ⟨.add i32, args⟩ hda
          (P := fun r => r = (va.val + vb.val, ())) rfl
        subst hEq; exact hStep _ hm' hwp
      · exact hNone (by dsimp only [evalSymOp1Ext]; rw [dite_eq_right h64, dite_eq_right h32])
  | shl t =>
    by_cases h64 : t = i64
    · subst h64; rcases valArgs with ⟨va, vb, ⟨⟩⟩; rw [OpCode.wp_shl] at hwp ⊢
      dsimp only [lift2, vals, Arg.val, i64, Ty.hasFloat] at hwp ⊢
      obtain ⟨res, hEq, hm'⟩ := evalSymOpExt_wp hm ⟨.shl i64, args⟩ hda
        (P := fun r => r = (va.val <<< (vb.val.toNat % 64), ())) rfl
      subst hEq; exact hStep _ hm' hwp
    · exact hNone (by dsimp only [evalSymOp1Ext]; rw [dite_eq_right h64])
  | cmp o t m h =>
    subst h
    by_cases h64 : t = i64
    · subst h64; rcases valArgs with ⟨va, vb, ⟨⟩⟩; rw [OpCode.wp_cmp _ _ rfl] at hwp ⊢
      dsimp only [liftCmp, vals, Arg.val, i64, Ty.hasFloat] at hwp ⊢
      obtain ⟨res, hEq, hm'⟩ := evalSymOpExt_wp hm ⟨.cmp o i64 _ rfl, args⟩ hda
        (P := fun r => r = (o.evalBits va.val vb.val, ())) rfl
      subst hEq; exact hStep _ hm' hwp
    · by_cases h32 : t = i32
      · subst h32; rcases valArgs with ⟨va, vb, ⟨⟩⟩; rw [OpCode.wp_cmp _ _ rfl] at hwp ⊢
        dsimp only [liftCmp, vals, Arg.val, i32, Ty.hasFloat] at hwp ⊢
        obtain ⟨res, hEq, hm'⟩ := evalSymOpExt_wp hm ⟨.cmp o i32 _ rfl, args⟩ hda
          (P := fun r => r = (o.evalBits va.val vb.val, ())) rfl
        subst hEq; exact hStep _ hm' hwp
      · exact hNone (by dsimp only [evalSymOp1Ext]; rw [dite_eq_right h64, dite_eq_right h32])
  | _ => exact hNone rfl

private theorem checkJoinEntry0_imp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {ls1 ls2 : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {iVal : Val (if is32 then i32 else i64)}
    {J1 J2 : Cont [if is32 then i32 else i64]}
    (hImp : ∀ m', J1 (incLoopVal is32 iVal, ()) m' → J2 (incLoopVal is32 iVal, ()) m') :
    (tf : TFlat rs) → {ts1 : List Ty} → {K1 K2 : Cont ts1} →
    (∀ xs1 m1, K1 xs1 m1 → K2 xs1 m1) →
    (lsMid0 : List ((ts : List Ty) × Cont ts)) →
    {env : Array SymExt} → {vsLocal : List ((t : Ty) × Val t)} → {m : Mem 64} →
    checkJoinEntry0 is32 env (lsMid0.length + 1) tf = true →
    SymExtEnvMatch vsOuter is32 iVal vsLocal env →
    wp Γ Q X (denote Val Cont tf (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
      ((⟨ts1, K1⟩ :: lsMid0) ++ ⟨[if is32 then i32 else i64], J1⟩ :: ls1)) m →
    wp Γ Q X (denote Val Cont tf (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
      ((⟨ts1, K2⟩ :: lsMid0) ++ ⟨[if is32 then i32 else i64], J2⟩ :: ls2)) m
  | .let_ op k, _, _, _, hK, lsMid0, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    rw [denote_let_eq] at hwp ⊢
    cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) op.args with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some valArgs =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_let] at hwp ⊢
      exact evalSymOpExt_wp_mono hEnv op hda (fun res hm' hr => by
        rw [pushTup_append_assoc] at hr ⊢
        exact checkJoinEntry0_imp_wp hImp k hK lsMid0 hc.2 hm' hr) hwp
  | .load t a k, _, _, _, hK, lsMid0, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; rw [denote_load_eq] at hwp ⊢
    cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_load] at hwp ⊢
      obtain ⟨v, hv, hk⟩ := hwp; refine ⟨v, hv, ?_⟩
      have hm' := symExtEnvMatch_push_other hEnv (ts := [t]) (v, ()) [SymExt.other]
        rfl (fun _ hs => by simp at hs; exact hs)
      rw [← List.cons_append] at hk ⊢
      exact checkJoinEntry0_imp_wp hImp k hK lsMid0 hc hm' hk
  | .store v a k, _, _, _, hK, lsMid0, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; rw [denote_store_eq] at hwp ⊢
    cases hdv : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) v with
    | none => rw [hdv] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
      | none => rw [hdv, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some _ =>
        rw [hdv, hda] at hwp; dsimp only at hwp ⊢; rw [wp_store] at hwp ⊢
        exact ⟨hwp.1, checkJoinEntry0_imp_wp hImp k hK lsMid0 hc hEnv hwp.2⟩
  | .jnz c t e, _, _, _, hK, lsMid0, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    rw [denote_jnz_eq] at hwp ⊢
    cases hdc : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) c with
    | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
      exact ⟨fun ht => checkJoinEntry0_imp_wp hImp t hK lsMid0 hc.1 hEnv (hwp.1 ht),
        fun hf => checkJoinEntry0_imp_wp hImp e hK lsMid0 hc.2 hEnv (hwp.2 hf)⟩
  | .jump (ts := ts) j args, ts1, K1, K2, hK, lsMid0, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc
    by_cases hj0 : (j == 0) = true
    · have hjEq : j = 0 := beq_iff_eq.mp hj0; subst hjEq
      rw [denote_jump_eq] at hwp ⊢
      cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) args with
      | none =>
        cases hLk : lookupL (⟨ts1, K1⟩ :: lsMid0 ++ ⟨_, J1⟩ :: ls1) ts 0 with
        | none => rw [hLk] at hwp; exact False.elim (wp_hlt_false hwp)
        | some _ => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some _ =>
        rw [hda] at hwp; dsimp only [List.cons_append, lookupL, listGet?] at hwp ⊢
        cases hDec : listTyDecEq ts1 ts with
        | isFalse _ =>
          have : castListTy ts1 ts K1 = none := by dsimp only [castListTy]; rw [hDec]
          rw [this] at hwp; exact False.elim (wp_hlt_false hwp)
        | isTrue heq =>
          subst heq; rw [castListTy_self] at hwp ⊢; dsimp only at hwp ⊢; rw [wp_jump] at hwp ⊢
          exact hK _ _ hwp
    · rw [ite_eq_right hj0] at hc
      by_cases hjT : (j == lsMid0.length + 1) = true
      · have hjEq : j = lsMid0.length + 1 := beq_iff_eq.mp hjT; subst hjEq
        rw [ite_eq_left hjT] at hc
        rcases ts with _ | ⟨t0, tsRest⟩; · cases hc
        · cases t0 with
          | bits w =>
            cases tsRest with
            | cons _ _ => cases hc
            | nil =>
              rcases args with ⟨nextArg, ⟨⟩⟩; dsimp only at hc; rw [Bool.and_eq_true] at hc
              have hw : w = if is32 then 32 else 64 := beq_iff_eq.mp hc.1
              subst hw
              have hTyEq :
                  [Ty.bits (if is32 = true then 32 else 64)] = [if is32 then i32 else i64] := by
                cases is32 <;> rfl
              rw [denote_jump_eq, denoteArgs_singleton_eq] at hwp ⊢
              have hLk1 :
                  lookupL ((⟨ts1, K1⟩ :: lsMid0) ++ ⟨[if is32 then i32 else i64], J1⟩ :: ls1)
                    [Ty.bits (if is32 = true then 32 else 64)] (lsMid0.length + 1) =
                    some (hTyEq ▸ J1) := by
                have hLen : (⟨ts1, K1⟩ :: lsMid0).length = lsMid0.length + 1 := rfl
                rw [← hLen, lookupL_append_drop]; dsimp only [lookupL, listGet?]
                cases is32 <;> exact castListTy_self _ _
              have hLk2 :
                  lookupL ((⟨ts1, K2⟩ :: lsMid0) ++ ⟨[if is32 then i32 else i64], J2⟩ :: ls2)
                    [Ty.bits (if is32 = true then 32 else 64)] (lsMid0.length + 1) =
                    some (hTyEq ▸ J2) := by
                have hLen : (⟨ts1, K2⟩ :: lsMid0).length = lsMid0.length + 1 := rfl
                rw [← hLen, lookupL_append_drop]; dsimp only [lookupL, listGet?]
                cases is32 <;> exact castListTy_self _ _
              cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) nextArg with
              | none => rw [hLk1, hda] at hwp; exact False.elim (wp_hlt_false hwp)
              | some nextA =>
                rw [hLk1, hda] at hwp; rw [hLk2]; dsimp only at hwp ⊢; rw [wp_jump] at hwp ⊢
                dsimp only [vals] at hwp ⊢
                have hInc := matchInc1Ext_correct (argToSym_correct hEnv nextArg hda) hc.2
                cases is32 with
                | true =>
                  have hv : nextA.val = incLoopVal true iVal := sigma_val_eq hInc
                  rw [hv] at hwp ⊢; exact hImp m hwp
                | false =>
                  have hv : nextA.val = incLoopVal false iVal := sigma_val_eq hInc
                  rw [hv] at hwp ⊢; exact hImp m hwp
          | bool | float _ | pair _ _ => cases hc
      · rw [ite_eq_right hjT] at hc; cases hc
  | .roAddr _ _, _, _, _, _, _, _, _, _, hc, _, _ | .fnAddr _ _, _, _, _, _, _, _, _, _, hc, _, _
  | .call _ _ _ _ _, _, _, _, _, _, _, _, _, hc, _, _
  | .callInd _ _ _ _, _, _, _, _, _, _, _, _, hc, _, _ | .ret _, _, _, _, _, _, _, _, _, hc, _, _
  | .exit _ _, _, _, _, _, _, _, _, _, hc, _, _ | .hlt, _, _, _, _, _, _, _, _, hc, _, _
  | .group _ _, _, _, _, _, _, _, _, _, hc, _, _ => by dsimp only [checkJoinEntry0] at hc; cases hc

private theorem checkTrueArmCounted_imp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {ls1 ls2 : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {iVal : Val (if is32 then i32 else i64)}
    {J1 J2 : Cont [if is32 then i32 else i64]}
    (hImp : ∀ m', J1 (incLoopVal is32 iVal, ()) m' → J2 (incLoopVal is32 iVal, ()) m') :
    (tf : TFlat rs) → (lsMid : List ((ts : List Ty) × Cont ts)) →
    {env : Array SymExt} → {vsLocal : List ((t : Ty) × Val t)} → {m : Mem 64} →
    checkTrueArmCounted is32 env lsMid.length tf = true →
    SymExtEnvMatch vsOuter is32 iVal vsLocal env →
    wp Γ Q X (denote Val Cont tf (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
      (lsMid ++ ⟨[if is32 then i32 else i64], J1⟩ :: ls1)) m →
    wp Γ Q X (denote Val Cont tf (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
      (lsMid ++ ⟨[if is32 then i32 else i64], J2⟩ :: ls2)) m
  | .let_ op k, lsMid, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    rw [denote_let_eq] at hwp ⊢
    cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) op.args with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some valArgs =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_let] at hwp ⊢
      exact evalSymOpExt_wp_mono hEnv op hda (fun res hm' hr => by
        rw [pushTup_append_assoc] at hr ⊢
        exact checkTrueArmCounted_imp_wp hImp k lsMid hc.2 hm' hr) hwp
  | .load t a k, lsMid, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; rw [denote_load_eq] at hwp ⊢
    cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_load] at hwp ⊢
      obtain ⟨v, hv, hk⟩ := hwp; refine ⟨v, hv, ?_⟩
      have hm' := symExtEnvMatch_push_other hEnv (ts := [t]) (v, ()) [SymExt.other]
        rfl (fun _ hs => by simp at hs; exact hs)
      rw [← List.cons_append] at hk ⊢
      exact checkTrueArmCounted_imp_wp hImp k lsMid hc hm' hk
  | .store v a k, lsMid, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; rw [denote_store_eq] at hwp ⊢
    cases hdv : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) v with
    | none => rw [hdv] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
      | none => rw [hdv, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some _ =>
        rw [hdv, hda] at hwp; dsimp only at hwp ⊢; rw [wp_store] at hwp ⊢
        exact ⟨hwp.1, checkTrueArmCounted_imp_wp hImp k lsMid hc hEnv hwp.2⟩
  | .jnz c t e, lsMid, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    rw [denote_jnz_eq] at hwp ⊢
    cases hdc : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) c with
    | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
      exact ⟨fun ht => checkTrueArmCounted_imp_wp hImp t lsMid hc.1 hEnv (hwp.1 ht),
        fun hf => checkTrueArmCounted_imp_wp hImp e lsMid hc.2 hEnv (hwp.2 hf)⟩
  | .jump (ts := ts) j args, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    have hjEq : j = lsMid.length := beq_iff_eq.mp hc.1; subst hjEq
    rcases ts with _ | ⟨t0, tsRest⟩; · cases hc.2
    · cases t0 with
      | bits w =>
        cases tsRest with
        | cons _ _ => cases hc.2
        | nil =>
          rcases args with ⟨nextArg, ⟨⟩⟩
          have hc2 := hc.2; dsimp only at hc2; rw [Bool.and_eq_true] at hc2
          have hw : w = if is32 then 32 else 64 := beq_iff_eq.mp hc2.1
          subst hw
          have hTyEq :
              [Ty.bits (if is32 = true then 32 else 64)] = [if is32 then i32 else i64] := by
            cases is32 <;> rfl
          rw [denote_jump_eq, denoteArgs_singleton_eq] at hwp ⊢
          have hLk1 : lookupL (lsMid ++ ⟨[if is32 then i32 else i64], J1⟩ :: ls1)
              [Ty.bits (if is32 = true then 32 else 64)] lsMid.length = some (hTyEq ▸ J1) := by
            rw [lookupL_append_drop]; dsimp only [lookupL, listGet?]
            cases is32 <;> exact castListTy_self _ _
          have hLk2 : lookupL (lsMid ++ ⟨[if is32 then i32 else i64], J2⟩ :: ls2)
              [Ty.bits (if is32 = true then 32 else 64)] lsMid.length = some (hTyEq ▸ J2) := by
            rw [lookupL_append_drop]; dsimp only [lookupL, listGet?]
            cases is32 <;> exact castListTy_self _ _
          cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) nextArg with
          | none => rw [hLk1, hda] at hwp; exact False.elim (wp_hlt_false hwp)
          | some nextA =>
            rw [hLk1, hda] at hwp; rw [hLk2]; dsimp only at hwp ⊢; rw [wp_jump] at hwp ⊢
            dsimp only [vals] at hwp ⊢
            have hInc := matchInc1Ext_correct (argToSym_correct hEnv nextArg hda) hc2.2
            cases is32 with
            | true =>
              have hv : nextA.val = incLoopVal true iVal := sigma_val_eq hInc
              rw [hv] at hwp ⊢; exact hImp m hwp
            | false =>
              have hv : nextA.val = incLoopVal false iVal := sigma_val_eq hInc
              rw [hv] at hwp ⊢; exact hImp m hwp
      | bool | float _ | pair _ _ => cases hc.2
  | .group (sig := [ts1]) (.cons b1 .nil) k, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    change (zpJumps 0 b1 == 0 &&
      checkTrueArmCounted is32 (env ++ (ts1.map fun _ => .other).toArray) (lsMid.length + 1) b1 &&
      checkJoinEntry0 is32 env (lsMid.length + 1) k) = true at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    let vsAll := vsLocal ++ ⟨if is32 then i32 else i64, iVal⟩ :: vsOuter
    let lsSrc := lsMid ++ ⟨[if is32 then i32 else i64], J1⟩ :: ls1
    let lsTgt := lsMid ++ ⟨[if is32 then i32 else i64], J2⟩ :: ls2
    let bodies1 : Tup Cont [ts1] → Blocks Val Cont rs [ts1] :=
      fun Js => denoteB Val Cont (.cons b1 .nil) vsAll (pushTup Js lsSrc)
    let bodies2 : Tup Cont [ts1] → Blocks Val Cont rs [ts1] :=
      fun Js => denoteB Val Cont (.cons b1 .nil) vsAll (pushTup Js lsTgt)
    have hG := ctx_diagV_of_vs (vs := vsAll)
    have hD1 := ctx_monoD_of_ls (ls := lsSrc); have hD2 := ctx_monoD_of_ls (ls := lsTgt)
    have hRV := ctxRel_refl_vs (vs := vsAll)
    have hRL1 := ctxRel_refl_ls (ls := lsSrc); have hRL2 := ctxRel_refl_ls (ls := lsTgt)
    have hWfB1 (Js₁ Js₂ : Tup Cont [ts1]) :=
      denoteB_wf (@TBlocks.cons rs ts1 [] b1 .nil) hRV (ctxRel_pushTup Js₁ Js₂ hRL1)
    have hWfB2 (Js₁ Js₂ : Tup Cont [ts1]) :=
      denoteB_wf (@TBlocks.cons rs ts1 [] b1 .nil) hRV (ctxRel_pushTup Js₁ Js₂ hRL2)
    rw [denote_group_eq] at hwp ⊢
    rw [wp_group_iff hG hD1 hWfB1
      (fun Js₁ Js₂ => denote_wf k hRV (ctxRel_pushTup Js₁ Js₂ hRL1))] at hwp
    rw [wp_group_iff hG hD2 hWfB2 (fun Js₁ Js₂ => denote_wf k hRV (ctxRel_pushTup Js₁ Js₂ hRL2))]
    let K1 : Cont ts1 := (lfp Γ Q X bodies1).fst; let K2 : Cont ts1 := (lfp Γ Q X bodies2).fst
    have hPush1 : pushTup (lfp Γ Q X bodies1) lsSrc = ⟨ts1, K1⟩ :: lsSrc := by
      cases hEq : lfp Γ Q X bodies1 with | mk jl u => cases u; dsimp only [K1]; rw [hEq]; rfl
    have hPush2 : pushTup (lfp Γ Q X bodies2) lsTgt = ⟨ts1, K2⟩ :: lsTgt := by
      cases hEq : lfp Γ Q X bodies2 with | mk jl u => cases u; dsimp only [K2]; rw [hEq]; rfl
    have hCl2 := lfp_closed (Γ := Γ) (Q := Q) (X := X) hG hD2 hWfB2
    rw [closed_iff] at hCl2
    have hCl12 : Closed Γ Q X (bodies1 (K2, ())) (K2, ()) := by
      rw [closed_iff]; intro _ i xs1 m1 hb1
      cases i with
      | there j => exact nomatch j
      | here =>
        change wp Γ Q X (denote Val Cont b1 (pushTup xs1 vsAll)
          (pushTup (as := [ts1]) (K2, ()) lsSrc)) m1 at hb1
        have hEnv1 := symExtEnvMatch_push_other hEnv (ts := ts1) xs1 (ts1.map fun _ => .other)
          (by rw [List.length_map]) (fun _ hs => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; rfl)
        have hb1' := checkTrueArmCounted_imp_wp (ls2 := ls2) hImp b1
          (⟨ts1, K2⟩ :: lsMid) hc.1.2 hEnv1
          (by rw [← pushTup_append_assoc]; exact hb1)
        exact hCl2 .here xs1 m1 (by
          change wp Γ Q X (denote Val Cont b1 (pushTup xs1 vsAll)
            (pushTup (lfp Γ Q X bodies2) lsTgt)) m1
          rw [hPush2]; dsimp only [vsAll, lsTgt]; rw [pushTup_append_assoc]; exact hb1')
    rw [hPush1] at hwp; rw [hPush2]
    exact checkJoinEntry0_imp_wp hImp k (fun xs1 m1 hj => lfp_le hCl12 .here xs1 m1 hj) lsMid
      hc.2 hEnv hwp
  | .group .nil _, _, _, _, _, hc, _, _ | .group (.cons _ (.cons _ _)) _, _, _, _, _, hc, _, _
  | .roAddr _ _, _, _, _, _, hc, _, _ | .fnAddr _ _, _, _, _, _, hc, _, _
  | .call _ _ _ _ _, _, _, _, _, hc, _, _ | .callInd _ _ _ _, _, _, _, _, hc, _, _
  | .ret _, _, _, _, _, hc, _, _
  | .exit _ _, _, _, _, _, hc, _, _ | .hlt, _, _, _, _, hc, _, _ => by
    change false = true at hc; cases hc

private theorem checkJoinEntry0_inline_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter lsTgtTail : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {iVal : Val (if is32 then i32 else i64)}
    {nextBody : TFlat rs} {JLoop : Cont [if is32 then i32 else i64]}
    (hNext : ∀ m', JLoop (incLoopVal is32 iVal, ()) m' →
      wp Γ Q X (denote Val Cont nextBody
        (⟨if is32 then i32 else i64, incLoopVal is32 iVal⟩ :: vsOuter) lsTgtTail) m') :
    (tf : TFlat rs) → {ts1 : List Ty} → {K1 K2 : Cont ts1} →
    (∀ xs1 m1, K1 xs1 m1 → K2 xs1 m1) →
    (lsMid0 : List ((ts : List Ty) × Cont ts)) →
    {env : Array SymExt} → {vsLocal : List ((t : Ty) × Val t)} → {m : Mem 64} →
    checkJoinEntry0 is32 env (lsMid0.length + 1) tf = true →
    SymExtEnvMatch vsOuter is32 iVal vsLocal env →
    wp Γ Q X (denote Val Cont tf (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
      ((⟨ts1, K1⟩ :: lsMid0) ++ ⟨[if is32 then i32 else i64], JLoop⟩ :: lsOuter)) m →
    wp Γ Q X (denote Val Cont
      (inlineJumpTarget nextBody (if is32 then i32 else i64) (lsMid0.length + 1) vsLocal.length tf)
      (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) ((⟨ts1, K2⟩ :: lsMid0) ++ lsTgtTail)) m
  | .let_ (ts := ts) op k, _, _, _, hK, lsMid0, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]; rw [denote_let_eq] at hwp ⊢
    cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) op.args with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some valArgs =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_let] at hwp ⊢
      exact evalSymOpExt_wp_mono hEnv op hda (fun res hm' hr => by
        rw [pushTup_append_assoc] at hr ⊢
        have hRec := checkJoinEntry0_inline_wp hNext k hK lsMid0 hc.2 hm' hr
        rwa [pushTup_length] at hRec) hwp
  | .load t a k, _, _, _, hK, lsMid0, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; dsimp only [inlineJumpTarget]; rw [denote_load_eq] at hwp ⊢
    cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_load] at hwp ⊢
      obtain ⟨v, hv, hk⟩ := hwp; refine ⟨v, hv, ?_⟩
      have hm' := symExtEnvMatch_push_other hEnv (ts := [t]) (v, ()) [SymExt.other]
        rfl (fun _ hs => by simp at hs; exact hs)
      rw [← List.cons_append] at hk ⊢
      exact checkJoinEntry0_inline_wp hNext k hK lsMid0 hc hm' hk
  | .store v a k, _, _, _, hK, lsMid0, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; dsimp only [inlineJumpTarget]; rw [denote_store_eq] at hwp ⊢
    cases hdv : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) v with
    | none => rw [hdv] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
      | none => rw [hdv, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some _ =>
        rw [hdv, hda] at hwp; dsimp only at hwp ⊢; rw [wp_store] at hwp ⊢
        exact ⟨hwp.1, checkJoinEntry0_inline_wp hNext k hK lsMid0 hc hEnv hwp.2⟩
  | .jnz c t e, _, _, _, hK, lsMid0, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]; rw [denote_jnz_eq] at hwp ⊢
    cases hdc : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) c with
    | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
      exact ⟨fun ht => checkJoinEntry0_inline_wp hNext t hK lsMid0 hc.1 hEnv (hwp.1 ht),
        fun hf => checkJoinEntry0_inline_wp hNext e hK lsMid0 hc.2 hEnv (hwp.2 hf)⟩
  | .jump (ts := ts) j args, ts1, K1, K2, hK, lsMid0, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc
    by_cases hj0 : (j == 0) = true
    · have hjEq0 : j = 0 := beq_iff_eq.mp hj0; subst hjEq0; dsimp only [inlineJumpTarget]
      have hNe : (0 == lsMid0.length + 1) = false := beq_false_of_ne (by omega)
      rw [ite_eq_right (by simp [hNe])]; rw [denote_jump_eq] at hwp ⊢
      cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) args with
      | none =>
        cases hLk : lookupL (⟨ts1, K1⟩ :: lsMid0 ++ ⟨_, JLoop⟩ :: lsOuter) ts 0 with
        | none => rw [hLk] at hwp; exact False.elim (wp_hlt_false hwp)
        | some _ => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some _ =>
        rw [hda] at hwp; dsimp only [List.cons_append, lookupL, listGet?] at hwp ⊢
        cases hDec : listTyDecEq ts1 ts with
        | isFalse _ =>
          have : castListTy ts1 ts K1 = none := by dsimp only [castListTy]; rw [hDec]
          rw [this] at hwp; exact False.elim (wp_hlt_false hwp)
        | isTrue heq =>
          subst heq; rw [castListTy_self] at hwp ⊢; dsimp only at hwp ⊢; rw [wp_jump] at hwp ⊢
          exact hK _ _ hwp
    · rw [ite_eq_right hj0] at hc
      by_cases hjT : (j == lsMid0.length + 1) = true
      · have hjEqT : j = lsMid0.length + 1 := beq_iff_eq.mp hjT; subst hjEqT
        rw [ite_eq_left hjT] at hc
        rcases ts with _ | ⟨t0, tsRest⟩; · cases hc
        · cases t0 with
          | bits w =>
            cases tsRest with
            | cons _ _ => cases hc
            | nil =>
              rcases args with ⟨nextArg, ⟨⟩⟩; dsimp only at hc; rw [Bool.and_eq_true] at hc
              have hw : w = if is32 then 32 else 64 := beq_iff_eq.mp hc.1
              subst hw
              cases is32 with
              | true =>
                dsimp only [inlineJumpTarget]
                rw [ite_eq_left hjT]; simp only [↓reduceIte, ↓reduceDIte]
                rw [denote_jump_eq, denoteArgs_singleton_eq] at hwp
                have hLk : lookupL ((⟨ts1, K1⟩ :: lsMid0) ++
                    ⟨[if true = true then i32 else i64], JLoop⟩ :: lsOuter)
                    [Ty.bits (if true = true then 32 else 64)] (lsMid0.length + 1) =
                    some JLoop := by
                  have hLen : (⟨ts1, K1⟩ :: lsMid0).length = lsMid0.length + 1 := rfl
                  rw [← hLen, lookupL_append_drop]
                  dsimp only [lookupL, listGet?]; exact castListTy_self _ _
                cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) nextArg with
                | none => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
                | some nextA =>
                  rw [hLk, hda] at hwp; dsimp only at hwp
                  rw [wp_jump] at hwp; dsimp only [vals] at hwp
                  have hInc := matchInc1Ext_correct (argToSym_correct hEnv nextArg hda) hc.2
                  have hJVal : JLoop (incLoopVal true iVal, ()) m := by
                    rw [sigma_val_eq hInc] at hwp; exact hwp
                  refine denote_letBindTup_wp (ts := [i32]) (nextArg, ()) []
                    (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) _ _ m
                    (by rw [denoteArgs_singleton_eq, hda]) ?_
                  have hSh := denote_shiftTFlat Val Cont
                    (shiftLabelsTFlat 0 (lsMid0.length + 1) nextBody)
                    [⟨i32, nextA.val⟩] (vsLocal ++ [⟨if true = true then i32 else i64, iVal⟩])
                    vsOuter ((⟨ts1, K2⟩ :: lsMid0) ++ lsTgtTail)
                  rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
                  rw [List.append_assoc, List.singleton_append, List.singleton_append] at hSh
                  dsimp only [vals, pushTup]; rw [List.nil_append, hSh]
                  rw [show (⟨i32, nextA.val⟩ : (t : Ty) × Val t) =
                      ⟨if true = true then i32 else i64, incLoopVal true iVal⟩ from hInc]
                  have hShL := denote_shiftLabelsTFlat Val Cont nextBody
                    (⟨if true = true then i32 else i64, incLoopVal true iVal⟩ :: vsOuter) []
                    (⟨ts1, K2⟩ :: lsMid0) lsTgtTail
                  rw [List.length_nil, List.length_cons, List.nil_append, List.nil_append] at hShL
                  rw [List.singleton_append, hShL]; exact hNext m hJVal
              | false =>
                dsimp only [inlineJumpTarget]
                rw [ite_eq_left hjT]; simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
                rw [denote_jump_eq, denoteArgs_singleton_eq] at hwp
                have hLk : lookupL ((⟨ts1, K1⟩ :: lsMid0) ++
                    ⟨[if false = true then i32 else i64], JLoop⟩ :: lsOuter)
                    [Ty.bits (if false = true then 32 else 64)] (lsMid0.length + 1) =
                    some JLoop := by
                  have hLen : (⟨ts1, K1⟩ :: lsMid0).length = lsMid0.length + 1 := rfl
                  rw [← hLen, lookupL_append_drop]
                  dsimp only [lookupL, listGet?]; exact castListTy_self _ _
                cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) nextArg with
                | none => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
                | some nextA =>
                  rw [hLk, hda] at hwp; dsimp only at hwp
                  rw [wp_jump] at hwp; dsimp only [vals] at hwp
                  have hInc := matchInc1Ext_correct (argToSym_correct hEnv nextArg hda) hc.2
                  have hJVal : JLoop (incLoopVal false iVal, ()) m := by
                    rw [sigma_val_eq hInc] at hwp; exact hwp
                  refine denote_letBindTup_wp (ts := [i64]) (nextArg, ()) []
                    (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) _ _ m
                    (by rw [denoteArgs_singleton_eq, hda]) ?_
                  have hSh := denote_shiftTFlat Val Cont
                    (shiftLabelsTFlat 0 (lsMid0.length + 1) nextBody)
                    [⟨i64, nextA.val⟩] (vsLocal ++ [⟨if false = true then i32 else i64, iVal⟩])
                    vsOuter ((⟨ts1, K2⟩ :: lsMid0) ++ lsTgtTail)
                  rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
                  rw [List.append_assoc, List.singleton_append, List.singleton_append] at hSh
                  dsimp only [vals, pushTup]; rw [List.nil_append, hSh]
                  rw [show (⟨i64, nextA.val⟩ : (t : Ty) × Val t) =
                      ⟨if false = true then i32 else i64, incLoopVal false iVal⟩ from hInc]
                  have hShL := denote_shiftLabelsTFlat Val Cont nextBody
                    (⟨if false = true then i32 else i64, incLoopVal false iVal⟩ :: vsOuter) []
                    (⟨ts1, K2⟩ :: lsMid0) lsTgtTail
                  rw [List.length_nil, List.length_cons, List.nil_append, List.nil_append] at hShL
                  rw [List.singleton_append, hShL]; exact hNext m hJVal
          | bool | float _ | pair _ _ => cases hc
      · rw [ite_eq_right hjT] at hc; cases hc
  | .roAddr _ _, _, _, _, _, _, _, _, _, hc, _, _ | .fnAddr _ _, _, _, _, _, _, _, _, _, hc, _, _
  | .call _ _ _ _ _, _, _, _, _, _, _, _, _, hc, _, _
  | .callInd _ _ _ _, _, _, _, _, _, _, _, _, hc, _, _ | .ret _, _, _, _, _, _, _, _, _, hc, _, _
  | .exit _ _, _, _, _, _, _, _, _, _, hc, _, _ | .hlt, _, _, _, _, _, _, _, _, hc, _, _
  | .group _ _, _, _, _, _, _, _, _, _, hc, _, _ => by dsimp only [checkJoinEntry0] at hc; cases hc

private theorem checkTrueArmCounted_inline_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter lsTgtTail : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {iVal : Val (if is32 then i32 else i64)}
    {nextBody : TFlat rs} {JLoop : Cont [if is32 then i32 else i64]}
    (hNext : ∀ m', JLoop (incLoopVal is32 iVal, ()) m' →
      wp Γ Q X (denote Val Cont nextBody
        (⟨if is32 then i32 else i64, incLoopVal is32 iVal⟩ :: vsOuter) lsTgtTail) m') :
    (tf : TFlat rs) → (lsMid : List ((ts : List Ty) × Cont ts)) →
    {env : Array SymExt} → {vsLocal : List ((t : Ty) × Val t)} → {m : Mem 64} →
    checkTrueArmCounted is32 env lsMid.length tf = true →
    SymExtEnvMatch vsOuter is32 iVal vsLocal env →
    wp Γ Q X (denote Val Cont tf (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
      (lsMid ++ ⟨[if is32 then i32 else i64], JLoop⟩ :: lsOuter)) m →
    wp Γ Q X (denote Val Cont
      (inlineJumpTarget nextBody (if is32 then i32 else i64) lsMid.length vsLocal.length tf)
      (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) (lsMid ++ lsTgtTail)) m
  | .let_ (ts := ts) op k, lsMid, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]; rw [denote_let_eq] at hwp ⊢
    cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) op.args with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some valArgs =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_let] at hwp ⊢
      exact evalSymOpExt_wp_mono hEnv op hda (fun res hm' hr => by
        rw [pushTup_append_assoc] at hr ⊢
        have hRec := checkTrueArmCounted_inline_wp hNext k lsMid hc.2 hm' hr
        rwa [pushTup_length] at hRec) hwp
  | .load t a k, lsMid, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc
    dsimp only [inlineJumpTarget]; rw [denote_load_eq] at hwp ⊢
    cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_load] at hwp ⊢
      obtain ⟨v, hv, hk⟩ := hwp; refine ⟨v, hv, ?_⟩
      have hm' := symExtEnvMatch_push_other hEnv (ts := [t]) (v, ()) [SymExt.other]
        rfl (fun _ hs => by simp at hs; exact hs)
      rw [← List.cons_append] at hk ⊢
      exact checkTrueArmCounted_inline_wp hNext k lsMid hc hm' hk
  | .store v a k, lsMid, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc
    dsimp only [inlineJumpTarget]; rw [denote_store_eq] at hwp ⊢
    cases hdv : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) v with
    | none => rw [hdv] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
      | none => rw [hdv, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some _ =>
        rw [hdv, hda] at hwp; dsimp only at hwp ⊢; rw [wp_store] at hwp ⊢
        exact ⟨hwp.1, checkTrueArmCounted_inline_wp hNext k lsMid hc hEnv hwp.2⟩
  | .jnz c t e, lsMid, _, vsLocal, _, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]; rw [denote_jnz_eq] at hwp ⊢
    cases hdc : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) c with
    | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
    | some _ =>
      rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
      exact ⟨fun ht => checkTrueArmCounted_inline_wp hNext t lsMid hc.1 hEnv (hwp.1 ht),
        fun hf => checkTrueArmCounted_inline_wp hNext e lsMid hc.2 hEnv (hwp.2 hf)⟩
  | .jump (ts := ts) j args, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    have hjT := hc.1; have hjEq : j = lsMid.length := beq_iff_eq.mp hjT; subst hjEq
    rcases ts with _ | ⟨t0, tsRest⟩; · cases hc.2
    · cases t0 with
      | bits w =>
        cases tsRest with
        | cons _ _ => cases hc.2
        | nil =>
          rcases args with ⟨nextArg, ⟨⟩⟩
          have hc2 := hc.2; dsimp only at hc2; rw [Bool.and_eq_true] at hc2
          have hw : w = if is32 then 32 else 64 := beq_iff_eq.mp hc2.1
          subst hw
          cases is32 with
          | true =>
            dsimp only [inlineJumpTarget]; rw [ite_eq_left hjT]; simp only [↓reduceIte, ↓reduceDIte]
            rw [denote_jump_eq, denoteArgs_singleton_eq] at hwp
            have hLk : lookupL (lsMid ++ ⟨[if true = true then i32 else i64], JLoop⟩ :: lsOuter)
                [Ty.bits (if true = true then 32 else 64)] lsMid.length = some JLoop := by
              rw [lookupL_append_drop]; dsimp only [lookupL, listGet?]; exact castListTy_self _ _
            cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) nextArg with
            | none => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
            | some nextA =>
              rw [hLk, hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp; dsimp only [vals] at hwp
              have hInc := matchInc1Ext_correct (argToSym_correct hEnv nextArg hda) hc2.2
              have hJVal : JLoop (incLoopVal true iVal, ()) m := by
                rw [sigma_val_eq hInc] at hwp; exact hwp
              refine denote_letBindTup_wp (ts := [i32]) (nextArg, ()) []
                (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) _ _ m (by rw [denoteArgs_singleton_eq, hda]) ?_
              have hSh := denote_shiftTFlat Val Cont (shiftLabelsTFlat 0 lsMid.length nextBody)
                [⟨i32, nextA.val⟩] (vsLocal ++ [⟨if true = true then i32 else i64, iVal⟩])
                vsOuter (lsMid ++ lsTgtTail)
              rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
              rw [List.append_assoc, List.singleton_append, List.singleton_append] at hSh
              dsimp only [vals, pushTup]; rw [List.nil_append, hSh]
              rw [show (⟨i32, nextA.val⟩ : (t : Ty) × Val t) =
                  ⟨if true = true then i32 else i64, incLoopVal true iVal⟩ from hInc]
              have hShL := denote_shiftLabelsTFlat Val Cont nextBody
                (⟨if true = true then i32 else i64, incLoopVal true iVal⟩ :: vsOuter) []
                lsMid lsTgtTail
              rw [List.length_nil, List.nil_append, List.nil_append] at hShL
              rw [List.singleton_append, hShL]; exact hNext m hJVal
          | false =>
            dsimp only [inlineJumpTarget]
            rw [ite_eq_left hjT]; simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
            rw [denote_jump_eq, denoteArgs_singleton_eq] at hwp
            have hLk : lookupL (lsMid ++ ⟨[if false = true then i32 else i64], JLoop⟩ :: lsOuter)
                [Ty.bits (if false = true then 32 else 64)] lsMid.length = some JLoop := by
              rw [lookupL_append_drop]; dsimp only [lookupL, listGet?]; exact castListTy_self _ _
            cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) nextArg with
            | none => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
            | some nextA =>
              rw [hLk, hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp; dsimp only [vals] at hwp
              have hInc := matchInc1Ext_correct (argToSym_correct hEnv nextArg hda) hc2.2
              have hJVal : JLoop (incLoopVal false iVal, ()) m := by
                rw [sigma_val_eq hInc] at hwp; exact hwp
              refine denote_letBindTup_wp (ts := [i64]) (nextArg, ()) []
                (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) _ _ m (by rw [denoteArgs_singleton_eq, hda]) ?_
              have hSh := denote_shiftTFlat Val Cont (shiftLabelsTFlat 0 lsMid.length nextBody)
                [⟨i64, nextA.val⟩] (vsLocal ++ [⟨if false = true then i32 else i64, iVal⟩])
                vsOuter (lsMid ++ lsTgtTail)
              rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
              rw [List.append_assoc, List.singleton_append, List.singleton_append] at hSh
              dsimp only [vals, pushTup]; rw [List.nil_append, hSh]
              rw [show (⟨i64, nextA.val⟩ : (t : Ty) × Val t) =
                  ⟨if false = true then i32 else i64, incLoopVal false iVal⟩ from hInc]
              have hShL := denote_shiftLabelsTFlat Val Cont nextBody
                (⟨if false = true then i32 else i64, incLoopVal false iVal⟩ :: vsOuter) []
                lsMid lsTgtTail
              rw [List.length_nil, List.nil_append, List.nil_append] at hShL
              rw [List.singleton_append, hShL]; exact hNext m hJVal
      | bool | float _ | pair _ _ => cases hc.2
  | .group (sig := [ts1]) (.cons b1 .nil) k, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    change (zpJumps 0 b1 == 0 &&
      checkTrueArmCounted is32 (env ++ (ts1.map fun _ => .other).toArray) (lsMid.length + 1) b1 &&
      checkJoinEntry0 is32 env (lsMid.length + 1) k) = true at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    let vsAll := vsLocal ++ ⟨if is32 then i32 else i64, iVal⟩ :: vsOuter
    let lsSrc := lsMid ++ ⟨[if is32 then i32 else i64], JLoop⟩ :: lsOuter
    let lsTgt := lsMid ++ lsTgtTail
    let b1' := inlineJumpTarget nextBody (if is32 then i32 else i64) (lsMid.length + 1)
      (vsLocal.length + ts1.length) b1
    let k' := inlineJumpTarget nextBody (if is32 then i32 else i64)
      (lsMid.length + 1) vsLocal.length k
    change wp Γ Q X (denote Val Cont (.group (sig := [ts1]) (.cons b1' .nil) k') vsAll lsTgt) m
    let bodies1 : Tup Cont [ts1] → Blocks Val Cont rs [ts1] :=
      fun Js => denoteB Val Cont (.cons b1 .nil) vsAll (pushTup Js lsSrc)
    let bodies2 : Tup Cont [ts1] → Blocks Val Cont rs [ts1] :=
      fun Js => denoteB Val Cont (.cons b1' .nil) vsAll (pushTup Js lsTgt)
    have hG := ctx_diagV_of_vs (vs := vsAll)
    have hD1 := ctx_monoD_of_ls (ls := lsSrc); have hD2 := ctx_monoD_of_ls (ls := lsTgt)
    have hRV := ctxRel_refl_vs (vs := vsAll)
    have hRL1 := ctxRel_refl_ls (ls := lsSrc); have hRL2 := ctxRel_refl_ls (ls := lsTgt)
    have hWfB1 (Js₁ Js₂ : Tup Cont [ts1]) :=
      denoteB_wf (@TBlocks.cons rs ts1 [] b1 .nil) hRV (ctxRel_pushTup Js₁ Js₂ hRL1)
    have hWfB2 (Js₁ Js₂ : Tup Cont [ts1]) :=
      denoteB_wf (@TBlocks.cons rs ts1 [] b1' .nil) hRV (ctxRel_pushTup Js₁ Js₂ hRL2)
    rw [denote_group_eq] at hwp ⊢
    rw [wp_group_iff hG hD1 hWfB1
      (fun Js₁ Js₂ => denote_wf k hRV (ctxRel_pushTup Js₁ Js₂ hRL1))] at hwp
    rw [wp_group_iff hG hD2 hWfB2 (fun Js₁ Js₂ => denote_wf k' hRV (ctxRel_pushTup Js₁ Js₂ hRL2))]
    let K1 : Cont ts1 := (lfp Γ Q X bodies1).fst; let K2 : Cont ts1 := (lfp Γ Q X bodies2).fst
    have hPush1 : pushTup (lfp Γ Q X bodies1) lsSrc = ⟨ts1, K1⟩ :: lsSrc := by
      cases hEq : lfp Γ Q X bodies1 with | mk jl u => cases u; dsimp only [K1]; rw [hEq]; rfl
    have hPush2 : pushTup (lfp Γ Q X bodies2) lsTgt = ⟨ts1, K2⟩ :: lsTgt := by
      cases hEq : lfp Γ Q X bodies2 with | mk jl u => cases u; dsimp only [K2]; rw [hEq]; rfl
    have hCl2 := lfp_closed (Γ := Γ) (Q := Q) (X := X) hG hD2 hWfB2
    rw [closed_iff] at hCl2
    have hCl12 : Closed Γ Q X (bodies1 (K2, ())) (K2, ()) := by
      rw [closed_iff]; intro _ i xs1 m1 hb1
      cases i with
      | there j => exact nomatch j
      | here =>
        change wp Γ Q X (denote Val Cont b1 (pushTup xs1 vsAll)
          (pushTup (as := [ts1]) (K2, ()) lsSrc)) m1 at hb1
        have hEnv1 := symExtEnvMatch_push_other hEnv (ts := ts1) xs1 (ts1.map fun _ => .other)
          (by rw [List.length_map]) (fun _ hs => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; rfl)
        have hb1' := checkTrueArmCounted_inline_wp hNext b1 (⟨ts1, K2⟩ :: lsMid) hc.1.2 hEnv1
          (by rw [← pushTup_append_assoc]; exact hb1)
        rw [List.length_cons, pushTup_length] at hb1'
        exact hCl2 .here xs1 m1 (by
          change wp Γ Q X (denote Val Cont b1' (pushTup xs1 vsAll)
            (pushTup (lfp Γ Q X bodies2) lsTgt)) m1
          rw [hPush2]; dsimp only [vsAll, lsTgt]; rw [pushTup_append_assoc]; exact hb1')
    rw [hPush1] at hwp; rw [hPush2]
    exact checkJoinEntry0_inline_wp hNext k (fun xs1 m1 hj => lfp_le hCl12 .here xs1 m1 hj) lsMid
      hc.2 hEnv hwp
  | .group .nil _, _, _, _, _, hc, _, _ | .group (.cons _ (.cons _ _)) _, _, _, _, _, hc, _, _
  | .roAddr _ _, _, _, _, _, hc, _, _ | .fnAddr _ _, _, _, _, _, hc, _, _
  | .call _ _ _ _ _, _, _, _, _, hc, _, _ | .callInd _ _ _ _, _, _, _, _, hc, _, _
  | .ret _, _, _, _, _, hc, _, _
  | .exit _ _, _, _, _, _, hc, _, _ | .hlt, _, _, _, _, hc, _, _ => by
    change false = true at hc; cases hc

private def mkFBLt : (is32 : Bool) → Arg K (if is32 then i32 else i64) → FillBound
  | true, b => .b32 true b
  | false, b => .b64 true b

private theorem stripJnzFalse_of_cmpFalse {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {iVal : Val (if is32 then i32 else i64)}
    {bnd : Arg K (if is32 then i32 else i64)} {bndA : Arg Val (if is32 then i32 else i64)}
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hCmp : ¬ cmpBoundOk is32 true iVal bndA.val) :
    (body : TFlat rs) → {env : Array SymExt} → {vsLocal : List ((t : Ty) × Val t)} → {m : Mem 64} →
    SymExtEnvMatch vsOuter is32 iVal vsLocal env →
    matchCountedBody is32 env body = some (mkFBLt is32 bnd) →
    wp Γ Q X (denote Val Cont body (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) ls) m →
    wp Γ Q X (denote Val Cont (stripJnzFalse body) (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) ls) m
  | .let_ op k, env, vsLocal, m, hEnv, hm, hwp => by
    dsimp only [matchCountedBody] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      dsimp only [stripJnzFalse]; rw [denote_let_eq] at hwp ⊢
      cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_let] at hwp ⊢
        exact evalSymOpExt_wp_mono hEnv op hda (fun res hm' hr => by
          rw [pushTup_append_assoc] at hr ⊢
          exact stripJnzFalse_of_cmpFalse hBnd hCmp k hm' hm hr) hwp
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz c t e, env, vsLocal, m, hEnv, hm, hwp => by
    dsimp only [matchCountedBody] at hm
    by_cases hcj : (countJumpTarget 0 t == 1 && checkTrueArmCounted is32 env 0 t) = true
    · rw [ite_eq_left hcj] at hm
      rw [denote_jnz_eq] at hwp
      cases hdc : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) c with
      | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some cA =>
        rw [hdc] at hwp; dsimp only at hwp; rw [wp_jnz] at hwp
        have hRel := argToSym_correct hEnv c hdc
        cases hc : argToSym is32 env c <;> rw [hc] at hm hRel <;> dsimp only at hm <;>
          first
          | cases hm
          | (cases is32 <;> dsimp only [mkFBLt] at hm <;> cases hm <;>
              (rcases hRel with ⟨_, bndA', hBnd', hCEq⟩; rw [hBnd] at hBnd'; cases hBnd'
               dsimp only [stripJnzFalse]
               exact hwp.2 (Bool.eq_false_iff.mpr (by
                 dsimp only [cmpBoundOk] at hCmp; rw [sigma_val_eq hCEq]; exact hCmp))))
    · rw [ite_eq_right hcj] at hm; cases hm
  | .roAddr _ _, _, _, _, _, hm, _ | .fnAddr _ _, _, _, _, _, hm, _
  | .load _ _ _, _, _, _, _, hm, _ | .store _ _ _, _, _, _, _, hm, _
  | .call _ _ _ _ _, _, _, _, _, hm, _ | .callInd _ _ _ _, _, _, _, _, hm, _
  | .jump _ _, _, _, _, _, hm, _
  | .ret _, _, _, _, _, hm, _ | .exit _ _, _, _, _, _, hm, _
  | .hlt, _, _, _, _, hm, _ | .group _ _, _, _, _, _, hm, _ => by
    dsimp only [matchCountedBody] at hm; cases hm

private theorem replaceJnzFalseWithExit_hdr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {iVal : Val (if is32 then i32 else i64)}
    {bnd : Arg K (if is32 then i32 else i64)} {bndA : Arg Val (if is32 then i32 else i64)}
    {J1 J2 JExit : Cont [if is32 then i32 else i64]} {m : Mem 64}
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hExit : ¬ cmpBoundOk is32 true iVal bndA.val → JExit (iVal, ()) m)
    (hTrue : cmpBoundOk is32 true iVal bndA.val →
      ∀ m', J1 (incLoopVal is32 iVal, ()) m' → J2 (incLoopVal is32 iVal, ()) m') :
    (body : TFlat rs) → {env : Array SymExt} → {vsLocal : List ((t : Ty) × Val t)} →
    SymExtEnvMatch vsOuter is32 iVal vsLocal env →
    matchCountedBody is32 env body = some (mkFBLt is32 bnd) →
    wp Γ Q X (denote Val Cont body (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
      (⟨[if is32 then i32 else i64], J1⟩ :: lsOuter)) m →
    wp Γ Q X (denote Val Cont
      (replaceJnzFalseWithExit (if is32 then i32 else i64) 1 vsLocal.length body)
      (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
      (⟨[if is32 then i32 else i64], J2⟩ :: ⟨[if is32 then i32 else i64], JExit⟩ :: lsOuter)) m
  | .let_ (ts := ts) op k, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchCountedBody] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      dsimp only [replaceJnzFalseWithExit]; rw [denote_let_eq] at hwp ⊢
      cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_let] at hwp ⊢
        exact evalSymOpExt_wp_mono hEnv op hda (fun res hm' hr => by
          rw [pushTup_append_assoc] at hr ⊢
          have hRec := replaceJnzFalseWithExit_hdr_wp hBnd hExit hTrue k hm' hm hr
          rwa [pushTup_length] at hRec) hwp
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz c t e, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchCountedBody] at hm
    by_cases hArm : (countJumpTarget 0 t == 1 && checkTrueArmCounted is32 env 0 t) = true
    · rw [ite_eq_left hArm] at hm; rw [Bool.and_eq_true] at hArm
      dsimp only [replaceJnzFalseWithExit]; rw [denote_jnz_eq] at hwp ⊢
      cases hdc : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) c with
      | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some cA =>
        rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
        have hRel := argToSym_correct hEnv c hdc
        have hCmpIff : (cA.val = true) ↔ cmpBoundOk is32 true iVal bndA.val := by
          cases hc : argToSym is32 env c <;> rw [hc] at hm hRel <;> dsimp only at hm <;>
            first
            | cases hm
            | (cases is32 <;> dsimp only [mkFBLt] at hm <;> cases hm <;>
                (rcases hRel with ⟨_, bndA', hBnd', hEq⟩; rw [hBnd] at hBnd'; cases hBnd'
                 have hv := sigma_val_eq hEq; dsimp only [cmpBoundOk, loopVal32, loopVal64] at hv ⊢
                 rw [hv]; rfl))
        constructor
        · intro ht
          exact checkTrueArmCounted_imp_wp (hTrue (hCmpIff.mp ht)) t [] hArm.2 hEnv (hwp.1 ht)
        · intro hf
          have hCmpF : ¬ cmpBoundOk is32 true iVal bndA.val := fun h => by
            have := hCmpIff.mpr h; rw [hf] at this; cases this
          rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_1]
          have hV : denoteArg (vsLocal ++ ⟨if is32 then i32 else i64, iVal⟩ :: vsOuter)
              (.var vsLocal.length : Arg K (if is32 then i32 else i64)) = some (.var iVal) := by
            dsimp only [denoteArg, lookupV]
            rw [listGet?_append_drop vsLocal _ vsLocal.length (Nat.le_refl _), Nat.sub_self,
              listGet?_cons_zero_eq]; dsimp only; rw [PassFlatKit.castTy_self]
          rw [hV]; dsimp only; rw [wp_jump]; exact hExit hCmpF
    · rw [ite_eq_right hArm] at hm; cases hm
  | .roAddr _ _, _, _, _, hm, _ | .fnAddr _ _, _, _, _, hm, _
  | .load _ _ _, _, _, _, hm, _ | .store _ _ _, _, _, _, hm, _
  | .call _ _ _ _ _, _, _, _, hm, _ | .callInd _ _ _ _, _, _, _, hm, _
  | .jump _ _, _, _, _, hm, _
  | .ret _, _, _, _, hm, _ | .exit _ _, _, _, _, hm, _
  | .hlt, _, _, _, hm, _ | .group _ _, _, _, _, hm, _ => by
    dsimp only [matchCountedBody] at hm; cases hm

private theorem replaceJnzFalseWithExit_inline_hdr_wp {Γ : Env} {rs : List Ty} {Q : Post rs}
    {X : XPost} {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {iVal : Val (if is32 then i32 else i64)}
    {bnd : Arg K (if is32 then i32 else i64)} {bndA : Arg Val (if is32 then i32 else i64)}
    {nextBody : TFlat rs} {JLoop JTail JExit : Cont [if is32 then i32 else i64]} {m : Mem 64}
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hExit : ¬ cmpBoundOk is32 true iVal bndA.val → JExit (iVal, ()) m)
    (hNext : cmpBoundOk is32 true iVal bndA.val → ∀ m', JLoop (incLoopVal is32 iVal, ()) m' →
      wp Γ Q X (denote Val Cont nextBody
        (⟨if is32 then i32 else i64, incLoopVal is32 iVal⟩ :: vsOuter)
        (⟨[if is32 then i32 else i64], JTail⟩ ::
          ⟨[if is32 then i32 else i64], JExit⟩ :: lsOuter)) m') :
    (body : TFlat rs) → {env : Array SymExt} → {vsLocal : List ((t : Ty) × Val t)} →
    SymExtEnvMatch vsOuter is32 iVal vsLocal env →
    matchCountedBody is32 env body = some (mkFBLt is32 bnd) →
    wp Γ Q X (denote Val Cont body (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
      (⟨[if is32 then i32 else i64], JLoop⟩ :: lsOuter)) m →
    wp Γ Q X (denote Val Cont
      (inlineJumpTarget nextBody (if is32 then i32 else i64) 0 vsLocal.length
        (replaceJnzFalseWithExit (if is32 then i32 else i64) 1 vsLocal.length body))
      (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
      (⟨[if is32 then i32 else i64], JTail⟩ :: ⟨[if is32 then i32 else i64], JExit⟩ :: lsOuter)) m
  | .let_ (ts := ts) op k, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchCountedBody] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      dsimp only [replaceJnzFalseWithExit, inlineJumpTarget]; rw [denote_let_eq] at hwp ⊢
      cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_let] at hwp ⊢
        exact evalSymOpExt_wp_mono hEnv op hda (fun res hm' hr => by
          rw [pushTup_append_assoc] at hr ⊢
          have hRec := replaceJnzFalseWithExit_inline_hdr_wp hBnd hExit hNext k hm' hm hr
          rwa [pushTup_length] at hRec) hwp
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz c t e, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchCountedBody] at hm
    by_cases hArm : (countJumpTarget 0 t == 1 && checkTrueArmCounted is32 env 0 t) = true
    · rw [ite_eq_left hArm] at hm; rw [Bool.and_eq_true] at hArm
      dsimp only [replaceJnzFalseWithExit, inlineJumpTarget]; rw [denote_jnz_eq] at hwp ⊢
      cases hdc : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) c with
      | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some cA =>
        rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
        have hRel := argToSym_correct hEnv c hdc
        have hCmpIff : (cA.val = true) ↔ cmpBoundOk is32 true iVal bndA.val := by
          cases hc : argToSym is32 env c <;> rw [hc] at hm hRel <;> dsimp only at hm <;>
            first
            | cases hm
            | (cases is32 <;> dsimp only [mkFBLt] at hm <;> cases hm <;>
                (rcases hRel with ⟨_, bndA', hBnd', hEq⟩; rw [hBnd] at hBnd'; cases hBnd'
                 have hv := sigma_val_eq hEq; dsimp only [cmpBoundOk, loopVal32, loopVal64] at hv ⊢
                 rw [hv]; rfl))
        constructor
        · intro ht
          exact checkTrueArmCounted_inline_wp (hNext (hCmpIff.mp ht)) t [] hArm.2 hEnv (hwp.1 ht)
        · intro hf
          have hCmpF : ¬ cmpBoundOk is32 true iVal bndA.val := fun h => by
            have := hCmpIff.mpr h; rw [hf] at this; cases this
          rw [ite_eq_right (by decide), denote_jump_eq, denoteArgs_singleton_eq, lookupL_1]
          have hV : denoteArg (vsLocal ++ ⟨if is32 then i32 else i64, iVal⟩ :: vsOuter)
              (.var vsLocal.length : Arg K (if is32 then i32 else i64)) = some (.var iVal) := by
            dsimp only [denoteArg, lookupV]
            rw [listGet?_append_drop vsLocal _ vsLocal.length (Nat.le_refl _), Nat.sub_self,
              listGet?_cons_zero_eq]; dsimp only; rw [PassFlatKit.castTy_self]
          rw [hV]; dsimp only; rw [wp_jump]; exact hExit hCmpF
    · rw [ite_eq_right hArm] at hm; cases hm
  | .roAddr _ _, _, _, _, hm, _ | .fnAddr _ _, _, _, _, hm, _
  | .load _ _ _, _, _, _, hm, _ | .store _ _ _, _, _, _, hm, _
  | .call _ _ _ _ _, _, _, _, hm, _ | .callInd _ _ _ _, _, _, _, hm, _
  | .jump _ _, _, _, _, hm, _
  | .ret _, _, _, _, hm, _ | .exit _ _, _, _, _, hm, _
  | .hlt, _, _, _, hm, _ | .group _ _, _, _, _, hm, _ => by
    dsimp only [matchCountedBody] at hm; cases hm

private theorem matchCountedBody_bnd_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {is32 : Bool} {bnd : Arg K (if is32 then i32 else i64)} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array SymExt} →
    SymExtEnvWf GOuter GLocal env →
    tf.wfCheck (GLocal ++ (if is32 then i32 else i64) :: GOuter) D = true →
    matchCountedBody is32 env tf = some (mkFBLt is32 bnd) →
    checkArg GOuter (if is32 then i32 else i64) bnd = true
  | .let_ op k, GLocal, env, hwf, htf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at htf; dsimp only [matchCountedBody] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      have hk := htf.2; rw [pushTypes_append] at hk
      exact matchCountedBody_bnd_wf k (evalSymOpExt_wf hwf op htf.1) hk hm
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz c t _, _, env, hwf, htf, hm => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    dsimp only [matchCountedBody] at hm
    by_cases hcj : (countJumpTarget 0 t == 1 && checkTrueArmCounted is32 env 0 t) = true
    · rw [ite_eq_left hcj] at hm
      have hcb := argToSym_wf hwf htf.1.1
      cases hc : argToSym is32 env c <;> rw [hc] at hm hcb <;> dsimp only at hm <;>
        first
        | cases hm
        | (cases is32 <;> dsimp only [mkFBLt] at hm <;> cases hm <;> exact hcb)
    · rw [ite_eq_right hcj] at hm; cases hm
  | .roAddr _ _, _, _, _, _, hm | .fnAddr _ _, _, _, _, _, hm
  | .load _ _ _, _, _, _, _, hm | .store _ _ _, _, _, _, _, hm
  | .call _ _ _ _ _, _, _, _, _, hm | .callInd _ _ _ _, _, _, _, _, hm
  | .jump _ _, _, _, _, _, hm
  | .ret _, _, _, _, _, hm | .exit _ _, _, _, _, _, hm
  | .hlt, _, _, _, _, hm | .group _ _, _, _, _, _, hm => by
    dsimp only [matchCountedBody] at hm; cases hm

private def toNatIV : (is32 : Bool) → Val (if is32 then i32 else i64) → Nat
  | true, v => v.toNat
  | false, v => v.toNat

private def castIVBits :
    (is32 : Bool) → Val (if is32 then i32 else i64) → BitVec (if is32 then 32 else 64)
  | true, v => v
  | false, v => v

private theorem tryPeelSwitchPrefix_wp_case {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes GOuter vs) {is32 : Bool}
    {initArg bnd : Arg K (if is32 then i32 else i64)}
    {initVal : Val (if is32 then i32 else i64)} {maxLo peelK : Nat} {body : TFlat rs} {m : Mem 64}
    (hFlsJ0 : zpJumps 0 (stripJnzFalse body) = 0)
    (hwf1 : body.wfCheck ((if is32 then i32 else i64) :: GOuter)
      ([if is32 then i32 else i64] :: DOuter) = true)
    (hm : matchCountedBody is32 #[] body = some (mkFBLt is32 bnd))
    (hdInit : ∃ initA, denoteArg vs initArg = some initA ∧ initA.val = initVal)
    (hMaxLo : maxLo = toNatIV is32 initVal + peelK)
    (hLtW : maxLo < 2 ^ (if is32 then 32 else 64))
    (hwp : wp Γ Q X (denote Val Cont
      (.group (sig := [[if is32 then i32 else i64]]) (.cons body .nil)
        (.jump (ts := [if is32 then i32 else i64]) 0 (initArg, ()))) vs ls) m) :
    let ivTy := if is32 then i32 else i64
    let w := if is32 then 32 else 64
    let bodyExit := replaceJnzFalseWithExit ivTy 1 0 body
    wp Γ Q X (denote Val Cont
      (.group (sig := [[ivTy]]) (.cons (stripJnzFalse body) .nil)
        (.group (sig := [[ivTy]]) (.cons (specIvGeConst w maxLo 0 bodyExit) .nil)
          (letBindTup (ts := [ivTy]) (.imm initVal, ()) 0
            (mkPeelPrefixChain bodyExit ivTy peelK)))) vs ls) m := by
  intro ivTy w bodyExit
  have hBndWf : checkArg GOuter ivTy bnd = true :=
    matchCountedBody_bnd_wf (GOuter := GOuter) (GLocal := []) (D := [ivTy] :: DOuter)
      (is32 := is32) body ⟨rfl, fun _ h => by cases h⟩ hwf1 hm
  obtain ⟨bndA, hdBnd⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hBndWf)
  obtain ⟨initA, hdInitA, hInitVal⟩ := hdInit
  have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
  have hRV := ctxRel_refl_vs (vs := vs); have hRL := ctxRel_refl_ls (ls := ls)
  let bodiesOrig : Tup Cont [[ivTy]] → Blocks Val Cont rs [[ivTy]] :=
    fun Js => denoteB Val Cont (.cons body .nil) vs (pushTup Js ls)
  have hWfOrig (Js₁ Js₂ : Tup Cont [[ivTy]]) :=
    denoteB_wf (@TBlocks.cons rs [ivTy] [] body .nil) hRV (ctxRel_pushTup Js₁ Js₂ hRL)
  rw [denote_group_eq] at hwp
  rw [wp_group_iff hG hD hWfOrig (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := [ivTy]) 0 (initArg, ())) hRV (ctxRel_pushTup Js₁ Js₂ hRL))] at hwp
  let JLoop : Cont [ivTy] := (lfp Γ Q X bodiesOrig).fst
  have hPushOrig : pushTup (lfp Γ Q X bodiesOrig) ls = ⟨[ivTy], JLoop⟩ :: ls := by
    cases hEq : lfp Γ Q X bodiesOrig with | mk jl u => cases u; dsimp only [JLoop]; rw [hEq]; rfl
  have hJInit : JLoop (initVal, ()) m := by
    rw [hPushOrig, denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hdInitA] at hwp
    dsimp only at hwp; rw [wp_jump] at hwp; dsimp only [vals] at hwp; rw [hInitVal] at hwp
    exact hwp
  have hUnrollLoop (i' : Val ivTy) (m' : Mem 64) (hJ : JLoop (i', ()) m') :
      wp Γ Q X (denote Val Cont body (⟨ivTy, i'⟩ :: vs) (⟨[ivTy], JLoop⟩ :: ls)) m' := by
    have hU := lfp_unroll_single hG hD hWfOrig (i', ()) m' hJ
    change wp Γ Q X ((denoteB Val Cont (@TBlocks.cons rs [ivTy] [] body .nil) vs
      (pushTup (lfp Γ Q X bodiesOrig) ls)).get .here (i', ())) m' at hU
    rwa [hPushOrig, denoteB_cons_eq] at hU
  let exitBlk := stripJnzFalse body
  let bodiesExit : Tup Cont [[ivTy]] → Blocks Val Cont rs [[ivTy]] :=
    fun Js => denoteB Val Cont (.cons exitBlk .nil) vs (pushTup Js ls)
  have hWfExit (Js₁ Js₂ : Tup Cont [[ivTy]]) :=
    denoteB_wf (@TBlocks.cons rs [ivTy] [] exitBlk .nil) hRV (ctxRel_pushTup Js₁ Js₂ hRL)
  let tailBlk := specIvGeConst w maxLo 0 bodyExit
  let entryT :=
    letBindTup (ts := [ivTy]) (.imm initVal, ()) 0 (mkPeelPrefixChain bodyExit ivTy peelK)
  let innerG : TFlat rs := .group (sig := [[ivTy]]) (.cons tailBlk .nil) entryT
  rw [denote_group_eq]
  rw [wp_group_iff hG hD hWfExit (fun Js₁ Js₂ =>
    denote_wf innerG hRV (ctxRel_pushTup Js₁ Js₂ hRL))]
  let JExit : Cont [ivTy] := (lfp Γ Q X bodiesExit).fst
  have hPushExit : pushTup (lfp Γ Q X bodiesExit) ls = ⟨[ivTy], JExit⟩ :: ls := by
    cases hEq : lfp Γ Q X bodiesExit with | mk jl u => cases u; dsimp only [JExit]; rw [hEq]; rfl
  have hExitClosed (i' : Val ivTy) (m' : Mem 64) (JAny : Cont [ivTy])
      (hFls : wp Γ Q X (denote Val Cont exitBlk (⟨ivTy, i'⟩ :: vs) (⟨[ivTy], JAny⟩ :: ls)) m') :
      JExit (i', ()) m' := by
    have hCl := lfp_closed (Γ := Γ) (Q := Q) (X := X) hG hD hWfExit
    rw [closed_iff] at hCl
    refine hCl .here (i', ()) m' ?_
    change wp Γ Q X (denote Val Cont exitBlk (⟨ivTy, i'⟩ :: vs)
      (pushTup (lfp Γ Q X bodiesExit) ls)) m'
    rw [hPushExit]
    have hU1 := denote_unshiftLabelsTFlat Val Cont JAny exitBlk (⟨ivTy, i'⟩ :: vs) [] ls hFlsJ0
    have hU2 := denote_unshiftLabelsTFlat Val Cont JExit exitBlk (⟨ivTy, i'⟩ :: vs) [] ls hFlsJ0
    dsimp only [List.length, List.nil_append] at hU1 hU2
    rw [← hU2, hU1]; exact hFls
  rw [hPushExit]; dsimp only [innerG]
  let ls1 := ⟨[ivTy], JExit⟩ :: ls
  have hD1 := ctx_monoD_of_ls (ls := ls1); have hRL1 := ctxRel_refl_ls (ls := ls1)
  let bodiesTail : Tup Cont [[ivTy]] → Blocks Val Cont rs [[ivTy]] :=
    fun Js => denoteB Val Cont (.cons tailBlk .nil) vs (pushTup Js ls1)
  have hWfTail (Js₁ Js₂ : Tup Cont [[ivTy]]) :=
    denoteB_wf (@TBlocks.cons rs [ivTy] [] tailBlk .nil) hRV (ctxRel_pushTup Js₁ Js₂ hRL1)
  rw [denote_group_eq]
  rw [wp_group_iff hG hD1 hWfTail (fun Js₁ Js₂ =>
    denote_wf entryT hRV (ctxRel_pushTup Js₁ Js₂ hRL1))]
  let JTail : Cont [ivTy] := (lfp Γ Q X bodiesTail).fst
  have hPushTail : pushTup (lfp Γ Q X bodiesTail) ls1 = ⟨[ivTy], JTail⟩ :: ls1 := by
    cases hEq : lfp Γ Q X bodiesTail with | mk jl u => cases u; dsimp only [JTail]; rw [hEq]; rfl
  have hTailClosed (i' : Val ivTy) (m' : Mem 64)
      (hb : wp Γ Q X (denote Val Cont tailBlk (⟨ivTy, i'⟩ :: vs) (⟨[ivTy], JTail⟩ :: ls1)) m') :
      JTail (i', ()) m' := by
    have hCl := lfp_closed (Γ := Γ) (Q := Q) (X := X) hG hD1 hWfTail
    rw [closed_iff] at hCl
    refine hCl .here (i', ()) m' ?_
    change wp Γ Q X (denote Val Cont tailBlk (⟨ivTy, i'⟩ :: vs)
      (pushTup (lfp Γ Q X bodiesTail) ls1)) m'
    rwa [hPushTail]
  let JPred : Cont [ivTy] := fun xs m' => maxLo ≤ toNatIV is32 xs.1 → JTail xs m'
  have hClPred : Closed Γ Q X (bodiesOrig (JPred, ())) (JPred, ()) := by
    rw [closed_iff]; intro _ i xs m' hBody
    cases i with
    | there j => exact nomatch j
    | here =>
      rcases xs with ⟨i', ⟨⟩⟩; intro hLo
      change wp Γ Q X (denote Val Cont body (⟨ivTy, i'⟩ :: vs) (⟨[ivTy], JPred⟩ :: ls)) m' at hBody
      refine hTailClosed i' m' ?_
      have hIvLk : lookupV (⟨ivTy, i'⟩ :: vs) (.bits w) 0 = some (castIVBits is32 i') := by
        cases is32 <;>
          (dsimp only [lookupV, listGet?, ivTy, w, castIVBits]; exact PassFlatKit.castTy_self _ _)
      have hLo' : maxLo ≤ (castIVBits is32 i').toNat := by
        cases is32 <;> exact hLo
      refine specIvGeConst_wp w maxLo hLo' bodyExit 0 (⟨ivTy, i'⟩ :: vs)
        (⟨[ivTy], JTail⟩ :: ls1) (⟨[ivTy], JTail⟩ :: ls1) hIvLk (labelLe_refl _) Q X m' ?_
      refine replaceJnzFalseWithExit_hdr_wp (J1 := JPred) (J2 := JTail) (JExit := JExit)
        hdBnd (fun hCmpF => ?_) (fun hCmpT m'' hJP => ?_) body symExtEnvMatch_empty hm hBody
      · exact hExitClosed i' m' JPred (stripJnzFalse_of_cmpFalse hdBnd hCmpF body
          symExtEnvMatch_empty hm hBody)
      · refine hJP ?_
        cases is32 with
        | true =>
          have hLt : i'.toNat < bndA.val.toNat := BitVec.lt_def.mp (of_decide_eq_true hCmpT)
          have hSLt : i'.toNat + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt hLt bndA.val.isLt
          dsimp only [toNatIV, incLoopVal] at hLo ⊢
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 1) (by decide),
            Nat.mod_eq_of_lt hSLt]; omega
        | false =>
          have hLt : i'.toNat < bndA.val.toNat := BitVec.lt_def.mp (of_decide_eq_true hCmpT)
          have hSLt : i'.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hLt bndA.val.isLt
          dsimp only [toNatIV, incLoopVal] at hLo ⊢
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 1) (by decide),
            Nat.mod_eq_of_lt hSLt]; omega
  have hTailOfLoop : ∀ i' m', JLoop (i', ()) m' → maxLo ≤ toNatIV is32 i' → JTail (i', ()) m' :=
    fun i' m' hJL hLo => lfp_le hClPred .here (i', ()) m' hJL hLo
  have hChainWp : ∀ (k : Nat) (iCur : Val ivTy) (mCur : Mem 64),
      toNatIV is32 iCur + k = maxLo → JLoop (iCur, ()) mCur →
      wp Γ Q X (denote Val Cont (mkPeelPrefixChain bodyExit ivTy k)
        (⟨ivTy, iCur⟩ :: vs) (⟨[ivTy], JTail⟩ :: ls1)) mCur := by
    intro k
    induction k with
    | zero =>
      intro iCur mCur hEq hJC
      dsimp only [mkPeelPrefixChain]; rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_0]
      rw [denoteArg_var0]; dsimp only; rw [wp_jump]
      exact hTailOfLoop iCur mCur hJC (by omega)
    | succ k' ih =>
      intro iCur mCur hEq hJC
      have hSrc := hUnrollLoop iCur mCur hJC
      dsimp only [mkPeelPrefixChain]
      refine replaceJnzFalseWithExit_inline_hdr_wp (JLoop := JLoop) (JTail := JTail)
        (JExit := JExit) hdBnd
        (fun hCmpF => hExitClosed iCur mCur JLoop
          (stripJnzFalse_of_cmpFalse hdBnd hCmpF body symExtEnvMatch_empty hm hSrc))
        (fun _ m'' hJN => ih (incLoopVal is32 iCur) m'' ?_ hJN) body symExtEnvMatch_empty hm hSrc
      have hSLt : toNatIV is32 iCur + 1 < 2 ^ (if is32 then 32 else 64) := by omega
      cases is32 with
      | true =>
        dsimp only [toNatIV, incLoopVal] at hEq hSLt ⊢
        simp only [↓reduceIte] at hSLt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 1) (by decide),
          Nat.mod_eq_of_lt hSLt]; omega
      | false =>
        dsimp only [toNatIV, incLoopVal] at hEq hSLt ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hSLt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 1) (by decide),
          Nat.mod_eq_of_lt hSLt]; omega
  rw [hPushTail]; dsimp only [entryT]
  refine denote_letBindTup_wp (ts := [ivTy]) (.imm initVal, ()) [] vs (⟨[ivTy], JTail⟩ :: ls1) _ m
    (valArgs := (.imm initVal, ())) (by rw [denoteArgs_singleton_eq]; rfl) ?_
  dsimp only [vals, pushTup, Arg.val]; exact hChainWp peelK initVal m hMaxLo.symm hJInit

public theorem tryPeelSwitchPrefix_wp {Γ : Env} {rs ts0 : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes GOuter vs) {cfg : ZeroPeelConfig} {cenv : ConstEnv}
    (hResolve : ∀ {t : Ty} (a : Arg K t) (v : Val t),
      resolveConstVal cenv a = some v → ∃ a', denoteArg vs a = some a' ∧ a'.val = v)
    {body k res : TFlat rs} {m : Mem 64}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hp : tryPeelSwitchPrefix cfg cenv ts0 body k = some res)
    (hwp : wp Γ Q X (denote Val Cont (.group (@TBlocks.cons rs ts0 [] body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont res vs ls) m := by
  obtain ⟨hFlsJ0, hCase⟩ := tryPeelSwitchPrefix_eq_some hp
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  rcases hCase with ⟨initArg, bnd, initVal, maxLo, peelK, rfl, rfl, hm, hRes, _, hMaxLo, hLt, rfl⟩ |
      ⟨initArg, bnd, initVal, maxLo, peelK, rfl, rfl, hm, hRes, _, hMaxLo, hLt, rfl⟩
  · exact tryPeelSwitchPrefix_wp_case (is32 := true) hCtxV hFlsJ0 hwf.1 hm
      (hResolve initArg initVal hRes) hMaxLo (hMaxLo ▸ hLt) hwp
  · exact tryPeelSwitchPrefix_wp_case (is32 := false) hCtxV hFlsJ0 hwf.1 hm
      (hResolve initArg initVal hRes) hMaxLo (hMaxLo ▸ hLt) hwp


/-! ## Section 3: Call-Closure for `tryPeelSwitchPrefix` -/

private theorem stripJnzFalse_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} : (tf : TFlat rs) →
    callsOkTF allowed exits tf → callsOkTF allowed exits (stripJnzFalse tf)
  | .let_ _ k, h => by
    dsimp only [stripJnzFalse]; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact stripJnzFalse_callsOk k h
  | .jnz _ _ _, h => by
    dsimp only [stripJnzFalse]; simp only [PassFlatKit.callsOkTF_jnz] at h; exact h.2
  | .roAddr _ _, h | .fnAddr _ _, h | .load _ _ _, h | .store _ _ _, h | .call _ _ _ _ _, h
  | .callTable _ _ _ _ _, h | .callInd _ _ _ _, h | .stackalloc _ _ _ _ _, h | .jump _ _, h
  | .ret _, h | .exit _ _, h | .hlt, h | .group _ _, h => h

private theorem replaceJnzFalseWithExit_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (ivTy : Ty) (exitL : Nat) :
    (d : Nat) → (tf : TFlat rs) → callsOkTF allowed exits tf →
    callsOkTF allowed exits (replaceJnzFalseWithExit ivTy exitL d tf)
  | d, .let_ (ts := ts) _ k, h => by
    dsimp only [replaceJnzFalseWithExit]; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact replaceJnzFalseWithExit_callsOk ivTy exitL (d + ts.length) k h
  | _, .jnz _ _ _, h => by
    dsimp only [replaceJnzFalseWithExit]
    simp only [PassFlatKit.callsOkTF_jnz, PassFlatKit.callsOkTF_jump] at h ⊢
    exact ⟨h.1, trivial⟩
  | _, .roAddr _ _, h | _, .fnAddr _ _, h | _, .load _ _ _, h | _, .store _ _ _, h
  | _, .call _ _ _ _ _, h | _, .callTable _ _ _ _ _, h | _, .callInd _ _ _ _, h
  | _, .stackalloc _ _ _ _ _, h | _, .jump _ _, h
  | _, .ret _, h | _, .exit _ _, h | _, .hlt, h | _, .group _ _, h => h

mutual
private theorem specIvGeConst_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (w lo : Nat) : (d : Nat) → (tf : TFlat rs) →
    callsOkTF allowed exits tf → callsOkTF allowed exits (specIvGeConst w lo d tf)
  | d, .let_ (ts := ts) _ k, h => by
    dsimp only [specIvGeConst]; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact specIvGeConst_callsOk w lo (d + ts.length) k h
  | d, .roAddr _ k, h | d, .fnAddr _ k, h => specIvGeConst_callsOk w lo (d + 1) k h
  | d, .load _ _ k, h => by
    dsimp only [specIvGeConst]; simp only [PassFlatKit.callsOkTF_load] at h ⊢
    exact specIvGeConst_callsOk w lo (d + 1) k h
  | d, .store _ _ k, h => by
    dsimp only [specIvGeConst]; simp only [PassFlatKit.callsOkTF_store] at h ⊢
    exact specIvGeConst_callsOk w lo d k h
  | d, .call _ bs _ k _, h => by
    dsimp only [specIvGeConst]; simp only [PassFlatKit.callsOkTF_call] at h ⊢
    exact ⟨h.1, specIvGeConst_callsOk w lo (d + bs.length) k h.2⟩
  | d, .callTable _ bs _ _ k, h => by
    dsimp only [specIvGeConst]; simp only [PassFlatKit.callsOkTF_callTable] at h ⊢
    exact ⟨h.1, specIvGeConst_callsOk w lo (d + bs.length) k h.2⟩
  | d, .callInd _ bs _ k, h => by
    dsimp only [specIvGeConst]; simp only [PassFlatKit.callsOkTF_callInd] at h ⊢
    exact specIvGeConst_callsOk w lo (d + bs.length) k h
  | d, .stackalloc _ _ ts b k, h => by
    dsimp only [specIvGeConst]; simp only [PassFlatKit.callsOkTF_stackalloc] at h ⊢
    exact ⟨specIvGeConst_callsOk w lo (d + 1) b h.1,
      specIvGeConst_callsOk w lo (d + ts.length) k h.2⟩
  | d, .jnz _ t e, h => by
    dsimp only [specIvGeConst]; simp only [PassFlatKit.callsOkTF_jnz] at h ⊢
    exact ⟨specIvGeConst_callsOk w lo d t h.1, specIvGeConst_callsOk w lo d e h.2⟩
  | _, .jump _ _, h | _, .ret _, h | _, .exit _ _, h | _, .hlt, h => h
  | d, .group bs k, h => by
    dsimp only [specIvGeConst]; simp only [PassFlatKit.callsOkTF_group] at h ⊢
    exact ⟨specIvGeConstB_callsOk w lo d bs h.1, specIvGeConst_callsOk w lo d k h.2⟩

private theorem specIvGeConstB_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (w lo : Nat) : (d : Nat) → {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    callsOkBs allowed exits bs → callsOkBs allowed exits (specIvGeConstB w lo d bs)
  | _, _, .nil, _ => trivial
  | d, _, .cons (ts := ts) b bs, h => by
    dsimp only [specIvGeConstB]; simp only [PassFlatKit.callsOkBs_cons] at h ⊢
    exact ⟨specIvGeConst_callsOk w lo (d + ts.length) b h.1, specIvGeConstB_callsOk w lo d bs h.2⟩
end

mutual
private theorem inlineJumpTarget_callsOk_loc {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    (hNext : callsOkTF allowed exits nextBody) : (targetL d : Nat) → (tf : TFlat rs) →
    callsOkTF allowed exits tf →
    callsOkTF allowed exits (inlineJumpTarget nextBody ivTy targetL d tf)
  | targetL, d, .let_ (ts := ts) _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact inlineJumpTarget_callsOk_loc nextBody ivTy hNext targetL (d + ts.length) k h
  | targetL, d, .roAddr _ k, h | targetL, d, .fnAddr _ k, h =>
    inlineJumpTarget_callsOk_loc nextBody ivTy hNext targetL (d + 1) k h
  | targetL, d, .load _ _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_load] at h ⊢
    exact inlineJumpTarget_callsOk_loc nextBody ivTy hNext targetL (d + 1) k h
  | targetL, d, .store _ _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_store] at h ⊢
    exact inlineJumpTarget_callsOk_loc nextBody ivTy hNext targetL d k h
  | targetL, d, .call _ bs _ k _, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_call] at h ⊢
    exact ⟨h.1, inlineJumpTarget_callsOk_loc nextBody ivTy hNext targetL (d + bs.length) k h.2⟩
  | targetL, d, .callTable _ bs _ _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_callTable] at h ⊢
    exact ⟨h.1, inlineJumpTarget_callsOk_loc nextBody ivTy hNext targetL (d + bs.length) k h.2⟩
  | targetL, d, .callInd _ bs _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_callInd] at h ⊢
    exact inlineJumpTarget_callsOk_loc nextBody ivTy hNext targetL (d + bs.length) k h
  | targetL, d, .stackalloc _ _ ts _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_stackalloc] at h ⊢
    exact ⟨h.1, inlineJumpTarget_callsOk_loc nextBody ivTy hNext targetL (d + ts.length) k h.2⟩
  | targetL, d, .jnz _ t e, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_jnz] at h ⊢
    exact ⟨inlineJumpTarget_callsOk_loc nextBody ivTy hNext targetL d t h.1,
      inlineJumpTarget_callsOk_loc nextBody ivTy hNext targetL d e h.2⟩
  | targetL, d, .jump (ts := ts) j _, h => by
    dsimp only [inlineJumpTarget]
    by_cases hj : (j == targetL) = true
    · rw [ite_eq_left hj]
      by_cases hts : ts = [ivTy]
      · rw [dite_eq_left hts]
        exact letBindTup_callsOk _ 0
          (callsOk_shiftTFlat 1 (d + 1) _ (callsOk_shiftLabelsTFlat 0 targetL nextBody hNext))
      · rw [dite_eq_right hts]; exact h
    · rw [ite_eq_right hj]; exact h
  | _, _, .ret _, h | _, _, .exit _ _, h | _, _, .hlt, h => h
  | targetL, d, .group (sig := sig) bs k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_group] at h ⊢
    exact ⟨inlineJumpTargetB_callsOk_loc nextBody ivTy hNext (targetL + sig.length) d bs h.1,
      inlineJumpTarget_callsOk_loc nextBody ivTy hNext (targetL + sig.length) d k h.2⟩

private theorem inlineJumpTargetB_callsOk_loc {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    (hNext : callsOkTF allowed exits nextBody) :
    (targetL d : Nat) → {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    callsOkBs allowed exits bs →
    callsOkBs allowed exits (inlineJumpTargetB nextBody ivTy targetL d bs)
  | _, _, _, .nil, _ => trivial
  | targetL, d, _, .cons (ts := ts) b bs, h => by
    dsimp only [inlineJumpTargetB]; simp only [PassFlatKit.callsOkBs_cons] at h ⊢
    exact ⟨inlineJumpTarget_callsOk_loc nextBody ivTy hNext targetL (d + ts.length) b h.1,
      inlineJumpTargetB_callsOk_loc nextBody ivTy hNext targetL d bs h.2⟩
end

private theorem mkPeelPrefixChain_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (bodyExit : TFlat rs) (ivTy : Ty) (hb : callsOkTF allowed exits bodyExit) :
    ∀ k : Nat, callsOkTF allowed exits (mkPeelPrefixChain bodyExit ivTy k)
  | 0 => trivial
  | k + 1 => inlineJumpTarget_callsOk_loc _ ivTy (mkPeelPrefixChain_callsOk bodyExit ivTy hb k)
      0 0 bodyExit hb

public theorem tryPeelSwitchPrefix_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs ts0 : List Ty} {cfg : ZeroPeelConfig} {cenv : ConstEnv} {body k res : TFlat rs}
    (hb : callsOkTF allowed exits body)
    (hp : tryPeelSwitchPrefix cfg cenv ts0 body k = some res) :
    callsOkTF allowed exits res := by
  obtain ⟨_, hCase⟩ := tryPeelSwitchPrefix_eq_some hp
  have hExit := stripJnzFalse_callsOk body hb
  rcases hCase with ⟨_, _, initVal, maxLo, peelK, rfl, rfl, _, _, _, _, _, rfl⟩ |
      ⟨_, _, initVal, maxLo, peelK, rfl, rfl, _, _, _, _, _, rfl⟩
  · have hBE := replaceJnzFalseWithExit_callsOk i32 1 0 body hb
    exact ⟨⟨hExit, trivial⟩, ⟨specIvGeConst_callsOk 32 maxLo 0 _ hBE, trivial⟩,
      letBindTup_callsOk _ 0 (mkPeelPrefixChain_callsOk _ i32 hBE peelK)⟩
  · have hBE := replaceJnzFalseWithExit_callsOk i64 1 0 body hb
    exact ⟨⟨hExit, trivial⟩, ⟨specIvGeConst_callsOk 64 maxLo 0 _ hBE, trivial⟩,
      letBindTup_callsOk _ 0 (mkPeelPrefixChain_callsOk _ i64 hBE peelK)⟩

end ZeroPeel
end LeanQbe.T
