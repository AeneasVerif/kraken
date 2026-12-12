module

public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.InsertWf

/-!
# Tier-P Pure Value Soundness of `expandResetReuse` (`Passes.ResetReuse.ExpandPureSound`)

Re-exports `InsertWf` (`fbipCode_noResetReuse`, `insertResetReuse_noOrphanReuse`) and proves:
1. Shared field-slice & freshness helpers (`writeFieldsAt`, `releaseFieldsM_not_uses_lt`,
   `processResetContM_jp_fresh`).
2. Tier-P pure value preservation (`ExpandPureWf`, `PWpResetOk`, `expandResetReuse_pwp_sound`,
   `expandResetReuse_pModuleOk`, `expandResetReuse_pModuleOkIdx`) across demonic `isShared`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.ResetReuse

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Passes

/-! ## 2. Shared Helpers & Tier-P Pure Soundness of `expandResetReuse` (`PWpResetOk`, `PWp`) -/

/-- Overwrite elements of `fs` starting at index `fi` with `vs`. -/
@[expose] def writeFieldsAt {α : Type} : Nat → List α → List α → List α
  | _, [], fs => fs
  | fi, v :: vs, fs => writeFieldsAt (fi + 1) vs (fs.set fi v)

theorem writeFieldsAt_length {α : Type} :
    ∀ (fi : Nat) (vs fs : List α), (writeFieldsAt fi vs fs).length = fs.length
  | _, [], _ => rfl
  | fi, v :: vs, fs => by
    dsimp only [writeFieldsAt]
    rw [writeFieldsAt_length (fi + 1) vs (fs.set fi v), List.length_set]

theorem writeFieldsAt_getElem? {α : Type} :
    ∀ (fi : Nat) (vs fs : List α) (j : Nat),
      fi + vs.length ≤ fs.length →
      (writeFieldsAt fi vs fs)[j]? =
        if fi ≤ j ∧ j < fi + vs.length then vs[j - fi]? else fs[j]?
  | fi, [], fs, j, _ => by
    dsimp only [writeFieldsAt]
    have hnot : ¬ (fi ≤ j ∧ j < fi + ([] : List α).length) := by simp
    rw [ite_eq_right hnot]
  | fi, v :: vs, fs, j, hle => by
    dsimp only [writeFieldsAt]
    simp only [List.length_cons] at hle
    rw [writeFieldsAt_getElem? (fi + 1) vs (fs.set fi v) j (by rw [List.length_set]; omega)]
    by_cases h1 : fi + 1 ≤ j ∧ j < (fi + 1) + vs.length
    · have h1' : fi ≤ j ∧ j < fi + (v :: vs).length := by simp only [List.length_cons]; omega
      rw [ite_eq_left h1, ite_eq_left h1']
      have hsub : j - fi = (j - (fi + 1)) + 1 := by omega
      simp [hsub]
    · rw [ite_eq_right h1]
      by_cases h0 : j = fi
      · subst h0
        have hfi : j < fs.length := by omega
        have h0' : j ≤ j ∧ j < j + (v :: vs).length := ⟨Nat.le_refl _, by simp⟩
        rw [ite_eq_left h0', Nat.sub_self, List.getElem?_set_self hfi]
        rfl
      · have hnot : ¬ (fi ≤ j ∧ j < fi + (v :: vs).length) := by
          simp only [List.length_cons]; omega
        rw [ite_eq_right hnot, List.getElem?_set_ne (Ne.symm h0)]

theorem writeFieldsAt_zero_eq {α : Type} {vs fs : List α} (hlen : vs.length = fs.length) :
    writeFieldsAt 0 vs fs = vs := by
  apply List.ext_getElem
  · rw [writeFieldsAt_length, hlen]
  · intro j hj1 hj2
    have hq := writeFieldsAt_getElem? 0 vs fs j (by omega)
    rw [List.getElem?_eq_getElem hj1, ite_eq_left ⟨Nat.zero_le j, by omega⟩, Nat.sub_zero,
      List.getElem?_eq_getElem hj2] at hq
    exact Option.some.inj hq

theorem releaseFieldsM_not_uses_lt (orig : Nat) :
    ∀ (fi rem m x : Nat) (k : LcCode),
      x < m → orig ≠ x → codeUsesVar x k = false →
      codeUsesVar x ((releaseFieldsM orig fi rem k).run m).1 = false
  | _, 0, _, _, _, _, _, hk => hk
  | fi, r + 1, m, x, k, hxm, horig, hk => by
    unfold releaseFieldsM
    rw [passM_bind_run, freshId_run, passM_bind_run, passM_pure_run]
    dsimp only
    have ih := releaseFieldsM_not_uses_lt orig (fi + 1) r (m + 1) x k
      (Nat.lt_succ_of_lt hxm) horig hk
    have h1 : (orig == x) = false := beq_false_of_ne horig
    have h2 : (m == x) = false := beq_false_of_ne (Nat.ne_of_gt hxm)
    simp [codeUsesVar, valUsesVar, argUsesVar, h1, h2, ih]

theorem osetChain_usesJp (tok idx : Nat) :
    ∀ (as : List LcArg) (k : LcCode) (j : Nat),
      codeUsesJp j (osetChain tok idx as k) = codeUsesJp j k
  | [], _, _ => rfl
  | _ :: as, k, j => osetChain_usesJp tok (idx + 1) as k j

mutual
theorem processResetContM_jp_fresh (tok orig shParam : Nat) :
    ∀ (c : LcCode) (n : Nat),
      n ≤ ((processResetContM tok orig shParam c).run n).2 ∧
      ∀ {j : Nat}, j < n → codeUsesJp j c = false →
        codeUsesJp j ((processResetContM tok orig shParam c).run n).1 = false
  | .dec y m chk k, n => by
    rw [processResetContM_eq_1, passM_bind_run]
    have ih := processResetContM_jp_fresh tok orig shParam k n
    by_cases hc : (y == tok && m == 1) = true
    · simp only [hc, ↓reduceIte, passM_pure_run, codeUsesJp]
      exact ⟨ih.1, fun hj hk => ih.2 hj hk⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, passM_pure_run, codeUsesJp]
      exact ⟨ih.1, fun hj hk => ih.2 hj hk⟩
  | .let_ z ty v k, n => by
    by_cases hru : ∃ y ci upd args, v = .reuse y ci upd args
    · rcases hru with ⟨y, ci, upd, args, rfl⟩
      rw [processResetContM_eq_2, passM_bind_run]
      let rk := (processResetContM tok orig shParam k).run n
      have ih : n ≤ rk.2 ∧ ∀ {j}, j < n → codeUsesJp j k = false → codeUsesJp j rk.1 = false :=
        processResetContM_jp_fresh tok orig shParam k n
      by_cases hyt : (y == tok) = true
      · simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
          hyt, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
        refine ⟨by have := ih.1; omega, fun {j} hj hk => ?_⟩
        have hne : rk.2 ≠ j := by have := ih.1; omega
        have hbeq : (rk.2 == j) = false := beq_false_of_ne hne
        have hfast : codeUsesJp j
            (if upd then .setTag tok ci.cidx (osetChain tok 0 args (.jmp rk.2 [.var tok]))
             else osetChain tok 0 args (.jmp rk.2 [.var tok])) = false := by
          cases upd <;> simp [codeUsesJp, osetChain_usesJp, hbeq]
        simp [codeUsesJp, altsUseJp, ih.2 hj hk, hfast, hbeq]
      · have hytF := Bool.eq_false_iff.mpr hyt
        simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
          hytF, Bool.false_eq_true, ↓reduceIte, passM_pure_run, codeUsesJp]
        exact ih
    · have hnr : ∀ y ci u as, v ≠ .reuse y ci u as := fun y ci u as hm => hru ⟨y, ci, u, as, hm⟩
      rw [processResetContM_eq_3 _ _ _ _ _ _ _ hnr]
      by_cases hzt : (z == tok) = true
      · simp only [hzt, ↓reduceIte, passM_pure_run, codeUsesJp]
        exact ⟨Nat.le_refl n, fun _ hk => hk⟩
      · have hztF := Bool.eq_false_iff.mpr hzt
        simp only [hztF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run,
          codeUsesJp]
        exact processResetContM_jp_fresh tok orig shParam k n
  | .jp j0 ps body k, n => by
    rw [processResetContM_eq_4, passM_bind_run]
    let rk := (processResetContM tok orig shParam k).run n
    have ihK : n ≤ rk.2 ∧ ∀ {j}, j < n → codeUsesJp j k = false → codeUsesJp j rk.1 = false :=
      processResetContM_jp_fresh tok orig shParam k n
    by_cases hsh : ps.any (·.id == tok) = true
    · simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
        hsh, ↓reduceIte, passM_pure_run]
      refine ⟨ihK.1, fun {j} hj hc => ?_⟩
      simp only [codeUsesJp] at hc ⊢
      by_cases hjj : j0 = j
      · subst hjj; simp
      · have hne : (j0 != j) = true := bne_iff_ne.mpr hjj
        simp only [hne, Bool.true_and, Bool.or_eq_false_iff] at hc ⊢
        exact ⟨hc.1, ihK.2 hj hc.2⟩
    · have hshF := Bool.eq_false_iff.mpr hsh
      simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
        hshF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
      have ihB := processResetContM_jp_fresh tok orig shParam body rk.2
      refine ⟨Nat.le_trans ihK.1 ihB.1, fun {j} hj hc => ?_⟩
      simp only [codeUsesJp] at hc ⊢
      by_cases hjj : j0 = j
      · subst hjj; simp
      · have hne : (j0 != j) = true := bne_iff_ne.mpr hjj
        simp only [hne, Bool.true_and, Bool.or_eq_false_iff] at hc ⊢
        exact ⟨ihB.2 (Nat.lt_of_lt_of_le hj ihK.1) hc.1, ihK.2 hj hc.2⟩
  | .cases _ alts, n => by
    rw [processResetContM_eq_5, passM_bind_run, passM_pure_run]
    exact processResetContAltsM_jp_fresh tok orig shParam alts n
  | .oset _ _ _ k, n => by
    rw [processResetContM_eq_6, passM_bind_run, passM_pure_run]
    exact processResetContM_jp_fresh tok orig shParam k n
  | .uset _ _ _ k, n => by
    rw [processResetContM_eq_7, passM_bind_run, passM_pure_run]
    exact processResetContM_jp_fresh tok orig shParam k n
  | .sset _ _ _ _ _ k, n => by
    rw [processResetContM_eq_8, passM_bind_run, passM_pure_run]
    exact processResetContM_jp_fresh tok orig shParam k n
  | .setTag _ _ k, n => by
    rw [processResetContM_eq_9, passM_bind_run, passM_pure_run]
    exact processResetContM_jp_fresh tok orig shParam k n
  | .inc _ _ _ k, n => by
    rw [processResetContM_eq_10, passM_bind_run, passM_pure_run]
    exact processResetContM_jp_fresh tok orig shParam k n
  | .del _ k, n => by
    rw [processResetContM_eq_11, passM_bind_run, passM_pure_run]
    exact processResetContM_jp_fresh tok orig shParam k n
  | .jmp _ _, n | .ret _, n | .unreach, n => by
    dsimp only [processResetContM]; rw [passM_pure_run]
    exact ⟨Nat.le_refl n, fun _ hc => hc⟩

theorem processResetContAltsM_jp_fresh (tok orig shParam : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat),
      n ≤ ((processResetContAltsM tok orig shParam alts).run n).2 ∧
      ∀ {j : Nat}, j < n → altsUseJp j alts = false →
        altsUseJp j ((processResetContAltsM tok orig shParam alts).run n).1 = false
  | [], n => by
    rw [processResetContAltsM_eq_1, passM_pure_run]
    exact ⟨Nat.le_refl n, fun _ hc => hc⟩
  | (_, b) :: rest, n => by
    rw [processResetContAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    dsimp only
    let rb := (processResetContM tok orig shParam b).run n
    have ihB : n ≤ rb.2 ∧ ∀ {j}, j < n → codeUsesJp j b = false → codeUsesJp j rb.1 = false :=
      processResetContM_jp_fresh tok orig shParam b n
    have ihR := processResetContAltsM_jp_fresh tok orig shParam rest rb.2
    refine ⟨Nat.le_trans ihB.1 ihR.1, fun {j} hj hc => ?_⟩
    simp only [altsUseJp, Bool.or_eq_false_iff] at hc ⊢
    exact ⟨ihB.2 hj hc.1, ihR.2 (Nat.lt_of_lt_of_le hj ihB.1) hc.2⟩
end

mutual
/-- `processResetContM` is the exact identity whenever `NoTokenDec1 tok c = true` and `tok` does
not occur free in `c`. -/
theorem processResetContM_id_of_not_uses (tok orig shParam : Nat) :
    ∀ (c : LcCode) (n : Nat),
      NoTokenDec1 tok c = true → codeUsesVar tok c = false →
      (processResetContM tok orig shParam c).run n = (c, n)
  | .dec y m chk k, n, hnd, h => by
    simp only [NoTokenDec1, Bool.and_eq_true] at hnd
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_1, passM_bind_run,
      processResetContM_id_of_not_uses tok orig shParam k n hnd.2 h.2]
    simp only [h.1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, passM_pure_run]
  | .let_ z ty v k, n, hnd, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    by_cases hru : ∃ y ci upd args, v = .reuse y ci upd args
    · rcases hru with ⟨y, ci, upd, args, rfl⟩
      simp only [NoTokenDec1, Bool.and_eq_true] at hnd
      simp only [valUsesVar, Bool.or_eq_false_iff] at h
      have hkF : codeUsesVar tok k = false := by simpa [hnd.1] using h.2
      rw [processResetContM_eq_2, passM_bind_run,
        processResetContM_id_of_not_uses tok orig shParam k n hnd.2 hkF]
      simp only [h.1.1, Bool.false_eq_true, ↓reduceIte, passM_pure_run]
    · have hnr : ∀ y ci u as, v ≠ .reuse y ci u as := fun y ci u as hm => hru ⟨y, ci, u, as, hm⟩
      have hd : NoTokenDec1 tok (.let_ z ty v k) = ((z == tok) || NoTokenDec1 tok k) := by
        cases v <;> first | rfl | (exfalso; exact hnr _ _ _ _ rfl)
      rw [hd] at hnd
      rw [processResetContM_eq_3 _ _ _ _ _ _ _ hnr]
      by_cases hzt : (z == tok) = true
      · simp only [hzt, ↓reduceIte, passM_pure_run]
      · have hztF := Bool.eq_false_iff.mpr hzt
        have hne : (z != tok) = true := bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hztF)
        have hndK : NoTokenDec1 tok k = true := by simpa [hztF] using hnd
        have hkF : codeUsesVar tok k = false := by simpa [hne] using h.2
        simp only [hztF, Bool.false_eq_true, ↓reduceIte, passM_bind_run,
          processResetContM_id_of_not_uses tok orig shParam k n hndK hkF, passM_pure_run]
  | .jp j ps body k, n, hnd, h => by
    simp only [NoTokenDec1, Bool.and_eq_true] at hnd
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_4, passM_bind_run,
      processResetContM_id_of_not_uses tok orig shParam k n hnd.2 h.2]
    by_cases hps : ps.any (·.id == tok) = true
    · simp only [hps, ↓reduceIte, passM_pure_run]
    · have hpsF := Bool.eq_false_iff.mpr hps
      have hpidF : paramsHasId tok ps = false := by rw [paramsHasId_eq_any]; exact hpsF
      have hbF : codeUsesVar tok body = false := by simpa [hpidF] using h.1
      have hndB : NoTokenDec1 tok body = true := by simpa [hpsF] using hnd.1
      simp only [hpsF, Bool.false_eq_true, ↓reduceIte, passM_bind_run,
        processResetContM_id_of_not_uses tok orig shParam body n hndB hbF, passM_pure_run]
  | .cases _ alts, n, hnd, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_5, passM_bind_run,
      processResetContAltsM_id_of_not_uses tok orig shParam alts n hnd h.2, passM_pure_run]
  | .oset _ _ _ k, n, hnd, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_6, passM_bind_run,
      processResetContM_id_of_not_uses tok orig shParam k n hnd h.2, passM_pure_run]
  | .uset _ _ _ k, n, hnd, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_7, passM_bind_run,
      processResetContM_id_of_not_uses tok orig shParam k n hnd h.2, passM_pure_run]
  | .sset _ _ _ _ _ k, n, hnd, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_8, passM_bind_run,
      processResetContM_id_of_not_uses tok orig shParam k n hnd h.2, passM_pure_run]
  | .setTag _ _ k, n, hnd, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_9, passM_bind_run,
      processResetContM_id_of_not_uses tok orig shParam k n hnd h.2, passM_pure_run]
  | .inc _ _ _ k, n, hnd, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_10, passM_bind_run,
      processResetContM_id_of_not_uses tok orig shParam k n hnd h.2, passM_pure_run]
  | .del _ k, n, hnd, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_11, passM_bind_run,
      processResetContM_id_of_not_uses tok orig shParam k n hnd h.2, passM_pure_run]
  | .jmp _ _, _, _, _ | .ret _, _, _, _ | .unreach, _, _, _ => by
    dsimp only [processResetContM]; rw [passM_pure_run]

theorem processResetContAltsM_id_of_not_uses (tok orig shParam : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat),
      altsNoTokenDec1 tok alts = true → altsUseVar tok alts = false →
      (processResetContAltsM tok orig shParam alts).run n = (alts, n)
  | [], _, _, _ => by rw [processResetContAltsM_eq_1, passM_pure_run]
  | (_, b) :: rest, n, hnd, h => by
    simp only [altsNoTokenDec1, Bool.and_eq_true] at hnd
    simp only [altsUseVar, Bool.or_eq_false_iff] at h
    rw [processResetContAltsM_eq_2, passM_bind_run,
      processResetContM_id_of_not_uses tok orig shParam b n hnd.1 h.1, passM_bind_run,
      processResetContAltsM_id_of_not_uses tok orig shParam rest n hnd.2 h.2, passM_pure_run]
end

/-! ### `TokenPureWf`, `ExpandPureWf`, and `PWpResetOk` -/

mutual
/-- Linear token-usage discipline for Tier-P `PWp` preservation across `expandResetReuse`. -/
@[expose] def TokenPureWf (tok : Nat) : LcCode → Bool
  | .dec _ _ _ k => TokenPureWf tok k
  | .let_ z _ v k =>
    match v with
    | .reset _ orig => orig != tok && (z == tok || TokenPureWf tok k)
    | .reuse y _ _ args =>
      z != tok && !argsUseVar tok args &&
        if y == tok then !codeUsesVar tok k && NoTokenDec1 tok k
        else TokenPureWf tok k
    | _ => !valUsesVar tok v && (z == tok || TokenPureWf tok k)
  | .jp _ ps body k =>
    ((ps.any (·.id == tok) || (!codeUsesVar tok body && NoTokenDec1 tok body)) &&
      TokenPureWf tok k) ||
    (!codeUsesVar tok k && NoTokenDec1 tok k && TokenPureWf tok body)
  | .cases y alts => y != tok && altsTokenPureWf tok alts
  | .oset y _ a k => y != tok && !argUsesVar tok a && TokenPureWf tok k
  | .uset y _ w k | .sset y _ _ w _ k => y != tok && w != tok && TokenPureWf tok k
  | .setTag y _ k | .inc y _ _ k | .del y k => y != tok && TokenPureWf tok k
  | .jmp _ as => !argsUseVar tok as
  | .ret a => !argUsesVar tok a
  | .unreach => true

@[expose] def altsTokenPureWf (tok : Nat) : List (LcPat × LcCode) → Bool
  | [] => true
  | (_, b) :: rest => TokenPureWf tok b && altsTokenPureWf tok rest
end

mutual
theorem tokenPureWf_of_not_uses (tok : Nat) :
    ∀ (c : LcCode), NoTokenDec1 tok c = true → codeUsesVar tok c = false →
      TokenPureWf tok c = true
  | .dec _ _ _ k, hnd, h => by
    simp only [NoTokenDec1, Bool.and_eq_true] at hnd
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    exact tokenPureWf_of_not_uses tok k hnd.2 h.2
  | .let_ z _ v k, hnd, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    cases v with
    | reset _ orig =>
      simp only [valUsesVar] at h
      have horigNe : (orig != tok) = true := bne_iff_ne.mpr (beq_eq_false_iff_ne.mp h.1)
      simp only [NoTokenDec1] at hnd
      simp only [TokenPureWf, horigNe, Bool.true_and]
      cases hzt : z == tok
      · have hzne : (z != tok) = true := bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hzt)
        simp only [hzt, Bool.false_or] at hnd ⊢
        exact tokenPureWf_of_not_uses tok k hnd (by simpa [hzne] using h.2)
      · rfl
    | reuse y _ _ args =>
      simp only [NoTokenDec1, Bool.and_eq_true] at hnd
      simp only [valUsesVar, Bool.or_eq_false_iff] at h
      have hkU : codeUsesVar tok k = false := by simpa [hnd.1] using h.2
      simp only [TokenPureWf, hnd.1, h.1.1, h.1.2, Bool.not_false, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte]
      exact tokenPureWf_of_not_uses tok k hnd.2 hkU
    | lit _ | erased | ap _ _ | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
    | fap _ _ | pap _ _ | box _ _ | unbox _ | isShared _ =>
      simp only [NoTokenDec1] at hnd
      simp only [TokenPureWf, h.1, Bool.not_false, Bool.true_and]
      cases hzt : z == tok
      · have hzne : (z != tok) = true := bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hzt)
        simp only [hzt, Bool.false_or] at hnd ⊢
        exact tokenPureWf_of_not_uses tok k hnd (by simpa [hzne] using h.2)
      · rfl
  | .jp _ ps body k, hnd, h => by
    simp only [NoTokenDec1, Bool.and_eq_true] at hnd
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    have hkT := tokenPureWf_of_not_uses tok k hnd.2 h.2
    unfold TokenPureWf
    cases hpt : ps.any (·.id == tok) with
    | true => simp [hkT]
    | false =>
      have hpidF : paramsHasId tok ps = false := by rw [paramsHasId_eq_any]; exact hpt
      have hbU : codeUsesVar tok body = false := by simpa [hpidF] using h.1
      have hbND : NoTokenDec1 tok body = true := by simpa [hpt] using hnd.1
      simp [hbU, hbND, hkT]
  | .cases y alts, hnd, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    simp only [TokenPureWf, bne_iff_ne.mpr (beq_eq_false_iff_ne.mp h.1), Bool.true_and]
    exact altsTokenPureWf_of_not_uses tok alts hnd h.2
  | .oset y _ a k, hnd, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    simp only [TokenPureWf, bne_iff_ne.mpr (beq_eq_false_iff_ne.mp h.1.1), h.1.2, Bool.not_false,
      Bool.true_and]
    exact tokenPureWf_of_not_uses tok k hnd h.2
  | .uset y _ w k, hnd, h | .sset y _ _ w _ k, hnd, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    simp only [TokenPureWf, bne_iff_ne.mpr (beq_eq_false_iff_ne.mp h.1.1),
      bne_iff_ne.mpr (beq_eq_false_iff_ne.mp h.1.2), Bool.true_and]
    exact tokenPureWf_of_not_uses tok k hnd h.2
  | .setTag y _ k, hnd, h | .inc y _ _ k, hnd, h | .del y k, hnd, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    simp only [TokenPureWf, bne_iff_ne.mpr (beq_eq_false_iff_ne.mp h.1), Bool.true_and]
    exact tokenPureWf_of_not_uses tok k hnd h.2
  | .jmp _ as, _, h => by
    simp [TokenPureWf, show codeUsesVar tok (.jmp _ as) = argsUseVar tok as from rfl] at h ⊢
    exact h
  | .ret a, _, h => by
    simp [TokenPureWf, show codeUsesVar tok (.ret a) = argUsesVar tok a from rfl] at h ⊢
    exact h
  | .unreach, _, _ => rfl

theorem altsTokenPureWf_of_not_uses (tok : Nat) :
    ∀ (alts : List (LcPat × LcCode)), altsNoTokenDec1 tok alts = true →
      altsUseVar tok alts = false → altsTokenPureWf tok alts = true
  | [], _, _ => rfl
  | (_, b) :: rest, hnd, h => by
    simp only [altsNoTokenDec1, Bool.and_eq_true] at hnd
    simp only [altsUseVar, Bool.or_eq_false_iff] at h
    simp only [altsTokenPureWf, Bool.and_eq_true]
    exact ⟨tokenPureWf_of_not_uses tok b hnd.1 h.1,
      altsTokenPureWf_of_not_uses tok rest hnd.2 h.2⟩
end

mutual
/-- Syntactic well-formedness for Tier-P `expandResetReuse_pwp_sound`. -/
@[expose] def ExpandPureWf : LcCode → Bool
  | .let_ tok ty v k =>
    match v with
    | .reset _ orig =>
      !ty.isScalar && ty.width == 64 && tok != orig && !codeUsesVar orig k &&
        NoTokenDec1 tok k && TokenPureWf tok k && ExpandPureWf k
    | .reuse _ _ _ _ => !ty.isScalar && ty.width == 64 && ExpandPureWf k
    | _ => ExpandPureWf k
  | .jp _ _ body k => ExpandPureWf body && ExpandPureWf k
  | .cases _ alts => altsExpandPureWf alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => ExpandPureWf k
  | .jmp _ _ | .ret _ | .unreach => true

@[expose] def altsExpandPureWf : List (LcPat × LcCode) → Bool
  | [] => true
  | (_, b) :: rest => ExpandPureWf b && altsExpandPureWf rest
end

mutual
private theorem expandPureWf_of_noResetReuse_aux :
    ∀ (c : LcCode), codeHasResetReuse c = false → ExpandPureWf c = true
  | .let_ _ _ v k, h => by
    simp only [codeHasResetReuse, Bool.or_eq_false_iff] at h
    cases v with
    | reset _ _ | reuse _ _ _ _ => simp [valHasResetReuse] at h
    | lit _ | erased | ap _ _ | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
    | fap _ _ | pap _ _ | box _ _ | unbox _ | isShared _ =>
      exact expandPureWf_of_noResetReuse_aux k h.2
  | .jp _ _ body k, h => by
    simp only [codeHasResetReuse, Bool.or_eq_false_iff] at h
    simp [ExpandPureWf, expandPureWf_of_noResetReuse_aux body h.1,
      expandPureWf_of_noResetReuse_aux k h.2]
  | .cases _ alts, h => altsExpandPureWf_of_noResetReuse_aux alts h
  | .oset _ _ _ k, h | .uset _ _ _ k, h | .sset _ _ _ _ _ k, h | .setTag _ _ k, h
  | .inc _ _ _ k, h | .dec _ _ _ k, h | .del _ k, h =>
    expandPureWf_of_noResetReuse_aux k h
  | .jmp _ _, _ | .ret _, _ | .unreach, _ => rfl

private theorem altsExpandPureWf_of_noResetReuse_aux :
    ∀ (alts : List (LcPat × LcCode)), altsHasResetReuse alts = false → altsExpandPureWf alts = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [altsHasResetReuse, Bool.or_eq_false_iff] at h
    simp [altsExpandPureWf, expandPureWf_of_noResetReuse_aux b h.1,
      altsExpandPureWf_of_noResetReuse_aux rest h.2]
end

theorem expandPureWf_of_noResetReuse {c : LcCode} (h : codeHasResetReuse c = false) :
    ExpandPureWf c = true :=
  expandPureWf_of_noResetReuse_aux c h

/-- Tier-P value WP carrying constructor-layout compatibility at `.reset` and `.reuse` sites while
delegating all other `LcVal` variants directly to `PVal.wp`. -/
@[expose] def PVal.wpResetOk (ar : PArity) (Δ : PEnv) (ρ : PValEnv) (ty : LcTy)
    (v : LcVal) (K : PPost) (X : PXPost) : Prop :=
  match v with
  | .reset n x =>
    ∃ origTag origFields,
      ρ x = some (.ctor origTag origFields []) ∧ origFields.length = n ∧
      K (.ctor origTag origFields [])
  | .reuse x ci upd as =>
    !ci.isScalar = true ∧ ci.usize = 0 ∧ ci.ssize = 0 ∧
    (∀ origTag origFields, ρ x = some (.ctor origTag origFields []) →
      ci.size = origFields.length ∧ (upd = true ∨ origTag = ci.cidx)) ∧
    match ρ x, ρ.evalArgs as with
    | some _, some vs =>
      match PVal.mkCtor ty ci vs with
      | some r => K r
      | none => False
    | _, _ => False
  | _ => PVal.wp ar Δ ρ ty v K X

mutual
/-- Tier-P code WP paired with `PVal.wpResetOk` (equivalent to `PWp` whenever
`codeHasResetReuse c = false`). -/
@[expose] def PWpResetOk (ar : PArity) (Δ : PEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) : LcCode → Prop
  | .let_ x ty v k =>
    PVal.wpResetOk ar Δ ρ ty v (fun r => PWpResetOk ar Δ J (ρ.set x r) Q X k) X
  | .jp j ps body k =>
    ∀ (Jj : List PVal → Prop),
      (∀ as, as.length = ps.length →
        PWpResetOk ar Δ (J.set j Jj) (ρ.bindAll ps as) Q X body → Jj as) →
      PWpResetOk ar Δ (J.set j Jj) ρ Q X k
  | .jmp j as =>
    match ρ.evalArgs as with
    | some vs => J j vs
    | none => False
  | .cases x alts =>
    match (ρ x).bind PVal.tag? with
    | some tag => PWpResetOkCtorAlts ar Δ J ρ Q X tag alts (PWpResetOkDfltAlts ar Δ J ρ Q X alts)
    | none => False
  | .ret a =>
    match ρ.evalArg a with
    | some v => Q v
    | none => False
  | .unreach => X panicUnreachable
  | .oset x i a k =>
    match ρ x, ρ.evalArg a with
    | some xv, some yv =>
      match xv.setObj i yv with
      | some xv' => PWpResetOk ar Δ J (ρ.set x xv') Q X k
      | none => False
    | _, _ => False
  | .uset x i y k =>
    match ρ x, ρ y with
    | some xv, some yv =>
      match xv.setUsize i yv with
      | some xv' => PWpResetOk ar Δ J (ρ.set x xv') Q X k
      | none => False
    | _, _ => False
  | .sset x n off y ty k =>
    match ρ x, ρ y with
    | some xv, some yv =>
      match xv.setScalar n off ty yv with
      | some xv' => PWpResetOk ar Δ J (ρ.set x xv') Q X k
      | none => False
    | _, _ => False
  | .setTag x cidx k =>
    match (ρ x).bind (·.setTag cidx) with
    | some xv' => PWpResetOk ar Δ J (ρ.set x xv') Q X k
    | none => False
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => PWpResetOk ar Δ J ρ Q X k

@[expose] def PWpResetOkCtorAlts (ar : PArity) (Δ : PEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) (tag : Nat) : List (LcPat × LcCode) → Prop → Prop
  | [], kD => kD
  | (.ctor ci _, b) :: rest, kD =>
    if ci = tag then PWpResetOk ar Δ J ρ Q X b
    else PWpResetOkCtorAlts ar Δ J ρ Q X tag rest kD
  | (.dflt, _) :: rest, kD => PWpResetOkCtorAlts ar Δ J ρ Q X tag rest kD

@[expose] def PWpResetOkDfltAlts (ar : PArity) (Δ : PEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) : List (LcPat × LcCode) → Prop
  | [] => False
  | (.dflt, b) :: _ => PWpResetOk ar Δ J ρ Q X b
  | (.ctor _ _, _) :: rest => PWpResetOkDfltAlts ar Δ J ρ Q X rest
end

section PWpResetOkStepEqs
variable {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost}

theorem pwpResetOk_eq_1 {x : Nat} {ty : LcTy} {v : LcVal} {k : LcCode} :
    PWpResetOk ar Δ J ρ Q X (.let_ x ty v k) =
      PVal.wpResetOk ar Δ ρ ty v (fun r => PWpResetOk ar Δ J (ρ.set x r) Q X k) X := rfl
theorem pwpResetOk_eq_2 {j : Nat} {ps : List LcParam} {body k : LcCode} :
    PWpResetOk ar Δ J ρ Q X (.jp j ps body k) =
      ∀ (Jj : List PVal → Prop),
        (∀ as, as.length = ps.length →
          PWpResetOk ar Δ (J.set j Jj) (ρ.bindAll ps as) Q X body → Jj as) →
        PWpResetOk ar Δ (J.set j Jj) ρ Q X k := rfl
theorem pwpResetOk_eq_3 {j : Nat} {as : List LcArg} :
    PWpResetOk ar Δ J ρ Q X (.jmp j as) =
      match ρ.evalArgs as with | some vs => J j vs | none => False := rfl
theorem pwpResetOk_eq_4 {x : Nat} {alts : List (LcPat × LcCode)} :
    PWpResetOk ar Δ J ρ Q X (.cases x alts) =
      match (ρ x).bind PVal.tag? with
      | some tag =>
        PWpResetOkCtorAlts ar Δ J ρ Q X tag alts (PWpResetOkDfltAlts ar Δ J ρ Q X alts)
      | none => False := rfl
theorem pwpResetOk_eq_5 {a : LcArg} :
    PWpResetOk ar Δ J ρ Q X (.ret a) =
      match ρ.evalArg a with | some v => Q v | none => False := rfl
theorem pwpResetOk_eq_6 : PWpResetOk ar Δ J ρ Q X .unreach = X panicUnreachable := rfl
theorem pwpResetOk_eq_7 {x i : Nat} {a : LcArg} {k : LcCode} :
    PWpResetOk ar Δ J ρ Q X (.oset x i a k) =
      match ρ x, ρ.evalArg a with
      | some xv, some yv =>
        match xv.setObj i yv with
        | some xv' => PWpResetOk ar Δ J (ρ.set x xv') Q X k
        | none => False
      | _, _ => False := rfl
theorem pwpResetOk_eq_8 {x i y : Nat} {k : LcCode} :
    PWpResetOk ar Δ J ρ Q X (.uset x i y k) =
      match ρ x, ρ y with
      | some xv, some yv =>
        match xv.setUsize i yv with
        | some xv' => PWpResetOk ar Δ J (ρ.set x xv') Q X k
        | none => False
      | _, _ => False := rfl
theorem pwpResetOk_eq_9 {x n off y : Nat} {ty : LcTy} {k : LcCode} :
    PWpResetOk ar Δ J ρ Q X (.sset x n off y ty k) =
      match ρ x, ρ y with
      | some xv, some yv =>
        match xv.setScalar n off ty yv with
        | some xv' => PWpResetOk ar Δ J (ρ.set x xv') Q X k
        | none => False
      | _, _ => False := rfl
theorem pwpResetOk_eq_10 {x cidx : Nat} {k : LcCode} :
    PWpResetOk ar Δ J ρ Q X (.setTag x cidx k) =
      match (ρ x).bind (·.setTag cidx) with
      | some xv' => PWpResetOk ar Δ J (ρ.set x xv') Q X k
      | none => False := rfl
theorem pwpResetOk_eq_11 {x n : Nat} {chk : Bool} {k : LcCode} :
    PWpResetOk ar Δ J ρ Q X (.inc x n chk k) = PWpResetOk ar Δ J ρ Q X k := rfl
theorem pwpResetOk_eq_12 {x n : Nat} {chk : Bool} {k : LcCode} :
    PWpResetOk ar Δ J ρ Q X (.dec x n chk k) = PWpResetOk ar Δ J ρ Q X k := rfl
theorem pwpResetOk_eq_13 {x : Nat} {k : LcCode} :
    PWpResetOk ar Δ J ρ Q X (.del x k) = PWpResetOk ar Δ J ρ Q X k := rfl
theorem pwpResetOkCtorAlts_eq_1 {tag : Nat} {kD : Prop} :
    PWpResetOkCtorAlts ar Δ J ρ Q X tag [] kD = kD := rfl
theorem pwpResetOkCtorAlts_eq_2 {tag ci : Nat} {nm : String} {b : LcCode}
    {rest : List (LcPat × LcCode)} {kD : Prop} :
    PWpResetOkCtorAlts ar Δ J ρ Q X tag ((.ctor ci nm, b) :: rest) kD =
      if ci = tag then PWpResetOk ar Δ J ρ Q X b
      else PWpResetOkCtorAlts ar Δ J ρ Q X tag rest kD := rfl
theorem pwpResetOkCtorAlts_eq_3 {tag : Nat} {b : LcCode}
    {rest : List (LcPat × LcCode)} {kD : Prop} :
    PWpResetOkCtorAlts ar Δ J ρ Q X tag ((.dflt, b) :: rest) kD =
      PWpResetOkCtorAlts ar Δ J ρ Q X tag rest kD := rfl
theorem pwpResetOkDfltAlts_eq_1 : PWpResetOkDfltAlts ar Δ J ρ Q X [] = False := rfl
theorem pwpResetOkDfltAlts_eq_2 {b : LcCode} {rest : List (LcPat × LcCode)} :
    PWpResetOkDfltAlts ar Δ J ρ Q X ((.dflt, b) :: rest) = PWpResetOk ar Δ J ρ Q X b := rfl
theorem pwpResetOkDfltAlts_eq_3 {ci : Nat} {nm : String} {b : LcCode}
    {rest : List (LcPat × LcCode)} :
    PWpResetOkDfltAlts ar Δ J ρ Q X ((.ctor ci nm, b) :: rest) =
      PWpResetOkDfltAlts ar Δ J ρ Q X rest := rfl
end PWpResetOkStepEqs

theorem PWpResetOk_jp_rule {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {j : Nat} {ps : List LcParam} {body k : LcCode}
    (P : List PVal → Prop)
    (hlen : ∀ as, P as → as.length = ps.length)
    (hbody : ∀ (Jj : List PVal → Prop) as, P as →
      PWpResetOk ar Δ (J.set j Jj) (ρ.bindAll ps as) Q X body)
    (hk : ∀ (Jj : List PVal → Prop),
      (∀ as, P as → Jj as) → PWpResetOk ar Δ (J.set j Jj) ρ Q X k) :
    PWpResetOk ar Δ J ρ Q X (.jp j ps body k) := by
  rw [pwpResetOk_eq_2]
  intro Jj hcl
  exact hk Jj fun as hp => hcl as (hlen as hp) (hbody Jj as hp)

theorem PVal.wpResetOk_conseq {ar : PArity} {Δ₁ Δ₂ : PEnv} {ρ : PValEnv} {ty : LcTy}
    {v : LcVal} {K₁ K₂ : PPost} {X₁ X₂ : PXPost}
    (hΔ : PEnv.le Δ₁ Δ₂) (hK : ∀ r, K₁ r → K₂ r) (hX : ∀ c, X₁ c → X₂ c)
    (h : PVal.wpResetOk ar Δ₁ ρ ty v K₁ X₁) :
    PVal.wpResetOk ar Δ₂ ρ ty v K₂ X₂ := by
  cases v with
  | reset _ _ =>
    rcases h with ⟨t, fs, h1, h2, hk⟩; exact ⟨t, fs, h1, h2, hK _ hk⟩
  | reuse x ci _ as =>
    dsimp only [PVal.wpResetOk] at h ⊢
    rcases h with ⟨c1, c2, c3, c4, hm⟩
    refine ⟨c1, c2, c3, c4, ?_⟩
    cases hx : ρ x <;> cases has : ρ.evalArgs as <;> simp [hx, has] at hm ⊢
    rename_i vs
    cases hmk : PVal.mkCtor ty ci vs <;> simp [hmk] at hm ⊢
    exact hK _ hm
  | lit _ | erased | ap _ _ | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
  | fap _ _ | pap _ _ | box _ _ | unbox _ | isShared _ =>
    dsimp only [PVal.wpResetOk] at h ⊢
    exact PVal.wp_conseq hΔ hK hX h

theorem PVal.wpResetOk_env_agree {ar : PArity} {Δ : PEnv} {ρ₁ ρ₂ : PValEnv} {ty : LcTy}
    {v : LcVal} {K : PPost} {X : PXPost}
    (hρ : ∀ x, valUsesVar x v = true → ρ₁ x = ρ₂ x)
    (h : PVal.wpResetOk ar Δ ρ₁ ty v K X) : PVal.wpResetOk ar Δ ρ₂ ty v K X := by
  cases v with
  | reset _ x =>
    dsimp only [PVal.wpResetOk] at h ⊢
    rwa [← hρ x (by simp [valUsesVar])]
  | reuse x _ _ as =>
    dsimp only [PVal.wpResetOk] at h ⊢
    rw [← hρ x (by simp [valUsesVar]),
      ← PValEnv.evalArgs_agree (fun y hy => hρ y (by simp [valUsesVar, hy]))]
    exact h
  | lit _ | erased | ap _ _ | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
  | fap _ _ | pap _ _ | box _ _ | unbox _ | isShared _ =>
    dsimp only [PVal.wpResetOk] at h ⊢
    exact PVal.wp_env_agree hρ h

mutual
theorem PWpResetOk_env_agree {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv},
      (∀ x, codeUsesVar x c = true → ρ₁ x = ρ₂ x) →
      (∀ j, codeUsesJp j c = true → ∀ vs, J₁ j vs → J₂ j vs) →
      PWpResetOk ar Δ J₁ ρ₁ Q X c → PWpResetOk ar Δ J₂ ρ₂ Q X c
  | .let_ z ty v k, _, _, ρ₁, ρ₂, hρ, hJ, h => by
    rw [pwpResetOk_eq_1] at h ⊢
    refine PVal.wpResetOk_conseq (PEnv.le_refl Δ) (fun r hk => ?_) (fun _ hx => hx)
      (PVal.wpResetOk_env_agree (fun x hx => hρ x (by simp [codeUsesVar, hx])) h)
    refine PWpResetOk_env_agree k (fun x hx => ?_) (fun j hj => hJ j hj) hk
    by_cases hxz : x = z
    · subst hxz; simp [PValEnv.set]
    · have hne : (z != x) = true := bne_iff_ne.mpr (Ne.symm hxz)
      simp only [PValEnv.set, hxz, ↓reduceIte]
      exact hρ x (by simp [codeUsesVar, hne, hx])
  | .jp j ps body k, J₁, J₂, ρ₁, ρ₂, hρ, hJ, h => by
    rw [pwpResetOk_eq_2] at h ⊢
    intro Jj hcl
    have hJset : ∀ i, ((j != i) = true → codeUsesJp i (.jp j ps body k) = true) →
        ∀ vs, (J₁.set j Jj) i vs → (J₂.set j Jj) i vs := by
      intro i hi vs h1
      by_cases hij : i = j
      · subst hij; simpa [PJEnv.set] using h1
      · simp only [PJEnv.set, hij, ↓reduceIte] at h1 ⊢
        exact hJ i (hi (bne_iff_ne.mpr (Ne.symm hij))) vs h1
    refine PWpResetOk_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
      (fun i hi => hJset i fun hne => by simp [codeUsesJp, hne, hi]) (h Jj ?_)
    intro as hlen hb1
    refine hcl as hlen (PWpResetOk_env_agree body ?_
      (fun i hi => hJset i fun hne => by simp [codeUsesJp, hne, hi]) hb1)
    intro x hx
    exact PValEnv.bindAll_agree hlen fun hnm => hρ x (by simp [codeUsesVar, hnm, hx])
  | .jmp j as, _, _, ρ₁, ρ₂, hρ, hJ, h => by
    rw [pwpResetOk_eq_3] at h ⊢
    rw [← PValEnv.evalArgs_agree (fun x hx => hρ x (by simpa [codeUsesVar] using hx))]
    cases hev : ρ₁.evalArgs as <;> simp [hev] at h ⊢
    exact hJ j (by simp [codeUsesJp]) _ h
  | .cases y alts, _, _, ρ₁, ρ₂, hρ, hJ, h => by
    rw [pwpResetOk_eq_4] at h ⊢
    rw [← hρ y (by simp [codeUsesVar])]
    cases ht : (ρ₁ y).bind PVal.tag? <;> simp [ht] at h ⊢
    exact PWpResetOkCtorAlts_env_agree _ alts
      (PWpResetOkDfltAlts_env_agree alts
        (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj))
      (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) h
  | .ret a, _, _, ρ₁, ρ₂, hρ, _, h => by
    rw [pwpResetOk_eq_5] at h ⊢
    rw [← PValEnv.evalArg_agree (fun x hx => hρ x (by simpa [codeUsesVar] using hx))]
    exact h
  | .unreach, _, _, _, _, _, _, h => by rw [pwpResetOk_eq_6] at h ⊢; exact h
  | .oset y i a k, _, _, ρ₁, ρ₂, hρ, hJ, h => by
    rw [pwpResetOk_eq_7] at h ⊢
    rw [← hρ y (by simp [codeUsesVar]),
      ← PValEnv.evalArg_agree (fun x hx => hρ x (by simp [codeUsesVar, hx]))]
    cases hvy : ρ₁ y <;> cases hva : ρ₁.evalArg a <;> simp [hvy, hva] at h ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv <;> simp [hs] at h ⊢
    refine PWpResetOk_env_agree k (fun x hx => ?_) (fun j hj => hJ j hj) h
    by_cases hxy : x = y
    · subst hxy; simp [PValEnv.set]
    · simp only [PValEnv.set, hxy, ↓reduceIte]; exact hρ x (by simp [codeUsesVar, hx])
  | .uset y i z k, _, _, ρ₁, ρ₂, hρ, hJ, h => by
    rw [pwpResetOk_eq_8] at h ⊢
    rw [← hρ y (by simp [codeUsesVar]), ← hρ z (by simp [codeUsesVar])]
    cases hvy : ρ₁ y <;> cases hvz : ρ₁ z <;> simp [hvy, hvz] at h ⊢
    rename_i xv zv
    cases hs : xv.setUsize i zv <;> simp [hs] at h ⊢
    refine PWpResetOk_env_agree k (fun x hx => ?_) (fun j hj => hJ j hj) h
    by_cases hxy : x = y
    · subst hxy; simp [PValEnv.set]
    · simp only [PValEnv.set, hxy, ↓reduceIte]; exact hρ x (by simp [codeUsesVar, hx])
  | .sset y m off z ty k, _, _, ρ₁, ρ₂, hρ, hJ, h => by
    rw [pwpResetOk_eq_9] at h ⊢
    rw [← hρ y (by simp [codeUsesVar]), ← hρ z (by simp [codeUsesVar])]
    cases hvy : ρ₁ y <;> cases hvz : ρ₁ z <;> simp [hvy, hvz] at h ⊢
    rename_i xv zv
    cases hs : xv.setScalar m off ty zv <;> simp [hs] at h ⊢
    refine PWpResetOk_env_agree k (fun x hx => ?_) (fun j hj => hJ j hj) h
    by_cases hxy : x = y
    · subst hxy; simp [PValEnv.set]
    · simp only [PValEnv.set, hxy, ↓reduceIte]; exact hρ x (by simp [codeUsesVar, hx])
  | .setTag y cidx k, _, _, ρ₁, ρ₂, hρ, hJ, h => by
    rw [pwpResetOk_eq_10] at h ⊢
    rw [← hρ y (by simp [codeUsesVar])]
    cases hs : (ρ₁ y).bind (·.setTag cidx) <;> simp [hs] at h ⊢
    refine PWpResetOk_env_agree k (fun x hx => ?_) (fun j hj => hJ j hj) h
    by_cases hxy : x = y
    · subst hxy; simp [PValEnv.set]
    · simp only [PValEnv.set, hxy, ↓reduceIte]; exact hρ x (by simp [codeUsesVar, hx])
  | .inc _ _ _ k, _, _, _, _, hρ, hJ, h => by
    rw [pwpResetOk_eq_11] at h ⊢
    exact PWpResetOk_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
      (fun j hj => hJ j hj) h
  | .dec _ _ _ k, _, _, _, _, hρ, hJ, h => by
    rw [pwpResetOk_eq_12] at h ⊢
    exact PWpResetOk_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
      (fun j hj => hJ j hj) h
  | .del _ k, _, _, _, _, hρ, hJ, h => by
    rw [pwpResetOk_eq_13] at h ⊢
    exact PWpResetOk_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
      (fun j hj => hJ j hj) h

theorem PWpResetOkCtorAlts_env_agree {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (tag : Nat) :
    ∀ (alts : List (LcPat × LcCode)) {d₁ d₂ : Prop}, (d₁ → d₂) →
      ∀ {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv},
      (∀ x, altsUseVar x alts = true → ρ₁ x = ρ₂ x) →
      (∀ j, altsUseJp j alts = true → ∀ vs, J₁ j vs → J₂ j vs) →
      PWpResetOkCtorAlts ar Δ J₁ ρ₁ Q X tag alts d₁ →
      PWpResetOkCtorAlts ar Δ J₂ ρ₂ Q X tag alts d₂
  | [], _, _, hd, _, _, _, _, _, _, h => by rw [pwpResetOkCtorAlts_eq_1] at h ⊢; exact hd h
  | (.ctor ci _, b) :: rest, _, _, hd, _, _, _, _, hρ, hJ, h => by
    rw [pwpResetOkCtorAlts_eq_2] at h ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at h ⊢
      exact PWpResetOk_env_agree b (fun x hx => hρ x (by simp [altsUseVar, hx]))
        (fun j hj => hJ j (by simp [altsUseJp, hj])) h
    · rw [ite_eq_right hci] at h ⊢
      exact PWpResetOkCtorAlts_env_agree tag rest hd
        (fun x hx => hρ x (by simp [altsUseVar, hx]))
        (fun j hj => hJ j (by simp [altsUseJp, hj])) h
  | (.dflt, _) :: rest, _, _, hd, _, _, _, _, hρ, hJ, h => by
    rw [pwpResetOkCtorAlts_eq_3] at h ⊢
    exact PWpResetOkCtorAlts_env_agree tag rest hd
      (fun x hx => hρ x (by simp [altsUseVar, hx]))
      (fun j hj => hJ j (by simp [altsUseJp, hj])) h

theorem PWpResetOkDfltAlts_env_agree {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (alts : List (LcPat × LcCode)) {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv},
      (∀ x, altsUseVar x alts = true → ρ₁ x = ρ₂ x) →
      (∀ j, altsUseJp j alts = true → ∀ vs, J₁ j vs → J₂ j vs) →
      PWpResetOkDfltAlts ar Δ J₁ ρ₁ Q X alts → PWpResetOkDfltAlts ar Δ J₂ ρ₂ Q X alts
  | [], _, _, _, _, _, _, h => by rw [pwpResetOkDfltAlts_eq_1] at h; exact False.elim h
  | (.dflt, b) :: _, _, _, _, _, hρ, hJ, h => by
    rw [pwpResetOkDfltAlts_eq_2] at h ⊢
    exact PWpResetOk_env_agree b (fun x hx => hρ x (by simp [altsUseVar, hx]))
      (fun j hj => hJ j (by simp [altsUseJp, hj])) h
  | (.ctor _ _, _) :: rest, _, _, _, _, hρ, hJ, h => by
    rw [pwpResetOkDfltAlts_eq_3] at h ⊢
    exact PWpResetOkDfltAlts_env_agree rest
      (fun x hx => hρ x (by simp [altsUseVar, hx]))
      (fun j hj => hJ j (by simp [altsUseJp, hj])) h
end

mutual
/-- On `.reset`/`.reuse`-free code, `PWpResetOk` implies standard Tier-P `PWp`. -/
theorem PWpResetOk_to_PWp_of_noResetReuse {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) {J : PJEnv} {ρ : PValEnv},
      codeHasResetReuse c = false →
      PWpResetOk ar Δ J ρ Q X c → PWp ar Δ J ρ Q X c
  | .let_ _ ty v k, _, ρ, hrr, h => by
    simp only [codeHasResetReuse, Bool.or_eq_false_iff] at hrr
    rw [pwpResetOk_eq_1] at h; rw [pwp_eq_1]
    have hvEq : ∀ (K : PPost), PVal.wpResetOk ar Δ ρ ty v K X = PVal.wp ar Δ ρ ty v K X := by
      intro K; cases v <;> first | rfl | simp [valHasResetReuse] at hrr
    rw [hvEq] at h
    exact PVal.wp_conseq (PEnv.le_refl Δ)
      (fun _ hk => PWpResetOk_to_PWp_of_noResetReuse k hrr.2 hk) (fun _ hx => hx) h
  | .jp _ _ body k, _, _, hrr, h => by
    simp only [codeHasResetReuse, Bool.or_eq_false_iff] at hrr
    rw [pwpResetOk_eq_2] at h; rw [pwp_eq_2]
    intro Jj hcl
    exact PWpResetOk_to_PWp_of_noResetReuse k hrr.2
      (h Jj fun as hlen hb => hcl as hlen (PWpResetOk_to_PWp_of_noResetReuse body hrr.1 hb))
  | .jmp _ _, _, _, _, h => by rw [pwpResetOk_eq_3] at h; rw [pwp_eq_3]; exact h
  | .cases y alts, _, ρ, hrr, h => by
    rw [pwpResetOk_eq_4] at h; rw [pwp_eq_4]
    cases ht : (ρ y).bind PVal.tag? <;> simp [ht] at h ⊢
    exact PWpResetOkCtorAlts_to_PWp _ alts hrr
      (PWpResetOkDfltAlts_to_PWp alts hrr) h
  | .ret _, _, _, _, h => by rw [pwpResetOk_eq_5] at h; rw [pwp_eq_5]; exact h
  | .unreach, _, _, _, h => by rw [pwpResetOk_eq_6] at h; rw [pwp_eq_6]; exact h
  | .oset y i a k, _, ρ, hrr, h => by
    rw [pwpResetOk_eq_7] at h; rw [pwp_eq_7]
    cases h1 : ρ y <;> cases h2 : ρ.evalArg a <;> simp [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv <;> simp [hs] at h ⊢
    exact PWpResetOk_to_PWp_of_noResetReuse k hrr h
  | .uset y i z k, _, ρ, hrr, h => by
    rw [pwpResetOk_eq_8] at h; rw [pwp_eq_8]
    cases h1 : ρ y <;> cases h2 : ρ z <;> simp [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv <;> simp [hs] at h ⊢
    exact PWpResetOk_to_PWp_of_noResetReuse k hrr h
  | .sset y m off z ty k, _, ρ, hrr, h => by
    rw [pwpResetOk_eq_9] at h; rw [pwp_eq_9]
    cases h1 : ρ y <;> cases h2 : ρ z <;> simp [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setScalar m off ty yv <;> simp [hs] at h ⊢
    exact PWpResetOk_to_PWp_of_noResetReuse k hrr h
  | .setTag y cidx k, _, ρ, hrr, h => by
    rw [pwpResetOk_eq_10] at h; rw [pwp_eq_10]
    cases hs : (ρ y).bind (·.setTag cidx) <;> simp [hs] at h ⊢
    exact PWpResetOk_to_PWp_of_noResetReuse k hrr h
  | .inc _ _ _ k, _, _, hrr, h => by
    rw [pwpResetOk_eq_11] at h; rw [pwp_eq_11]; exact PWpResetOk_to_PWp_of_noResetReuse k hrr h
  | .dec _ _ _ k, _, _, hrr, h => by
    rw [pwpResetOk_eq_12] at h; rw [pwp_eq_12]; exact PWpResetOk_to_PWp_of_noResetReuse k hrr h
  | .del _ k, _, _, hrr, h => by
    rw [pwpResetOk_eq_13] at h; rw [pwp_eq_13]; exact PWpResetOk_to_PWp_of_noResetReuse k hrr h

theorem PWpResetOkCtorAlts_to_PWp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (tag : Nat) :
    ∀ (alts : List (LcPat × LcCode)) {d₁ d₂ : Prop},
      altsHasResetReuse alts = false → (d₁ → d₂) →
      ∀ {J : PJEnv} {ρ : PValEnv},
      PWpResetOkCtorAlts ar Δ J ρ Q X tag alts d₁ → PWpCtorAlts ar Δ J ρ Q X tag alts d₂
  | [], _, _, _, hd, _, _, h => by
    rw [pwpResetOkCtorAlts_eq_1] at h; rw [pwpCtorAlts_eq_1]; exact hd h
  | (.ctor ci _, b) :: rest, _, _, hrr, hd, _, _, h => by
    simp only [altsHasResetReuse, Bool.or_eq_false_iff] at hrr
    rw [pwpResetOkCtorAlts_eq_2] at h; rw [pwpCtorAlts_eq_2]
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at h ⊢; exact PWpResetOk_to_PWp_of_noResetReuse b hrr.1 h
    · rw [ite_eq_right hci] at h ⊢; exact PWpResetOkCtorAlts_to_PWp tag rest hrr.2 hd h
  | (.dflt, _) :: rest, _, _, hrr, hd, _, _, h => by
    simp only [altsHasResetReuse, Bool.or_eq_false_iff] at hrr
    rw [pwpResetOkCtorAlts_eq_3] at h; rw [pwpCtorAlts_eq_3]
    exact PWpResetOkCtorAlts_to_PWp tag rest hrr.2 hd h

theorem PWpResetOkDfltAlts_to_PWp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (alts : List (LcPat × LcCode)) {J : PJEnv} {ρ : PValEnv},
      altsHasResetReuse alts = false →
      PWpResetOkDfltAlts ar Δ J ρ Q X alts → PWpDfltAlts ar Δ J ρ Q X alts
  | [], _, _, _, h => by rw [pwpResetOkDfltAlts_eq_1] at h; exact False.elim h
  | (.dflt, b) :: _, _, _, hrr, h => by
    simp only [altsHasResetReuse, Bool.or_eq_false_iff] at hrr
    rw [pwpResetOkDfltAlts_eq_2] at h; rw [pwpDfltAlts_eq_2]
    exact PWpResetOk_to_PWp_of_noResetReuse b hrr.1 h
  | (.ctor _ _, _) :: rest, _, _, hrr, h => by
    simp only [altsHasResetReuse, Bool.or_eq_false_iff] at hrr
    rw [pwpResetOkDfltAlts_eq_3] at h; rw [pwpDfltAlts_eq_3]
    exact PWpResetOkDfltAlts_to_PWp rest hrr.2 h
end

/-! ### Preservation of `codeHasReset = false`, `TokenPureWf`, and `ExpandPureWf` -/

private theorem osetChain_noReset (tok idx : Nat) :
    ∀ (as : List LcArg) (k : LcCode),
      codeHasReset k = false → codeHasReset (osetChain tok idx as k) = false
  | [], _, hk => hk
  | _ :: as, k, hk => osetChain_noReset tok (idx + 1) as k hk

private theorem releaseFieldsM_noReset (orig : Nat) :
    ∀ (fi rem m : Nat) (k : LcCode),
      codeHasReset k = false → codeHasReset ((releaseFieldsM orig fi rem k).run m).1 = false
  | _, 0, _, _, hk => hk
  | fi, r + 1, m, k, hk => by
    unfold releaseFieldsM
    rw [passM_bind_run, freshId_run, passM_bind_run, passM_pure_run]
    exact releaseFieldsM_noReset orig (fi + 1) r (m + 1) k hk

mutual
private theorem processResetContM_noReset (tok orig shParam : Nat) :
    ∀ (c : LcCode) (n : Nat),
      codeHasReset c = false →
      codeHasReset ((processResetContM tok orig shParam c).run n).1 = false
  | .dec y m chk k, n, h => by
    rw [processResetContM_eq_1, passM_bind_run]
    have ih := processResetContM_noReset tok orig shParam k n h
    cases y == tok && m == 1 <;> simp only [↓reduceIte, Bool.false_eq_true, passM_pure_run,
      codeHasReset] <;> exact ih
  | .let_ z ty v k, n, h => by
    simp only [codeHasReset, Bool.or_eq_false_iff] at h
    by_cases hru : ∃ y ci upd args, v = .reuse y ci upd args
    · rcases hru with ⟨y, ci, upd, args, rfl⟩
      rw [processResetContM_eq_2, passM_bind_run]
      let rk := (processResetContM tok orig shParam k).run n
      have ih : codeHasReset rk.1 = false := processResetContM_noReset tok orig shParam k n h.2
      by_cases hyt : (y == tok) = true
      · simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
          hyt, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
        have hf : codeHasReset
            (if upd then .setTag tok ci.cidx (osetChain tok 0 args (.jmp rk.2 [.var tok]))
             else osetChain tok 0 args (.jmp rk.2 [.var tok])) = false := by
          cases upd <;> exact osetChain_noReset tok 0 args _ rfl
        simp [codeHasReset, altsHasReset, valIsReset, ih, hf]
      · have hytF := Bool.eq_false_iff.mpr hyt
        simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
          hytF, Bool.false_eq_true, ↓reduceIte, passM_pure_run, codeHasReset, valIsReset,
          Bool.false_or]
        exact ih
    · have hnr : ∀ y ci u as, v ≠ .reuse y ci u as := fun y ci u as hm => hru ⟨y, ci, u, as, hm⟩
      rw [processResetContM_eq_3 _ _ _ _ _ _ _ hnr]
      by_cases hzt : (z == tok) = true
      · simp only [hzt, ↓reduceIte, passM_pure_run, codeHasReset, h.1, h.2]; rfl
      · have hztF := Bool.eq_false_iff.mpr hzt
        simp only [hztF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run,
          codeHasReset, h.1, Bool.false_or]
        exact processResetContM_noReset tok orig shParam k n h.2
  | .jp _ ps body k, n, h => by
    simp only [codeHasReset, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_4, passM_bind_run]
    let rk := (processResetContM tok orig shParam k).run n
    have ihK : codeHasReset rk.1 = false := processResetContM_noReset tok orig shParam k n h.2
    by_cases hsh : ps.any (·.id == tok) = true
    · simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
        hsh, ↓reduceIte, passM_pure_run, codeHasReset, h.1, ihK]; rfl
    · have hshF := Bool.eq_false_iff.mpr hsh
      simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
        hshF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run, codeHasReset,
        processResetContM_noReset tok orig shParam body rk.2 h.1, ihK]; rfl
  | .cases _ alts, n, h => by
    rw [processResetContM_eq_5, passM_bind_run, passM_pure_run]
    exact processResetContAltsM_noReset tok orig shParam alts n h
  | .oset _ _ _ k, n, h => by
    rw [processResetContM_eq_6, passM_bind_run, passM_pure_run]
    exact processResetContM_noReset tok orig shParam k n h
  | .uset _ _ _ k, n, h => by
    rw [processResetContM_eq_7, passM_bind_run, passM_pure_run]
    exact processResetContM_noReset tok orig shParam k n h
  | .sset _ _ _ _ _ k, n, h => by
    rw [processResetContM_eq_8, passM_bind_run, passM_pure_run]
    exact processResetContM_noReset tok orig shParam k n h
  | .setTag _ _ k, n, h => by
    rw [processResetContM_eq_9, passM_bind_run, passM_pure_run]
    exact processResetContM_noReset tok orig shParam k n h
  | .inc _ _ _ k, n, h => by
    rw [processResetContM_eq_10, passM_bind_run, passM_pure_run]
    exact processResetContM_noReset tok orig shParam k n h
  | .del _ k, n, h => by
    rw [processResetContM_eq_11, passM_bind_run, passM_pure_run]
    exact processResetContM_noReset tok orig shParam k n h
  | .jmp _ _, _, _ | .ret _, _, _ | .unreach, _, _ => by
    dsimp only [processResetContM]; rw [passM_pure_run]; rfl

private theorem processResetContAltsM_noReset (tok orig shParam : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat),
      altsHasReset alts = false →
      altsHasReset ((processResetContAltsM tok orig shParam alts).run n).1 = false
  | [], _, _ => by rw [processResetContAltsM_eq_1, passM_pure_run]; rfl
  | (_, b) :: rest, n, h => by
    simp only [altsHasReset, Bool.or_eq_false_iff] at h
    rw [processResetContAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    simp only [altsHasReset, Bool.or_eq_false_iff]
    exact ⟨processResetContM_noReset tok orig shParam b n h.1,
      processResetContAltsM_noReset tok orig shParam rest _ h.2⟩
end

private theorem osetChain_tokenPureWf (t tok idx : Nat) (htne : tok ≠ t) :
    ∀ (as : List LcArg) (k : LcCode),
      argsUseVar t as = false → TokenPureWf t k = true →
      TokenPureWf t (osetChain tok idx as k) = true
  | [], _, _, hk => hk
  | a :: as, k, ha, hk => by
    simp only [argsUseVar, Bool.or_eq_false_iff] at ha
    simp only [osetChain, TokenPureWf, bne_iff_ne.mpr htne, ha.1, Bool.true_and, Bool.not_false]
    exact osetChain_tokenPureWf t tok (idx + 1) htne as k ha.2 hk

private theorem osetChain_expandPureWf (tok idx : Nat) :
    ∀ (as : List LcArg) (k : LcCode),
      ExpandPureWf k = true → ExpandPureWf (osetChain tok idx as k) = true
  | [], _, hk => hk
  | _ :: as, k, hk => osetChain_expandPureWf tok (idx + 1) as k hk

private theorem releaseFieldsM_tokenPureWf (t orig : Nat) (hone : orig ≠ t) :
    ∀ (fi rem m : Nat) (k : LcCode),
      t < m → TokenPureWf t k = true →
      TokenPureWf t ((releaseFieldsM orig fi rem k).run m).1 = true
  | _, 0, _, _, _, hk => hk
  | fi, r + 1, m, k, htm, hk => by
    unfold releaseFieldsM
    rw [passM_bind_run, freshId_run, passM_bind_run, passM_pure_run]
    dsimp only
    have ih := releaseFieldsM_tokenPureWf t orig hone (fi + 1) r (m + 1) k
      (Nat.lt_succ_of_lt htm) hk
    have h1 : (orig == t) = false := beq_false_of_ne hone
    have h2 : (m == t) = false := beq_false_of_ne (Nat.ne_of_gt htm)
    have h3 : (orig != t) = true := bne_iff_ne.mpr hone
    simp [TokenPureWf, valUsesVar, argUsesVar, h1, h2, h3, ih]

private theorem releaseFieldsM_expandPureWf (orig : Nat) :
    ∀ (fi rem m : Nat) (k : LcCode),
      ExpandPureWf k = true → ExpandPureWf ((releaseFieldsM orig fi rem k).run m).1 = true
  | _, 0, _, _, hk => hk
  | fi, r + 1, m, k, hk => by
    unfold releaseFieldsM
    rw [passM_bind_run, freshId_run, passM_bind_run, passM_pure_run]
    exact releaseFieldsM_expandPureWf orig (fi + 1) r (m + 1) k hk

private theorem osetChain_not_uses (x tok idx : Nat) (hne : tok ≠ x) :
    ∀ (as : List LcArg) (k : LcCode),
      argsUseVar x as = false → codeUsesVar x k = false →
      codeUsesVar x (osetChain tok idx as k) = false
  | [], _, _, hk => hk
  | a :: as, k, ha, hk => by
    simp only [argsUseVar, Bool.or_eq_false_iff] at ha
    simp only [osetChain, codeUsesVar, beq_false_of_ne hne, ha.1, Bool.false_or]
    exact osetChain_not_uses x tok (idx + 1) hne as k ha.2 hk

mutual
private theorem processResetContM_not_uses_other (tok orig shParam x : Nat)
    (hxTok : tok ≠ x) (hxSh : shParam ≠ x) :
    ∀ (c : LcCode) (n : Nat),
      x < n → codeUsesVar x c = false →
      codeUsesVar x ((processResetContM tok orig shParam c).run n).1 = false
  | .dec y m chk k, n, hxn, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_1, passM_bind_run]
    have ih := processResetContM_not_uses_other tok orig shParam x hxTok hxSh k n hxn h.2
    by_cases hc : (y == tok && m == 1) = true
    · simp only [hc, ↓reduceIte, passM_pure_run, codeUsesVar, beq_false_of_ne hxTok, Bool.false_or]
      exact ih
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, passM_pure_run, codeUsesVar,
        h.1, Bool.false_or]
      exact ih
  | .let_ z ty v k, n, hxn, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    by_cases hru : ∃ y ci upd args, v = .reuse y ci upd args
    · rcases hru with ⟨y, ci, upd, args, rfl⟩
      simp only [valUsesVar, Bool.or_eq_false_iff] at h
      rw [processResetContM_eq_2, passM_bind_run]
      have hrkLe := (processResetContM_jp_fresh tok orig shParam k n).1
      rcases hrk : (processResetContM tok orig shParam k).run n with ⟨k', n'⟩
      rw [hrk] at hrkLe
      dsimp only at hrkLe ⊢
      by_cases hyt : (y == tok) = true
      · simp only [hyt, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
        have hbody : (!paramsHasId x [{ id := z, ty := ty }] && codeUsesVar x k') = false := by
          by_cases hzx : z = x
          · subst hzx; simp [paramsHasId]
          · have hzne : (z != x) = true := bne_iff_ne.mpr hzx
            have hkF : codeUsesVar x k = false := by simpa [hzne] using h.2
            have ih := processResetContM_not_uses_other tok orig shParam x hxTok hxSh k n hxn hkF
            rw [hrk] at ih
            simp [paramsHasId, beq_false_of_ne hzx, ih]
        have hjmpT : codeUsesVar x (.jmp n' [.var tok]) = false := by
          simp [codeUsesVar, argsUseVar, argUsesVar, beq_false_of_ne hxTok]
        have hsets := osetChain_not_uses x tok 0 hxTok args (.jmp n' [.var tok]) h.1.2 hjmpT
        have hfast : codeUsesVar x
            (if upd then .setTag tok ci.cidx (osetChain tok 0 args (.jmp n' [.var tok]))
             else osetChain tok 0 args (.jmp n' [.var tok])) = false := by
          cases upd <;> simp [codeUsesVar, beq_false_of_ne hxTok, hsets]
        have hfaNe : n' + 1 ≠ x := by omega
        simp [codeUsesVar, altsUseVar, valUsesVar, argsUseVar, argUsesVar, hbody,
          beq_false_of_ne hxSh, hfast, h.1.2, beq_false_of_ne hfaNe]
      · have hytF := Bool.eq_false_iff.mpr hyt
        simp only [hytF, Bool.false_eq_true, ↓reduceIte, passM_pure_run, codeUsesVar, valUsesVar]
        by_cases hzx : z = x
        · subst hzx; simp [h.1.1, h.1.2]
        · have hzne : (z != x) = true := bne_iff_ne.mpr hzx
          have hkF : codeUsesVar x k = false := by simpa [hzne] using h.2
          have ih := processResetContM_not_uses_other tok orig shParam x hxTok hxSh k n hxn hkF
          rw [hrk] at ih
          simp [h.1.1, h.1.2, hzne, ih]
    · have hnr : ∀ y ci u as, v ≠ .reuse y ci u as := fun y ci u as hm => hru ⟨y, ci, u, as, hm⟩
      rw [processResetContM_eq_3 _ _ _ _ _ _ _ hnr]
      by_cases hzt : (z == tok) = true
      · simp only [hzt, ↓reduceIte, passM_pure_run, codeUsesVar, h.1, h.2]; rfl
      · have hztF := Bool.eq_false_iff.mpr hzt
        simp only [hztF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run,
          codeUsesVar]
        by_cases hzx : z = x
        · subst hzx; simp [h.1]
        · have hzne : (z != x) = true := bne_iff_ne.mpr hzx
          have hkF : codeUsesVar x k = false := by simpa [hzne] using h.2
          simp [h.1, hzne,
            processResetContM_not_uses_other tok orig shParam x hxTok hxSh k n hxn hkF]
  | .jp _ ps body k, n, hxn, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_4, passM_bind_run]
    have hrkLe := (processResetContM_jp_fresh tok orig shParam k n).1
    have ihK := processResetContM_not_uses_other tok orig shParam x hxTok hxSh k n hxn h.2
    rcases hrk : (processResetContM tok orig shParam k).run n with ⟨k', n'⟩
    rw [hrk] at hrkLe ihK
    dsimp only at hrkLe ihK ⊢
    by_cases hsh : ps.any (·.id == tok) = true
    · simp only [hsh, ↓reduceIte, passM_pure_run, codeUsesVar]
      simp [h.1, ihK]
    · have hshF := Bool.eq_false_iff.mpr hsh
      simp only [hshF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run, codeUsesVar]
      cases hpx : paramsHasId x ps with
      | true => simp [ihK]
      | false =>
        have hbF : codeUsesVar x body = false := by simpa [hpx] using h.1
        simp [processResetContM_not_uses_other tok orig shParam x hxTok hxSh body n'
          (Nat.lt_of_lt_of_le hxn hrkLe) hbF, ihK]
  | .cases y alts, n, hxn, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_5, passM_bind_run, passM_pure_run]
    simp [codeUsesVar, h.1,
      processResetContAltsM_not_uses_other tok orig shParam x hxTok hxSh alts n hxn h.2]
  | .oset y _ a k, n, hxn, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_6, passM_bind_run, passM_pure_run]
    simp [codeUsesVar, h.1.1, h.1.2,
      processResetContM_not_uses_other tok orig shParam x hxTok hxSh k n hxn h.2]
  | .uset y _ w k, n, hxn, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_7, passM_bind_run, passM_pure_run]
    simp [codeUsesVar, h.1.1, h.1.2,
      processResetContM_not_uses_other tok orig shParam x hxTok hxSh k n hxn h.2]
  | .sset y _ _ w _ k, n, hxn, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_8, passM_bind_run, passM_pure_run]
    simp [codeUsesVar, h.1.1, h.1.2,
      processResetContM_not_uses_other tok orig shParam x hxTok hxSh k n hxn h.2]
  | .setTag y _ k, n, hxn, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_9, passM_bind_run, passM_pure_run]
    simp [codeUsesVar, h.1,
      processResetContM_not_uses_other tok orig shParam x hxTok hxSh k n hxn h.2]
  | .inc y _ _ k, n, hxn, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_10, passM_bind_run, passM_pure_run]
    simp [codeUsesVar, h.1,
      processResetContM_not_uses_other tok orig shParam x hxTok hxSh k n hxn h.2]
  | .del y k, n, hxn, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [processResetContM_eq_11, passM_bind_run, passM_pure_run]
    simp [codeUsesVar, h.1,
      processResetContM_not_uses_other tok orig shParam x hxTok hxSh k n hxn h.2]
  | .jmp _ _, _, _, h | .ret _, _, _, h | .unreach, _, _, h => by
    dsimp only [processResetContM]; rw [passM_pure_run]; exact h

private theorem processResetContAltsM_not_uses_other (tok orig shParam x : Nat)
    (hxTok : tok ≠ x) (hxSh : shParam ≠ x) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat),
      x < n → altsUseVar x alts = false →
      altsUseVar x ((processResetContAltsM tok orig shParam alts).run n).1 = false
  | [], _, _, _ => by rw [processResetContAltsM_eq_1, passM_pure_run]; rfl
  | (_, b) :: rest, n, hxn, h => by
    simp only [altsUseVar, Bool.or_eq_false_iff] at h
    rw [processResetContAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    have hrbLe := (processResetContM_jp_fresh tok orig shParam b n).1
    have ihB := processResetContM_not_uses_other tok orig shParam x hxTok hxSh b n hxn h.1
    rcases hrb : (processResetContM tok orig shParam b).run n with ⟨b', nb⟩
    rw [hrb] at hrbLe ihB
    dsimp only at hrbLe ihB ⊢
    simp [altsUseVar, ihB,
      processResetContAltsM_not_uses_other tok orig shParam x hxTok hxSh rest nb
        (Nat.lt_of_lt_of_le hxn hrbLe) h.2]
end

mutual
private theorem expandResetReuseM_not_uses (x : Nat) :
    ∀ (c : LcCode) (seed : Nat),
      x < seed → codeMaxId c < seed → codeUsesVar x c = false →
      codeUsesVar x ((expandResetReuseM c).run seed).1 = false
  | .let_ tok ty v k, seed, hxSeed, hmax, h => by
    by_cases hres : ∃ n orig, v = .reset n orig
    · rcases hres with ⟨n, orig, rfl⟩
      simp only [codeMaxId, valMaxId, Nat.max_lt] at hmax
      simp only [codeUsesVar, valUsesVar, Bool.or_eq_false_iff] at h
      have horigNe : orig ≠ x := beq_eq_false_iff_ne.mp h.1
      rw [expandResetReuseM_eq_1, passM_bind_run]
      have hseedLe := (expandResetReuseM_maxId k seed hmax.2.2).1
      rcases hrE : (expandResetReuseM k).run seed with ⟨kExp, nExp⟩
      rw [hrE] at hseedLe
      dsimp only at hseedLe ⊢
      by_cases hcond : (!ty.isScalar && ty.width == 64 && tok != orig) = true
      · simp only [hcond, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
        have hnProcLe :=
          (processResetContM_jp_fresh tok orig (nExp + 1) kExp (nExp + 1 + 1 + 1 + 1)).1
        rcases hrP : (processResetContM tok orig (nExp + 1) kExp).run (nExp + 1 + 1 + 1 + 1) with
          ⟨kProc, nProc⟩
        rw [hrP] at hnProcLe
        dsimp only at hnProcLe ⊢
        have hbody :
            (!paramsHasId x [{ id := tok, ty := ty }, { id := nExp + 1, ty := .uint8 }] &&
              codeUsesVar x kProc) = false := by
          by_cases htx : tok = x
          · subst htx; simp [paramsHasId]
          · have htne : (tok != x) = true := bne_iff_ne.mpr htx
            have hkF : codeUsesVar x k = false := by simpa [htne] using h.2
            have ihK := expandResetReuseM_not_uses x k seed hxSeed hmax.2.2 hkF
            rw [hrE] at ihK
            have hproc := processResetContM_not_uses_other tok orig (nExp + 1) x htx
              (by omega) kExp (nExp + 1 + 1 + 1 + 1) (by omega) ihK
            rw [hrP] at hproc
            simp [paramsHasId, beq_false_of_ne htx, beq_false_of_ne (by omega : nExp + 1 ≠ x),
              hproc]
        have hjmpF : codeUsesVar x (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) = false := by
          simp [codeUsesVar, argsUseVar, argUsesVar, beq_false_of_ne horigNe,
            beq_false_of_ne (by omega : nExp + 1 + 1 ≠ x)]
        have hfast := releaseFieldsM_not_uses_lt orig 0 n nProc x
          (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) (by omega) horigNe hjmpF
        simp [codeUsesVar, altsUseVar, valUsesVar, argsUseVar, argUsesVar, hbody,
          beq_false_of_ne horigNe, beq_false_of_ne (by omega : nExp + 1 + 1 ≠ x),
          beq_false_of_ne (by omega : nExp + 1 + 1 + 1 ≠ x), hfast]
      · have hcondF := Bool.eq_false_iff.mpr hcond
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte, passM_pure_run, codeUsesVar, valUsesVar]
        by_cases htx : tok = x
        · subst htx; simp [beq_false_of_ne horigNe]
        · have htne : (tok != x) = true := bne_iff_ne.mpr htx
          have hkF : codeUsesVar x k = false := by simpa [htne] using h.2
          have ihK := expandResetReuseM_not_uses x k seed hxSeed hmax.2.2 hkF
          rw [hrE] at ihK
          simp [beq_false_of_ne horigNe, htne, ihK]
    · have hnr : ∀ m o, v ≠ .reset m o := fun m o hm => hres ⟨m, o, hm⟩
      simp only [codeMaxId, Nat.max_lt] at hmax
      simp only [codeUsesVar, Bool.or_eq_false_iff] at h
      rw [expandResetReuseM_eq_2 _ _ _ _ hnr, passM_bind_run, passM_pure_run]
      simp only [codeUsesVar]
      by_cases htx : tok = x
      · subst htx; simp [h.1]
      · have htne : (tok != x) = true := bne_iff_ne.mpr htx
        have hkF : codeUsesVar x k = false := by simpa [htne] using h.2
        simp [h.1, htne, expandResetReuseM_not_uses x k seed hxSeed hmax.2.2 hkF]
  | .jp _ ps body k, seed, hxSeed, hmax, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [expandResetReuseM_eq_3, passM_bind_run, passM_bind_run, passM_pure_run]
    have hrbLe := (expandResetReuseM_maxId body seed hmax.2.2.1).1
    rcases hrb : (expandResetReuseM body).run seed with ⟨body', nb⟩
    rw [hrb] at hrbLe
    dsimp only at hrbLe ⊢
    have ihK := expandResetReuseM_not_uses x k nb (Nat.lt_of_lt_of_le hxSeed hrbLe)
      (Nat.lt_of_lt_of_le hmax.2.2.2 hrbLe) h.2
    cases hpx : paramsHasId x ps with
    | true => simp [codeUsesVar, hpx, ihK]
    | false =>
      have hbF : codeUsesVar x body = false := by simpa [hpx] using h.1
      have ihB := expandResetReuseM_not_uses x body seed hxSeed hmax.2.2.1 hbF
      rw [hrb] at ihB
      simp [codeUsesVar, hpx, ihB, ihK]
  | .cases y alts, seed, hxSeed, hmax, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [expandResetReuseM_eq_4, passM_bind_run, passM_pure_run]
    simp [codeUsesVar, h.1, expandAltsM_not_uses x alts seed hxSeed hmax.2 h.2]
  | .oset y _ a k, seed, hxSeed, hmax, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [expandResetReuseM_eq_5, passM_bind_run, passM_pure_run]
    simp [codeUsesVar, h.1.1, h.1.2, expandResetReuseM_not_uses x k seed hxSeed hmax.2.2 h.2]
  | .uset y _ w k, seed, hxSeed, hmax, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [expandResetReuseM_eq_6, passM_bind_run, passM_pure_run]
    simp [codeUsesVar, h.1.1, h.1.2, expandResetReuseM_not_uses x k seed hxSeed hmax.2.2 h.2]
  | .sset y _ _ w _ k, seed, hxSeed, hmax, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [expandResetReuseM_eq_7, passM_bind_run, passM_pure_run]
    simp [codeUsesVar, h.1.1, h.1.2, expandResetReuseM_not_uses x k seed hxSeed hmax.2.2 h.2]
  | .setTag y _ k, seed, hxSeed, hmax, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [expandResetReuseM_eq_8, passM_bind_run, passM_pure_run]
    simp [codeUsesVar, h.1, expandResetReuseM_not_uses x k seed hxSeed hmax.2 h.2]
  | .inc y _ _ k, seed, hxSeed, hmax, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [expandResetReuseM_eq_9, passM_bind_run, passM_pure_run]
    simp [codeUsesVar, h.1, expandResetReuseM_not_uses x k seed hxSeed hmax.2 h.2]
  | .dec y _ _ k, seed, hxSeed, hmax, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [expandResetReuseM_eq_10, passM_bind_run, passM_pure_run]
    simp [codeUsesVar, h.1, expandResetReuseM_not_uses x k seed hxSeed hmax.2 h.2]
  | .del y k, seed, hxSeed, hmax, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [codeUsesVar, Bool.or_eq_false_iff] at h
    rw [expandResetReuseM_eq_11, passM_bind_run, passM_pure_run]
    simp [codeUsesVar, h.1, expandResetReuseM_not_uses x k seed hxSeed hmax.2 h.2]
  | .jmp _ _, _, _, _, h | .ret _, _, _, _, h | .unreach, _, _, _, h => by
    dsimp only [expandResetReuseM]; rw [passM_pure_run]; exact h

private theorem expandAltsM_not_uses (x : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (seed : Nat),
      x < seed → altsMaxId alts < seed → altsUseVar x alts = false →
      altsUseVar x ((expandAltsM alts).run seed).1 = false
  | [], _, _, _, _ => by rw [expandAltsM_eq_1, passM_pure_run]; rfl
  | (_, b) :: rest, seed, hxSeed, hmax, h => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [altsUseVar, Bool.or_eq_false_iff] at h
    rw [expandAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    have hrbLe := (expandResetReuseM_maxId b seed hmax.1).1
    have ihB := expandResetReuseM_not_uses x b seed hxSeed hmax.1 h.1
    rcases hrb : (expandResetReuseM b).run seed with ⟨b', nb⟩
    rw [hrb] at hrbLe ihB
    dsimp only at hrbLe ihB ⊢
    simp [altsUseVar, ihB,
      expandAltsM_not_uses x rest nb (Nat.lt_of_lt_of_le hxSeed hrbLe)
        (Nat.lt_of_lt_of_le hmax.2 hrbLe) h.2]
end

mutual
private theorem processResetContM_preserves_tokenPureWf (t tok orig shParam : Nat)
    (htTok : tok ≠ t) (htSh : shParam ≠ t) :
    ∀ (c : LcCode) (n : Nat),
      t < n → TokenPureWf t c = true →
      TokenPureWf t ((processResetContM tok orig shParam c).run n).1 = true
  | .dec y m chk k, n, htn, h => by
    simp only [TokenPureWf] at h
    rw [processResetContM_eq_1, passM_bind_run]
    have ih := processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh k n htn h
    by_cases hc : (y == tok && m == 1) = true
    · simp only [hc, ↓reduceIte, passM_pure_run, TokenPureWf, bne_iff_ne.mpr htTok, Bool.true_and]
      exact ih
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, passM_pure_run, TokenPureWf]; exact ih
  | .let_ z ty v k, n, htn, h => by
    by_cases hru : ∃ y ci upd args, v = .reuse y ci upd args
    · rcases hru with ⟨y, ci, upd, args, rfl⟩
      simp only [TokenPureWf, Bool.and_eq_true] at h
      have hargsT : argsUseVar t args = false := by simpa using h.1.2
      rw [processResetContM_eq_2, passM_bind_run]
      have hrkLe := (processResetContM_jp_fresh tok orig shParam k n).1
      rcases hrk : (processResetContM tok orig shParam k).run n with ⟨k', n'⟩
      rw [hrk] at hrkLe
      dsimp only at hrkLe ⊢
      by_cases hyt : (y == tok) = true
      · have hyEq : y = tok := beq_iff_eq.mp hyt
        subst hyEq
        have hytT : (y == t) = false := beq_false_of_ne htTok
        simp only [hytT, Bool.false_eq_true, ↓reduceIte] at h
        have ih : TokenPureWf t k' = true := by
          have := processResetContM_preserves_tokenPureWf t y orig shParam htTok htSh k n htn h.2
          rwa [hrk] at this
        simp only [beq_self_eq_true, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
        have hjmpU : codeUsesVar t (.jmp n' [.var y]) = false := by
          simp [codeUsesVar, argsUseVar, argUsesVar, beq_false_of_ne htTok]
        have hsetsU := osetChain_not_uses t y 0 htTok args (.jmp n' [.var y]) hargsT hjmpU
        have hfastU : codeUsesVar t
            (if upd then .setTag y ci.cidx (osetChain y 0 args (.jmp n' [.var y]))
             else osetChain y 0 args (.jmp n' [.var y])) = false := by
          cases upd <;> simp [codeUsesVar, beq_false_of_ne htTok, hsetsU]
        have hfastND : NoTokenDec1 t
            (if upd then .setTag y ci.cidx (osetChain y 0 args (.jmp n' [.var y]))
             else osetChain y 0 args (.jmp n' [.var y])) = true := by
          have ho := osetChain_noTokenDec1 t y 0 args (.jmp n' [.var y]) rfl
          cases upd <;> exact ho
        have hfaNe : n' + 1 ≠ t := by omega
        have hkOuterU : codeUsesVar t
            (.cases shParam
              [ (.ctor 0 "Bool.false",
                  if upd then .setTag y ci.cidx (osetChain y 0 args (.jmp n' [.var y]))
                  else osetChain y 0 args (.jmp n' [.var y]))
              , (.ctor 1 "Bool.true",
                  .let_ (n' + 1) ty (.ctor ci args) (.jmp n' [.var (n' + 1)])) ]) = false := by
          simp [codeUsesVar, altsUseVar, valUsesVar, argsUseVar, argUsesVar,
            beq_false_of_ne htSh, hfastU, hargsT, beq_false_of_ne hfaNe]
        have hkOuterND : NoTokenDec1 t
            (.cases shParam
              [ (.ctor 0 "Bool.false",
                  if upd then .setTag y ci.cidx (osetChain y 0 args (.jmp n' [.var y]))
                  else osetChain y 0 args (.jmp n' [.var y]))
              , (.ctor 1 "Bool.true",
                  .let_ (n' + 1) ty (.ctor ci args) (.jmp n' [.var (n' + 1)])) ]) = true := by
          simp [NoTokenDec1, altsNoTokenDec1, hfastND]
        dsimp only [TokenPureWf]
        simp [hkOuterU, hkOuterND, ih]
      · have hytF := Bool.eq_false_iff.mpr hyt
        simp only [hytF, Bool.false_eq_true, ↓reduceIte, passM_pure_run, TokenPureWf,
          Bool.and_eq_true]
        refine ⟨h.1, ?_⟩
        by_cases hyEqT : (y == t) = true
        · simp only [hyEqT, ↓reduceIte, Bool.and_eq_true] at h ⊢
          have hkU : codeUsesVar t k = false := by simpa using h.2.1
          have hnu := processResetContM_not_uses_other tok orig shParam t htTok htSh k n htn hkU
          have hnd := processResetContM_noTokenDec1 t tok orig shParam k n h.2.2
          rw [hrk] at hnu hnd
          exact ⟨by simp [hnu], hnd⟩
        · have hyNeT := Bool.eq_false_iff.mpr hyEqT
          simp only [hyNeT, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have ih :=
            processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh k n htn h.2
          rwa [hrk] at ih
    · have hnr : ∀ y ci u as, v ≠ .reuse y ci u as := fun y ci u as hm => hru ⟨y, ci, u, as, hm⟩
      rw [processResetContM_eq_3 _ _ _ _ _ _ _ hnr]
      by_cases hzt : (z == tok) = true
      · simp only [hzt, ↓reduceIte, passM_pure_run]; exact h
      · have hztF := Bool.eq_false_iff.mpr hzt
        simp only [hztF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
        cases v with
        | reset m o =>
          simp only [TokenPureWf, Bool.and_eq_true] at h ⊢
          refine ⟨h.1, ?_⟩
          cases hzt0 : (z == t) with
          | true => rfl
          | false =>
            simp only [hzt0, Bool.false_or] at h ⊢
            exact processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh k n htn h.2
        | reuse y ci u as => exfalso; exact hnr y ci u as rfl
        | lit _ | erased | ap _ _ | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
        | fap _ _ | pap _ _ | box _ _ | unbox _ | isShared _ =>
          simp only [TokenPureWf, Bool.and_eq_true] at h ⊢
          refine ⟨h.1, ?_⟩
          cases hzt0 : (z == t) with
          | true => rfl
          | false =>
            simp only [hzt0, Bool.false_or] at h ⊢
            exact processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh k n htn h.2
  | .jp _ ps body k, n, htn, h => by
    unfold TokenPureWf at h
    rw [processResetContM_eq_4, passM_bind_run]
    have hrkLe := (processResetContM_jp_fresh tok orig shParam k n).1
    rcases hrk : (processResetContM tok orig shParam k).run n with ⟨k', n'⟩
    rw [hrk] at hrkLe
    dsimp only at hrkLe ⊢
    by_cases hsh : ps.any (·.id == tok) = true
    · simp only [hsh, ↓reduceIte, passM_pure_run]
      unfold TokenPureWf
      cases hpt : ps.any (·.id == t) with
      | true =>
        simp only [hpt, Bool.true_or, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
        rcases h with hkT | ⟨⟨hkU, hkND⟩, _⟩
        · have ih :=
            processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh k n htn hkT
          rw [hrk] at ih
          exact Or.inl ih
        · have hkUF : codeUsesVar t k = false := by simpa using hkU
          have ih := processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh
            k n htn (tokenPureWf_of_not_uses t k hkND hkUF)
          rw [hrk] at ih
          exact Or.inl ih
      | false =>
        simp only [hpt, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
        rcases h with ⟨⟨hbU, hbND⟩, hkT⟩ | ⟨⟨hkU, hkND⟩, hbT⟩
        · have ih :=
            processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh k n htn hkT
          rw [hrk] at ih
          exact Or.inl ⟨⟨hbU, hbND⟩, ih⟩
        · have hkUF : codeUsesVar t k = false := by simpa using hkU
          have hnu := processResetContM_not_uses_other tok orig shParam t htTok htSh k n htn hkUF
          have hnd := processResetContM_noTokenDec1 t tok orig shParam k n hkND
          rw [hrk] at hnu hnd
          exact Or.inr ⟨⟨by simp [hnu], hnd⟩, hbT⟩
    · have hshF := Bool.eq_false_iff.mpr hsh
      simp only [hshF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
      unfold TokenPureWf
      cases hpt : ps.any (·.id == t) with
      | true =>
        simp only [hpt, Bool.true_or, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
        rcases h with hkT | ⟨⟨hkU, hkND⟩, _⟩
        · have ih :=
            processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh k n htn hkT
          rw [hrk] at ih
          exact Or.inl ih
        · have hkUF : codeUsesVar t k = false := by simpa using hkU
          have ih := processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh
            k n htn (tokenPureWf_of_not_uses t k hkND hkUF)
          rw [hrk] at ih
          exact Or.inl ih
      | false =>
        simp only [hpt, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
        rcases h with ⟨⟨hbU, hbND⟩, hkT⟩ | ⟨⟨hkU, hkND⟩, hbT⟩
        · have hbUF : codeUsesVar t body = false := by simpa using hbU
          have ihK :=
            processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh k n htn hkT
          rw [hrk] at ihK
          exact Or.inl ⟨⟨by simp [
              processResetContM_not_uses_other tok orig shParam t htTok htSh body n'
                (Nat.lt_of_lt_of_le htn hrkLe) hbUF],
            processResetContM_noTokenDec1 t tok orig shParam body n' hbND⟩, ihK⟩
        · have hkUF : codeUsesVar t k = false := by simpa using hkU
          have hnu := processResetContM_not_uses_other tok orig shParam t htTok htSh k n htn hkUF
          have hnd := processResetContM_noTokenDec1 t tok orig shParam k n hkND
          rw [hrk] at hnu hnd
          exact Or.inr ⟨⟨by simp [hnu], hnd⟩,
            processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh body n'
              (Nat.lt_of_lt_of_le htn hrkLe) hbT⟩
  | .cases y alts, n, htn, h => by
    simp only [TokenPureWf, Bool.and_eq_true] at h
    rw [processResetContM_eq_5, passM_bind_run, passM_pure_run]
    simp only [TokenPureWf, Bool.and_eq_true]
    exact ⟨h.1,
      processResetContAltsM_preserves_tokenPureWf t tok orig shParam htTok htSh alts n htn h.2⟩
  | .oset y _ a k, n, htn, h => by
    simp only [TokenPureWf, Bool.and_eq_true] at h
    rw [processResetContM_eq_6, passM_bind_run, passM_pure_run]
    simp only [TokenPureWf, Bool.and_eq_true]
    exact ⟨h.1, processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh k n htn h.2⟩
  | .uset y _ w k, n, htn, h => by
    simp only [TokenPureWf, Bool.and_eq_true] at h
    rw [processResetContM_eq_7, passM_bind_run, passM_pure_run]
    simp only [TokenPureWf, Bool.and_eq_true]
    exact ⟨h.1, processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh k n htn h.2⟩
  | .sset y _ _ w _ k, n, htn, h => by
    simp only [TokenPureWf, Bool.and_eq_true] at h
    rw [processResetContM_eq_8, passM_bind_run, passM_pure_run]
    simp only [TokenPureWf, Bool.and_eq_true]
    exact ⟨h.1, processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh k n htn h.2⟩
  | .setTag y _ k, n, htn, h => by
    simp only [TokenPureWf, Bool.and_eq_true] at h
    rw [processResetContM_eq_9, passM_bind_run, passM_pure_run]
    simp only [TokenPureWf, Bool.and_eq_true]
    exact ⟨h.1, processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh k n htn h.2⟩
  | .inc y _ _ k, n, htn, h => by
    simp only [TokenPureWf, Bool.and_eq_true] at h
    rw [processResetContM_eq_10, passM_bind_run, passM_pure_run]
    simp only [TokenPureWf, Bool.and_eq_true]
    exact ⟨h.1, processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh k n htn h.2⟩
  | .del y k, n, htn, h => by
    simp only [TokenPureWf, Bool.and_eq_true] at h
    rw [processResetContM_eq_11, passM_bind_run, passM_pure_run]
    simp only [TokenPureWf, Bool.and_eq_true]
    exact ⟨h.1, processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh k n htn h.2⟩
  | .jmp _ _, _, _, h | .ret _, _, _, h | .unreach, _, _, h => by
    dsimp only [processResetContM]; rw [passM_pure_run]; exact h

private theorem processResetContAltsM_preserves_tokenPureWf (t tok orig shParam : Nat)
    (htTok : tok ≠ t) (htSh : shParam ≠ t) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat),
      t < n → altsTokenPureWf t alts = true →
      altsTokenPureWf t ((processResetContAltsM tok orig shParam alts).run n).1 = true
  | [], _, _, _ => by rw [processResetContAltsM_eq_1, passM_pure_run]; rfl
  | (_, b) :: rest, n, htn, h => by
    simp only [altsTokenPureWf, Bool.and_eq_true] at h
    rw [processResetContAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    have hrbLe := (processResetContM_jp_fresh tok orig shParam b n).1
    have ihB := processResetContM_preserves_tokenPureWf t tok orig shParam htTok htSh b n htn h.1
    rcases hrb : (processResetContM tok orig shParam b).run n with ⟨b', nb⟩
    rw [hrb] at hrbLe ihB
    dsimp only at hrbLe ihB ⊢
    simp only [altsTokenPureWf, Bool.and_eq_true]
    exact ⟨ihB,
      processResetContAltsM_preserves_tokenPureWf t tok orig shParam htTok htSh rest nb
        (Nat.lt_of_lt_of_le htn hrbLe) h.2⟩
end

mutual
private theorem processResetContM_preserves_expandPureWf (tok orig shParam : Nat) :
    ∀ (c : LcCode) (n : Nat),
      codeHasReset c = false → ExpandPureWf c = true →
      ExpandPureWf ((processResetContM tok orig shParam c).run n).1 = true
  | .dec y m chk k, n, hnr, h => by
    rw [processResetContM_eq_1, passM_bind_run]
    have ih := processResetContM_preserves_expandPureWf tok orig shParam k n hnr h
    cases y == tok && m == 1 <;> simp only [↓reduceIte, Bool.false_eq_true, passM_pure_run,
      ExpandPureWf] <;> exact ih
  | .let_ z ty v k, n, hnr, h => by
    simp only [codeHasReset, Bool.or_eq_false_iff] at hnr
    by_cases hru : ∃ y ci upd args, v = .reuse y ci upd args
    · rcases hru with ⟨y, ci, upd, args, rfl⟩
      simp only [ExpandPureWf, Bool.and_eq_true] at h
      rw [processResetContM_eq_2, passM_bind_run]
      have ih := processResetContM_preserves_expandPureWf tok orig shParam k n hnr.2 h.2
      rcases hrk : (processResetContM tok orig shParam k).run n with ⟨k', n'⟩
      rw [hrk] at ih
      dsimp only at ih ⊢
      by_cases hyt : (y == tok) = true
      · simp only [hyt, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
        have hf : ExpandPureWf
            (if upd then .setTag tok ci.cidx (osetChain tok 0 args (.jmp n' [.var tok]))
             else osetChain tok 0 args (.jmp n' [.var tok])) = true := by
          cases upd <;> exact osetChain_expandPureWf tok 0 args _ rfl
        simp [ExpandPureWf, altsExpandPureWf, ih, hf]
      · have hytF := Bool.eq_false_iff.mpr hyt
        simp only [hytF, Bool.false_eq_true, ↓reduceIte, passM_pure_run, ExpandPureWf,
          Bool.and_eq_true]
        exact ⟨h.1, ih⟩
    · have hnru : ∀ y ci u as, v ≠ .reuse y ci u as := fun y ci u as hm => hru ⟨y, ci, u, as, hm⟩
      have hvEq : ∀ k1, ExpandPureWf (.let_ z ty v k1) = ExpandPureWf k1 := by
        intro k1
        cases v with
        | reset _ _ => simp [valIsReset] at hnr
        | reuse y ci u as => exfalso; exact hnru y ci u as rfl
        | lit _ | erased | ap _ _ | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
        | fap _ _ | pap _ _ | box _ _ | unbox _ | isShared _ => rfl
      rw [hvEq] at h
      rw [processResetContM_eq_3 _ _ _ _ _ _ _ hnru]
      by_cases hzt : (z == tok) = true
      · simp only [hzt, ↓reduceIte, passM_pure_run]; rwa [hvEq]
      · have hztF := Bool.eq_false_iff.mpr hzt
        simp only [hztF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
        rw [hvEq]
        exact processResetContM_preserves_expandPureWf tok orig shParam k n hnr.2 h
  | .jp _ ps body k, n, hnr, h => by
    simp only [codeHasReset, Bool.or_eq_false_iff] at hnr
    simp only [ExpandPureWf, Bool.and_eq_true] at h
    rw [processResetContM_eq_4, passM_bind_run]
    have ihK := processResetContM_preserves_expandPureWf tok orig shParam k n hnr.2 h.2
    rcases hrk : (processResetContM tok orig shParam k).run n with ⟨k', n'⟩
    rw [hrk] at ihK
    dsimp only at ihK ⊢
    by_cases hsh : ps.any (·.id == tok) = true
    · simp only [hsh, ↓reduceIte, passM_pure_run, ExpandPureWf, Bool.and_eq_true]
      exact ⟨h.1, ihK⟩
    · have hshF := Bool.eq_false_iff.mpr hsh
      simp only [hshF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run,
        ExpandPureWf, Bool.and_eq_true]
      exact ⟨processResetContM_preserves_expandPureWf tok orig shParam body n' hnr.1 h.1, ihK⟩
  | .cases _ alts, n, hnr, h => by
    rw [processResetContM_eq_5, passM_bind_run, passM_pure_run]
    exact processResetContAltsM_preserves_expandPureWf tok orig shParam alts n hnr h
  | .oset _ _ _ k, n, hnr, h => by
    rw [processResetContM_eq_6, passM_bind_run, passM_pure_run]
    exact processResetContM_preserves_expandPureWf tok orig shParam k n hnr h
  | .uset _ _ _ k, n, hnr, h => by
    rw [processResetContM_eq_7, passM_bind_run, passM_pure_run]
    exact processResetContM_preserves_expandPureWf tok orig shParam k n hnr h
  | .sset _ _ _ _ _ k, n, hnr, h => by
    rw [processResetContM_eq_8, passM_bind_run, passM_pure_run]
    exact processResetContM_preserves_expandPureWf tok orig shParam k n hnr h
  | .setTag _ _ k, n, hnr, h => by
    rw [processResetContM_eq_9, passM_bind_run, passM_pure_run]
    exact processResetContM_preserves_expandPureWf tok orig shParam k n hnr h
  | .inc _ _ _ k, n, hnr, h => by
    rw [processResetContM_eq_10, passM_bind_run, passM_pure_run]
    exact processResetContM_preserves_expandPureWf tok orig shParam k n hnr h
  | .del _ k, n, hnr, h => by
    rw [processResetContM_eq_11, passM_bind_run, passM_pure_run]
    exact processResetContM_preserves_expandPureWf tok orig shParam k n hnr h
  | .jmp _ _, _, _, _ | .ret _, _, _, _ | .unreach, _, _, _ => by
    dsimp only [processResetContM]; rw [passM_pure_run]; rfl

private theorem processResetContAltsM_preserves_expandPureWf (tok orig shParam : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat),
      altsHasReset alts = false → altsExpandPureWf alts = true →
      altsExpandPureWf ((processResetContAltsM tok orig shParam alts).run n).1 = true
  | [], _, _, _ => by rw [processResetContAltsM_eq_1, passM_pure_run]; rfl
  | (_, b) :: rest, n, hnr, h => by
    simp only [altsHasReset, Bool.or_eq_false_iff] at hnr
    simp only [altsExpandPureWf, Bool.and_eq_true] at h
    rw [processResetContAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    simp only [altsExpandPureWf, Bool.and_eq_true]
    exact ⟨processResetContM_preserves_expandPureWf tok orig shParam b n hnr.1 h.1,
      processResetContAltsM_preserves_expandPureWf tok orig shParam rest _ hnr.2 h.2⟩
end

mutual
theorem expandResetReuseM_preserves_pureWf :
    ∀ (c : LcCode) (seed : Nat),
      codeMaxId c < seed → ExpandPureWf c = true →
      codeHasReset ((expandResetReuseM c).run seed).1 = false ∧
      ExpandPureWf ((expandResetReuseM c).run seed).1 = true ∧
      ∀ t < seed, NoTokenDec1 t c = true →
        NoTokenDec1 t ((expandResetReuseM c).run seed).1 = true ∧
        (TokenPureWf t c = true → TokenPureWf t ((expandResetReuseM c).run seed).1 = true)
  | .let_ tok ty v k, seed, hmax, hwf => by
    by_cases hres : ∃ n orig, v = .reset n orig
    · rcases hres with ⟨n, orig, rfl⟩
      simp only [codeMaxId, valMaxId, Nat.max_lt] at hmax
      simp only [ExpandPureWf, Bool.and_eq_true] at hwf
      have hcond : (!ty.isScalar && ty.width == 64 && tok != orig) = true := by
        simp [hwf.1.1.1.1.1.1, hwf.1.1.1.1.1.2, hwf.1.1.1.1.2]
      rw [expandResetReuseM_eq_1, passM_bind_run]
      have hmaxExp := expandResetReuseM_maxId k seed hmax.2.2
      have ihK := expandResetReuseM_preserves_pureWf k seed hmax.2.2 hwf.2
      rcases hrE : (expandResetReuseM k).run seed with ⟨kExp, nExp⟩
      rw [hrE] at hmaxExp ihK
      dsimp only at hmaxExp ihK
      simp only [hcond, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
      have hnProcLe :=
        (processResetContM_jp_fresh tok orig (nExp + 1) kExp (nExp + 1 + 1 + 1 + 1)).1
      have hprocNR := processResetContM_noReset tok orig (nExp + 1) kExp
        (nExp + 1 + 1 + 1 + 1) ihK.1
      have hprocWf := processResetContM_preserves_expandPureWf tok orig (nExp + 1) kExp
        (nExp + 1 + 1 + 1 + 1) ihK.1 ihK.2.1
      rcases hrP : (processResetContM tok orig (nExp + 1) kExp).run (nExp + 1 + 1 + 1 + 1) with
        ⟨kProc, nProc⟩
      rw [hrP] at hnProcLe hprocNR hprocWf
      dsimp only at hnProcLe hprocNR hprocWf ⊢
      have hrelNR := releaseFieldsM_noReset orig 0 n nProc
        (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) rfl
      have hrelWf := releaseFieldsM_expandPureWf orig 0 n nProc
        (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) rfl
      refine ⟨by simp [codeHasReset, altsHasReset, valIsReset, hprocNR, hrelNR],
        by simp [ExpandPureWf, altsExpandPureWf, hprocWf, hrelWf],
        fun t ht hnd => ?_⟩
      simp only [NoTokenDec1] at hnd
      have hrelND := releaseFieldsM_noTokenDec1 t orig 0 n nProc
        (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) (by have := hmaxExp.1; omega) rfl
      have hne2 : (nExp + 1 + 1 == t) = false := beq_false_of_ne (by have := hmaxExp.1; omega)
      have hne3 : (nExp + 1 + 1 + 1 == t) = false := beq_false_of_ne (by have := hmaxExp.1; omega)
      by_cases hzt : (tok == t) = true
      · have hne1 : (nExp + 1 == t) = false := beq_false_of_ne (by have := hmaxExp.1; omega)
        refine ⟨by simp [NoTokenDec1, altsNoTokenDec1, hzt, hne1, hne2, hne3, hrelND],
          fun htp => ?_⟩
        simp only [TokenPureWf, Bool.and_eq_true] at htp
        have horigNeT : orig ≠ t := bne_iff_ne.mp htp.1
        have hjmpU : codeUsesVar t (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) = false := by
          simp [codeUsesVar, argsUseVar, argUsesVar, beq_false_of_ne horigNeT, hne2]
        have hfastU := releaseFieldsM_not_uses_lt orig 0 n nProc t
          (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) (by have := hmaxExp.1; omega) horigNeT hjmpU
        have hkOuterU : codeUsesVar t
            (.let_ (nExp + 1 + 1) .uint8 (.isShared orig)
              (.cases (nExp + 1 + 1)
                [ (.ctor 0 "Bool.false",
                    ((releaseFieldsM orig 0 n
                      (.jmp nExp [.var orig, .var (nExp + 1 + 1)])).run nProc).1)
                , (.ctor 1 "Bool.true",
                    .let_ (nExp + 1 + 1 + 1) .object (.box .object orig)
                      (.dec (nExp + 1 + 1 + 1) 1 false
                        (.jmp nExp [.erased, .var (nExp + 1 + 1)]))) ]))
            = false := by
          simp [codeUsesVar, altsUseVar, valUsesVar, argsUseVar, argUsesVar,
            beq_false_of_ne horigNeT, hne2, hne3, hfastU]
        have hkOuterND : NoTokenDec1 t
            (.let_ (nExp + 1 + 1) .uint8 (.isShared orig)
              (.cases (nExp + 1 + 1)
                [ (.ctor 0 "Bool.false",
                    ((releaseFieldsM orig 0 n
                      (.jmp nExp [.var orig, .var (nExp + 1 + 1)])).run nProc).1)
                , (.ctor 1 "Bool.true",
                    .let_ (nExp + 1 + 1 + 1) .object (.box .object orig)
                      (.dec (nExp + 1 + 1 + 1) 1 false
                        (.jmp nExp [.erased, .var (nExp + 1 + 1)]))) ]))
            = true := by
          simp [NoTokenDec1, altsNoTokenDec1, hne2, hne3, hrelND]
        have hkOuterTP := tokenPureWf_of_not_uses t _ hkOuterND hkOuterU
        have hpsT : ([{ id := tok, ty := ty }, { id := nExp + 1, ty := .uint8 }] :
            List LcParam).any (·.id == t) = true := by simp [hzt]
        unfold TokenPureWf
        simp only [hpsT, hkOuterTP, Bool.true_or, Bool.true_and]
      · have hztF := Bool.eq_false_iff.mpr hzt
        have htokNeT : tok ≠ t := beq_eq_false_iff_ne.mp hztF
        simp only [hztF, Bool.false_or] at hnd
        have hkND := (ihK.2.2 t ht hnd).1
        have hprocND : NoTokenDec1 t kProc = true := by
          have := processResetContM_noTokenDec1 t tok orig (nExp + 1) kExp
            (nExp + 1 + 1 + 1 + 1) hkND
          rwa [hrP] at this
        refine ⟨by simp [NoTokenDec1, altsNoTokenDec1, hprocND,
            hne2, hne3, hrelND], fun htp => ?_⟩
        simp only [TokenPureWf, hztF, Bool.false_or, Bool.and_eq_true] at htp
        have horigNeT : orig ≠ t := bne_iff_ne.mp htp.1
        have hkTP := (ihK.2.2 t ht hnd).2 htp.2
        have hprocTP : TokenPureWf t kProc = true := by
          have := processResetContM_preserves_tokenPureWf t tok orig (nExp + 1) htokNeT
            (by have := hmaxExp.1; omega) kExp (nExp + 1 + 1 + 1 + 1)
            (by have := hmaxExp.1; omega) hkTP
          rwa [hrP] at this
        have hjmpU : codeUsesVar t (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) = false := by
          simp [codeUsesVar, argsUseVar, argUsesVar, beq_false_of_ne horigNeT, hne2]
        have hfastU := releaseFieldsM_not_uses_lt orig 0 n nProc t
          (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) (by have := hmaxExp.1; omega) horigNeT hjmpU
        have hkOuterU : codeUsesVar t
            (.let_ (nExp + 1 + 1) .uint8 (.isShared orig)
              (.cases (nExp + 1 + 1)
                [ (.ctor 0 "Bool.false",
                    ((releaseFieldsM orig 0 n
                      (.jmp nExp [.var orig, .var (nExp + 1 + 1)])).run nProc).1)
                , (.ctor 1 "Bool.true",
                    .let_ (nExp + 1 + 1 + 1) .object (.box .object orig)
                      (.dec (nExp + 1 + 1 + 1) 1 false
                        (.jmp nExp [.erased, .var (nExp + 1 + 1)]))) ]))
            = false := by
          simp [codeUsesVar, altsUseVar, valUsesVar, argsUseVar, argUsesVar,
            beq_false_of_ne horigNeT, hne2, hne3, hfastU]
        have hkOuterND : NoTokenDec1 t
            (.let_ (nExp + 1 + 1) .uint8 (.isShared orig)
              (.cases (nExp + 1 + 1)
                [ (.ctor 0 "Bool.false",
                    ((releaseFieldsM orig 0 n
                      (.jmp nExp [.var orig, .var (nExp + 1 + 1)])).run nProc).1)
                , (.ctor 1 "Bool.true",
                    .let_ (nExp + 1 + 1 + 1) .object (.box .object orig)
                      (.dec (nExp + 1 + 1 + 1) 1 false
                        (.jmp nExp [.erased, .var (nExp + 1 + 1)]))) ]))
            = true := by
          simp [NoTokenDec1, altsNoTokenDec1, hne2, hne3, hrelND]
        have hpsF : ([{ id := tok, ty := ty }, { id := nExp + 1, ty := .uint8 }] :
            List LcParam).any (·.id == t) = false := by
          simp [hztF, beq_false_of_ne (by have := hmaxExp.1; omega : nExp + 1 ≠ t)]
        unfold TokenPureWf
        simp only [hpsF, hkOuterU, hkOuterND, hprocTP, Bool.not_false, Bool.and_self, Bool.or_true]
    · have hnr : ∀ m o, v ≠ .reset m o := fun m o hm => hres ⟨m, o, hm⟩
      simp only [codeMaxId, Nat.max_lt] at hmax
      rw [expandResetReuseM_eq_2 _ _ _ _ hnr, passM_bind_run, passM_pure_run]
      have hvNR : valIsReset v = false := by
        cases v <;> first | rfl | (exfalso; exact hnr _ _ rfl)
      by_cases hru : ∃ y ci upd args, v = .reuse y ci upd args
      · rcases hru with ⟨y, ci, upd, args, rfl⟩
        simp only [ExpandPureWf, Bool.and_eq_true] at hwf
        have ihK := expandResetReuseM_preserves_pureWf k seed hmax.2.2 hwf.2
        refine ⟨by simp [codeHasReset, valIsReset, ihK.1],
          by simp [ExpandPureWf, hwf.1, ihK.2.1], fun t ht hnd => ?_⟩
        simp only [NoTokenDec1, Bool.and_eq_true] at hnd ⊢
        have ihT := ihK.2.2 t ht hnd.2
        refine ⟨⟨hnd.1, ihT.1⟩, fun htp => ?_⟩
        simp only [TokenPureWf, Bool.and_eq_true] at htp ⊢
        refine ⟨htp.1, ?_⟩
        by_cases hyt : (y == t) = true
        · simp only [hyt, ↓reduceIte, Bool.and_eq_true] at htp ⊢
          have hkUF : codeUsesVar t k = false := by simpa using htp.2.1
          exact ⟨by simp [expandResetReuseM_not_uses t k seed ht hmax.2.2 hkUF], ihT.1⟩
        · have hytF := Bool.eq_false_iff.mpr hyt
          simp only [hytF, Bool.false_eq_true, ↓reduceIte] at htp ⊢
          exact ihT.2 htp.2
      · have hnru : ∀ y ci u as, v ≠ .reuse y ci u as :=
          fun y ci u as hm => hru ⟨y, ci, u, as, hm⟩
        have hvWf : ∀ k1, ExpandPureWf (.let_ tok ty v k1) = ExpandPureWf k1 := by
          intro k1
          cases v <;> first
            | rfl | (exfalso; exact hnr _ _ rfl) | (exfalso; exact hnru _ _ _ _ rfl)
        have hvND :
            ∀ t k1, NoTokenDec1 t (.let_ tok ty v k1) = ((tok == t) || NoTokenDec1 t k1) := by
          intro t k1; cases v <;> first | rfl | (exfalso; exact hnru _ _ _ _ rfl)
        have hvTP : ∀ t k1, TokenPureWf t (.let_ tok ty v k1) =
            (!valUsesVar t v && ((tok == t) || TokenPureWf t k1)) := by
          intro t k1
          cases v <;> first
            | rfl | (exfalso; exact hnr _ _ rfl) | (exfalso; exact hnru _ _ _ _ rfl)
        rw [hvWf] at hwf
        have ihK := expandResetReuseM_preserves_pureWf k seed hmax.2.2 hwf
        rcases hrk : (expandResetReuseM k).run seed with ⟨k', n'⟩
        rw [hrk] at ihK
        dsimp only at ihK ⊢
        refine ⟨by simp [codeHasReset, hvNR, ihK.1],
          by rw [hvWf]; exact ihK.2.1,
          fun t ht hnd => ?_⟩
        rw [hvND] at hnd
        rw [hvND, hvTP, hvTP]
        cases hzt : (tok == t) with
        | true =>
          exact ⟨rfl, fun htp => by simpa [hzt] using htp⟩
        | false =>
          rw [hzt] at hnd
          simp only [Bool.false_or] at hnd ⊢
          have ihT := ihK.2.2 t ht hnd
          refine ⟨ihT.1, fun htp => ?_⟩
          simp only [Bool.and_eq_true] at htp ⊢
          exact ⟨htp.1, ihT.2 htp.2⟩
  | .jp _ ps body k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [ExpandPureWf, Bool.and_eq_true] at hwf
    rw [expandResetReuseM_eq_3, passM_bind_run, passM_bind_run, passM_pure_run]
    have hrbLe := (expandResetReuseM_maxId body seed hmax.2.2.1).1
    have ihB := expandResetReuseM_preserves_pureWf body seed hmax.2.2.1 hwf.1
    rcases hrb : (expandResetReuseM body).run seed with ⟨body', nb⟩
    rw [hrb] at hrbLe ihB
    dsimp only at hrbLe ihB ⊢
    have ihK := expandResetReuseM_preserves_pureWf k nb
      (Nat.lt_of_lt_of_le hmax.2.2.2 hrbLe) hwf.2
    refine ⟨by simp [codeHasReset, ihB.1, ihK.1],
      by simp [ExpandPureWf, ihB.2.1, ihK.2.1], fun t ht hnd => ?_⟩
    simp only [NoTokenDec1, Bool.and_eq_true] at hnd ⊢
    have ihKT := ihK.2.2 t (Nat.lt_of_lt_of_le ht hrbLe) hnd.2
    cases hpt : ps.any (·.id == t) with
    | true =>
      refine ⟨⟨by simp, ihKT.1⟩, fun htp => ?_⟩
      unfold TokenPureWf at htp ⊢
      simp only [hpt, Bool.true_or, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at htp ⊢
      rcases htp with hkT | ⟨⟨hkU, _⟩, _⟩
      · exact Or.inl (ihKT.2 hkT)
      · have hkUF : codeUsesVar t k = false := by simpa using hkU
        exact Or.inl (ihKT.2 (tokenPureWf_of_not_uses t k hnd.2 hkUF))
    | false =>
      rw [hpt] at hnd
      simp only [Bool.false_or] at hnd ⊢
      have ihBT := ihB.2.2 t ht hnd.1
      refine ⟨⟨ihBT.1, ihKT.1⟩, fun htp => ?_⟩
      unfold TokenPureWf at htp ⊢
      simp only [hpt, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at htp ⊢
      rcases htp with ⟨⟨hbU, _⟩, hkT⟩ | ⟨⟨hkU, _⟩, hbT⟩
      · have hbUF : codeUsesVar t body = false := by simpa using hbU
        have hnuB := expandResetReuseM_not_uses t body seed ht hmax.2.2.1 hbUF
        rw [hrb] at hnuB
        exact Or.inl ⟨⟨by simp [hnuB], ihBT.1⟩, ihKT.2 hkT⟩
      · have hkUF : codeUsesVar t k = false := by simpa using hkU
        exact Or.inr ⟨⟨by simp [expandResetReuseM_not_uses t k nb
            (Nat.lt_of_lt_of_le ht hrbLe) (Nat.lt_of_lt_of_le hmax.2.2.2 hrbLe) hkUF],
          ihKT.1⟩, ihBT.2 hbT⟩
  | .cases _ alts, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_4, passM_bind_run, passM_pure_run]
    have ih := expandAltsM_preserves_pureWf alts seed hmax.2 hwf
    refine ⟨ih.1, ih.2.1, fun t ht hnd => ⟨(ih.2.2 t ht hnd).1, fun htp => ?_⟩⟩
    simp only [TokenPureWf, Bool.and_eq_true] at htp ⊢
    exact ⟨htp.1, (ih.2.2 t ht hnd).2 htp.2⟩
  | .oset _ _ _ k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_5, passM_bind_run, passM_pure_run]
    have ih := expandResetReuseM_preserves_pureWf k seed hmax.2.2 hwf
    refine ⟨ih.1, ih.2.1, fun t ht hnd => ⟨(ih.2.2 t ht hnd).1, fun htp => ?_⟩⟩
    simp only [TokenPureWf, Bool.and_eq_true] at htp ⊢
    exact ⟨htp.1, (ih.2.2 t ht hnd).2 htp.2⟩
  | .uset _ _ _ k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_6, passM_bind_run, passM_pure_run]
    have ih := expandResetReuseM_preserves_pureWf k seed hmax.2.2 hwf
    refine ⟨ih.1, ih.2.1, fun t ht hnd => ⟨(ih.2.2 t ht hnd).1, fun htp => ?_⟩⟩
    simp only [TokenPureWf, Bool.and_eq_true] at htp ⊢
    exact ⟨htp.1, (ih.2.2 t ht hnd).2 htp.2⟩
  | .sset _ _ _ _ _ k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_7, passM_bind_run, passM_pure_run]
    have ih := expandResetReuseM_preserves_pureWf k seed hmax.2.2 hwf
    refine ⟨ih.1, ih.2.1, fun t ht hnd => ⟨(ih.2.2 t ht hnd).1, fun htp => ?_⟩⟩
    simp only [TokenPureWf, Bool.and_eq_true] at htp ⊢
    exact ⟨htp.1, (ih.2.2 t ht hnd).2 htp.2⟩
  | .setTag _ _ k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_8, passM_bind_run, passM_pure_run]
    have ih := expandResetReuseM_preserves_pureWf k seed hmax.2 hwf
    refine ⟨ih.1, ih.2.1, fun t ht hnd => ⟨(ih.2.2 t ht hnd).1, fun htp => ?_⟩⟩
    simp only [TokenPureWf, Bool.and_eq_true] at htp ⊢
    exact ⟨htp.1, (ih.2.2 t ht hnd).2 htp.2⟩
  | .inc _ _ _ k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_9, passM_bind_run, passM_pure_run]
    have ih := expandResetReuseM_preserves_pureWf k seed hmax.2 hwf
    refine ⟨ih.1, ih.2.1, fun t ht hnd => ⟨(ih.2.2 t ht hnd).1, fun htp => ?_⟩⟩
    simp only [TokenPureWf, Bool.and_eq_true] at htp ⊢
    exact ⟨htp.1, (ih.2.2 t ht hnd).2 htp.2⟩
  | .dec _ _ _ k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_10, passM_bind_run, passM_pure_run]
    have ih := expandResetReuseM_preserves_pureWf k seed hmax.2 hwf
    refine ⟨ih.1, ih.2.1, fun t ht hnd => ?_⟩
    simp only [NoTokenDec1, Bool.and_eq_true] at hnd ⊢
    exact ⟨⟨hnd.1, (ih.2.2 t ht hnd.2).1⟩, (ih.2.2 t ht hnd.2).2⟩
  | .del _ k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_11, passM_bind_run, passM_pure_run]
    have ih := expandResetReuseM_preserves_pureWf k seed hmax.2 hwf
    refine ⟨ih.1, ih.2.1, fun t ht hnd => ⟨(ih.2.2 t ht hnd).1, fun htp => ?_⟩⟩
    simp only [TokenPureWf, Bool.and_eq_true] at htp ⊢
    exact ⟨htp.1, (ih.2.2 t ht hnd).2 htp.2⟩
  | .jmp _ _, _, _, _ | .ret _, _, _, _ | .unreach, _, _, _ => by
    dsimp only [expandResetReuseM]; rw [passM_pure_run]
    exact ⟨rfl, rfl, fun _ _ _ => ⟨rfl, id⟩⟩

theorem expandAltsM_preserves_pureWf :
    ∀ (alts : List (LcPat × LcCode)) (seed : Nat),
      altsMaxId alts < seed → altsExpandPureWf alts = true →
      altsHasReset ((expandAltsM alts).run seed).1 = false ∧
      altsExpandPureWf ((expandAltsM alts).run seed).1 = true ∧
      ∀ t < seed, altsNoTokenDec1 t alts = true →
        altsNoTokenDec1 t ((expandAltsM alts).run seed).1 = true ∧
        (altsTokenPureWf t alts = true →
          altsTokenPureWf t ((expandAltsM alts).run seed).1 = true)
  | [], _, _, _ => by
    rw [expandAltsM_eq_1, passM_pure_run]
    exact ⟨rfl, rfl, fun _ _ _ => ⟨rfl, id⟩⟩
  | (_, b) :: rest, seed, hmax, hwf => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [altsExpandPureWf, Bool.and_eq_true] at hwf
    rw [expandAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    have hrbLe := (expandResetReuseM_maxId b seed hmax.1).1
    have ihB := expandResetReuseM_preserves_pureWf b seed hmax.1 hwf.1
    rcases hrb : (expandResetReuseM b).run seed with ⟨b', nb⟩
    rw [hrb] at hrbLe ihB
    dsimp only at hrbLe ihB ⊢
    have ihR := expandAltsM_preserves_pureWf rest nb (Nat.lt_of_lt_of_le hmax.2 hrbLe) hwf.2
    refine ⟨by simp [altsHasReset, ihB.1, ihR.1],
      by simp [altsExpandPureWf, ihB.2.1, ihR.2.1], fun t ht hnd => ?_⟩
    simp only [altsNoTokenDec1, Bool.and_eq_true] at hnd ⊢
    have ihBT := ihB.2.2 t ht hnd.1
    have ihRT := ihR.2.2 t (Nat.lt_of_lt_of_le ht hrbLe) hnd.2
    refine ⟨⟨ihBT.1, ihRT.1⟩, fun htp => ?_⟩
    simp only [altsTokenPureWf, Bool.and_eq_true] at htp ⊢
    exact ⟨ihBT.2 htp.1, ihRT.2 htp.2⟩
end

end LeanQbe.T.LeanLCNF.Passes.ResetReuse

end
