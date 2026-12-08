module

public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.ExpandPureWf

/-!
# Tier-P Pure Value Soundness of `expandResetReuse` (`Passes.ResetReuse.ExpandPureSound`)

Proves `expandResetReuseAt_pwp_sound`, `expandResetReuse_pwp_sound`, `expandResetReuse_pModuleOk`,
and `expandResetReuse_pModuleOkIdx` across demonic `isShared`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.ResetReuse

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Passes

/-! ### Tier-P Simulation of `releaseFieldsM`, `osetChain`, and `expandResetReuseM` -/

private theorem pValEnv_set_self_eq {ρ : PValEnv} {x : Nat} {v : PVal} (h : ρ x = some v) :
    ρ.set x v = ρ := by
  funext y
  by_cases hyx : y = x
  · subst hyx; simp [PValEnv.set, h]
  · simp [PValEnv.set, hyx]

private theorem releaseFieldsM_pwpResetOk {ar : PArity} {Δ : PEnv} {J : PJEnv}
    {Q : PPost} {X : PXPost} (orig origTag : Nat) :
    ∀ (fi rem m : Nat) (fs : List PVal) (ρ : PValEnv) (k : LcCode),
      ρ orig = some (.ctor origTag fs []) →
      fi + rem ≤ fs.length → orig < m → codeMaxId k < m →
      PWpResetOk ar Δ J
        (ρ.set orig (.ctor origTag (writeFieldsAt fi (List.replicate rem .erased) fs) [])) Q X k →
      PWpResetOk ar Δ J ρ Q X ((releaseFieldsM orig fi rem k).run m).1
  | _, 0, m, fs, ρ, k, horig, _, _, _, hk => by
    unfold releaseFieldsM; rw [passM_pure_run]
    dsimp only [List.replicate, writeFieldsAt] at hk
    rwa [pValEnv_set_self_eq horig] at hk
  | fi, r + 1, m, fs, ρ, k, horig, hle, hoLt, hkMax, hk => by
    unfold releaseFieldsM
    rw [passM_bind_run, freshId_run, passM_bind_run, passM_pure_run]
    dsimp only
    have hfi : fi < fs.length := by omega
    rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
    rw [horig]; dsimp only [Option.bind, PVal.getObj?]
    rw [List.getElem?_eq_getElem hfi]
    dsimp only
    let ρ1 := ρ.set m (fs[fi]'hfi)
    change PWpResetOk ar Δ J ρ1 Q X _
    rw [PWpResetOk.eq_12, PWpResetOk.eq_7]
    have horigNe : orig ≠ m := Nat.ne_of_lt hoLt
    have hρ1orig : ρ1 orig = some (.ctor origTag fs []) := by
      simp [ρ1, PValEnv.set, horigNe, horig]
    have hρ1er : ρ1.evalArg .erased = some .erased := rfl
    rw [hρ1orig, hρ1er]; dsimp only [PVal.setObj]
    rw [ite_eq_left hfi]; dsimp only
    let ρ' := ρ.set orig (.ctor origTag (fs.set fi .erased) [])
    have hk' : PWpResetOk ar Δ J
        (ρ'.set orig (.ctor origTag
          (writeFieldsAt (fi + 1) (List.replicate r .erased) (fs.set fi .erased)) [])) Q X k := by
      have hset2 : ∀ v, (ρ'.set orig v) = (ρ.set orig v) := by
        intro v; funext y; by_cases hy : y = orig <;> simp [ρ', PValEnv.set, hy]
      rw [hset2]
      simpa [List.replicate_succ, writeFieldsAt] using hk
    have ih := releaseFieldsM_pwpResetOk orig origTag (fi + 1) r (m + 1)
      (fs.set fi .erased) ρ' k (by simp [ρ', PValEnv.set])
      (by rw [List.length_set]; omega) (Nat.lt_succ_of_lt hoLt) (Nat.lt_succ_of_lt hkMax) hk'
    have hnu := releaseFieldsM_not_uses_lt orig (fi + 1) r (m + 1) m k
      (Nat.lt_succ_self m) horigNe (codeUsesVar_false_of_gt k hkMax)
    exact PWpResetOk_env_agree _ (fun x hx => by
      have hxm : x ≠ m := fun heq => by subst heq; rw [hnu] at hx; cases hx
      by_cases hxo : x = orig
      · subst hxo; simp [ρ', ρ1, PValEnv.set]
      · simp [ρ', ρ1, PValEnv.set, hxo, hxm])
      (fun _ _ _ hj => hj) ih

private theorem osetChain_pwpResetOk {ar : PArity} {Δ : PEnv} {J : PJEnv}
    {Q : PPost} {X : PXPost} (tok cidx : Nat) :
    ∀ (fi : Nat) (as : List LcArg) (vs fs : List PVal) (ρ : PValEnv) (k : LcCode),
      ρ tok = some (.ctor cidx fs []) →
      argsUseVar tok as = false →
      ρ.evalArgs as = some vs →
      fi + vs.length ≤ fs.length →
      PWpResetOk ar Δ J (ρ.set tok (.ctor cidx (writeFieldsAt fi vs fs) [])) Q X k →
      PWpResetOk ar Δ J ρ Q X (osetChain tok fi as k)
  | fi, [], vs, fs, ρ, _, htok, _, hev, _, hk => by
    simp only [PValEnv.evalArgs, Option.some.injEq] at hev
    subst hev
    dsimp only [writeFieldsAt, osetChain] at hk ⊢
    rwa [pValEnv_set_self_eq htok] at hk
  | fi, a :: as, vs, fs, ρ, k, htok, hnu, hev, hle, hk => by
    simp only [argsUseVar, Bool.or_eq_false_iff] at hnu
    dsimp only [PValEnv.evalArgs] at hev
    cases ha : ρ.evalArg a with
    | none => simp [ha] at hev
    | some v =>
      cases has : ρ.evalArgs as with
      | none => simp [ha, has] at hev
      | some vrest =>
        simp only [ha, has, Option.some.injEq] at hev
        subst hev
        simp only [List.length_cons] at hle
        have hfi : fi < fs.length := by omega
        dsimp only [osetChain]
        rw [PWpResetOk.eq_7, htok, ha]; dsimp only [PVal.setObj]
        rw [ite_eq_left hfi]
        let ρ' := ρ.set tok (.ctor cidx (fs.set fi v) [])
        have has' : ρ'.evalArgs as = some vrest := by
          rw [← PValEnv.evalArgs_agree (ρ₁ := ρ) (ρ₂ := ρ') (fun x hx => by
            have hxt : x ≠ tok := fun heq => by subst heq; rw [hnu.2] at hx; cases hx
            simp [ρ', PValEnv.set, hxt])]
          exact has
        have hset2 : ∀ w, (ρ'.set tok w) = (ρ.set tok w) := by
          intro w; funext y; by_cases hy : y = tok <;> simp [ρ', PValEnv.set, hy]
        refine osetChain_pwpResetOk tok cidx (fi + 1) as vrest (fs.set fi v) ρ' k
          (by simp [ρ', PValEnv.set]) hnu.2 has' (by rw [List.length_set]; omega) ?_
        rw [hset2]
        simpa [writeFieldsAt] using hk

private def TokRel (b : Bool) (origTag n : Nat) (vTok : PVal) : Prop :=
  match b with
  | true => vTok = .erased
  | false => ∃ fs : List PVal, fs.length = n ∧ vTok = .ctor origTag fs []

private theorem processReuseHit_pwpResetOk {ar : PArity} {Δ : PEnv} {J : PJEnv}
    {Q : PPost} {X : PXPost}
    {tok shParam origTag n n0 z : Nat} {ty : LcTy} {ci : LcCtor} {upd : Bool}
    {args : List LcArg} {k : LcCode} {ρ₁ ρ₂ : PValEnv}
    {origFields : List PVal} {b : Bool} {vTok : PVal}
    (hargsNoTok : argsUseVar tok args = false)
    (hkNoTok : codeUsesVar tok k = false)
    (hmaxK : codeMaxId k < shParam) (hsh : shParam < n0) (hlen : origFields.length = n)
    (hρ1t : ρ₁ tok = some (.ctor origTag origFields []))
    (hagr : ∀ x, x < shParam → x ≠ tok → ρ₂ x = ρ₁ x)
    (hargsEq : ρ₂.evalArgs args = ρ₁.evalArgs args)
    (hshV : ρ₂ shParam = some (PVal.bool b))
    (hρ2t : ρ₂ tok = some vTok)
    (hrel : TokRel b origTag n vTok)
    (h : PWpResetOk ar Δ J ρ₁ Q X (.let_ z ty (.reuse tok ci upd args) k)) :
    PWpResetOk ar Δ J ρ₂ Q X
      (.jp n0 [{ id := z, ty := ty }] k
        (.cases shParam
          [ (.ctor 0 "Bool.false",
              if upd then .setTag tok ci.cidx (osetChain tok 0 args (.jmp n0 [.var tok]))
              else osetChain tok 0 args (.jmp n0 [.var tok]))
          , (.ctor 1 "Bool.true",
              .let_ (n0 + 1) ty (.ctor ci args) (.jmp n0 [.var (n0 + 1)])) ])) := by
  rw [PWpResetOk.eq_1] at h; dsimp only [PVal.wpResetOk] at h
  rcases h with ⟨hciNotSc, hciUsz, hciSsz, hciCompat, hm⟩
  obtain ⟨hciSz, hupdTag⟩ := hciCompat origTag origFields hρ1t
  rw [hρ1t] at hm
  cases has : ρ₁.evalArgs args with
  | none => simp [has] at hm
  | some vs =>
    simp only [has] at hm
    cases hmk : PVal.mkCtor ty ci vs with
    | none => simp [hmk] at hm
    | some r =>
      simp only [hmk] at hm
      have hscF : ci.isScalar = false := by simpa using hciNotSc
      simp only [PVal.mkCtor, hscF, Bool.false_eq_true, ↓reduceIte, hciUsz, hciSsz] at hmk
      have hvslen : vs.length = n := by
        by_cases hl : (vs.length == ci.size) = true
        · have hlEq := beq_iff_eq.mp hl; omega
        · simp [hl] at hmk
      have hrEq : r = .ctor ci.cidx vs [] := by
        have hl : (vs.length == ci.size) = true := beq_iff_eq.mpr (by omega)
        simp only [hl, ↓reduceIte, List.replicate, Option.some.injEq] at hmk
        exact hmk.symm
      have hjpFresh : codeUsesJp n0 k = false :=
        codeUsesJp_false_of_gt k (Nat.lt_trans hmaxK hsh)
      refine PWpResetOk_jp_rule (ps := [{ id := z, ty := ty }]) (fun as => as = [r])
        (fun as has0 => by subst has0; rfl)
        (fun Jj as has0 => by
          subst has0; dsimp only [PValEnv.bindAll]
          exact PWpResetOk_env_agree k (fun x hx => by
            by_cases hxz : x = z
            · subst hxz; simp [PValEnv.set]
            · have hxt : x ≠ tok := fun heq => by subst heq; rw [hkNoTok] at hx; cases hx
              have hltX : x < shParam := Classical.byContradiction fun hge => by
                rw [codeUsesVar_false_of_gt k
                  (Nat.lt_of_lt_of_le hmaxK (Nat.not_lt.mp hge))] at hx
                cases hx
              simp [PValEnv.set, hxz, hagr x hltX hxt])
            (fun j hj => by
              have hjne : j ≠ n0 := fun heq => by subst heq; rw [hjpFresh] at hj; cases hj
              simp [PJEnv.set, hjne]) hm)
        (fun Jj hJ => ?_)
      rw [PWpResetOk.eq_4, hshV]
      cases b with
      | true =>
        have htag1 : (PVal.bool true).tag? = some 1 := rfl
        simp only [Option.bind_some, htag1]
        rw [PWpResetOkCtorAlts.eq_2, ite_eq_right (by decide),
          PWpResetOkCtorAlts.eq_2, ite_eq_left rfl]
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
        rw [hargsEq.trans has]; dsimp only
        have hmk2 : PVal.mkCtor ty ci vs = some r := by
          simp [PVal.mkCtor, hscF, hciUsz, hciSsz,
            beq_iff_eq.mpr (by omega : vs.length = ci.size), hrEq]
        rw [hmk2]; dsimp only; rw [PWpResetOk.eq_3]
        have hevF : (ρ₂.set (n0 + 1) r).evalArgs [.var (n0 + 1)] = some [r] := by
          simp [PValEnv.evalArgs, PValEnv.evalArg, PValEnv.set]
        rw [hevF]; simp only [PJEnv.set, ↓reduceIte]
        exact hJ [r] rfl
      | false =>
        have htag0 : (PVal.bool false).tag? = some 0 := rfl
        simp only [Option.bind_some, htag0]
        rw [PWpResetOkCtorAlts.eq_2, ite_eq_left rfl]
        rcases hrel with ⟨fs, hfsLen, rfl⟩
        let ρTag := ρ₂.set tok (.ctor ci.cidx fs [])
        have hasTag : ρTag.evalArgs args = some vs := by
          rw [← PValEnv.evalArgs_agree (ρ₁ := ρ₂) (ρ₂ := ρTag) (fun x hx => by
            have hxt : x ≠ tok := fun heq => by subst heq; rw [hargsNoTok] at hx; cases hx
            simp [ρTag, PValEnv.set, hxt])]
          exact hargsEq.trans has
        have hsets : PWpResetOk ar Δ (J.set n0 Jj) ρTag Q X
            (osetChain tok 0 args (.jmp n0 [.var tok])) := by
          refine osetChain_pwpResetOk tok ci.cidx 0 args vs fs ρTag (.jmp n0 [.var tok])
            (by simp [ρTag, PValEnv.set]) hargsNoTok hasTag (by omega) ?_
          rw [writeFieldsAt_zero_eq (hvslen.trans hfsLen.symm), ← hrEq]
          rw [PWpResetOk.eq_3]
          have hevT : (ρTag.set tok r).evalArgs [.var tok] = some [r] := by
            simp [PValEnv.evalArgs, PValEnv.evalArg, PValEnv.set]
          rw [hevT]; simp only [PJEnv.set, ↓reduceIte]
          exact hJ [r] rfl
        cases upd with
        | false =>
          have htagEq : origTag = ci.cidx := hupdTag.resolve_left Bool.false_ne_true
          subst htagEq
          have hρTagEq : ρTag = ρ₂ := pValEnv_set_self_eq hρ2t
          simpa [hρTagEq] using hsets
        | true =>
          simp only [↓reduceIte]
          rw [PWpResetOk.eq_10, hρ2t]; exact hsets

mutual
private theorem processResetContM_pwpResetOk {ar : PArity} {Δ : PEnv}
    {Q : PPost} {X : PXPost} (tok orig shParam origTag n : Nat) :
    ∀ (c : LcCode) (n0 : Nat) {J : PJEnv} {ρ₁ ρ₂ : PValEnv}
      {origFields : List PVal} {b : Bool} {vTok : PVal},
      codeHasReset c = false → TokenPureWf tok c = true → NoTokenDec1 tok c = true →
      tok < shParam → orig < shParam → codeMaxId c < shParam → shParam < n0 →
      origFields.length = n →
      ρ₁ tok = some (.ctor origTag origFields []) →
      (∀ x, x < shParam → x ≠ tok → ρ₂ x = ρ₁ x) →
      ρ₂ shParam = some (PVal.bool b) →
      ρ₂ tok = some vTok →
      TokRel b origTag n vTok →
      PWpResetOk ar Δ J ρ₁ Q X c →
      PWpResetOk ar Δ J ρ₂ Q X ((processResetContM tok orig shParam c).run n0).1
  | .dec y m chk k, n0, _, _, _, _, _, _, hnr, htp, hnd, htok, horig, hmax, hsh, hlen,
      hρ1t, hagr, hshV, hρ2t, hrel, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [NoTokenDec1, Bool.and_eq_true] at hnd
    rw [processResetContM.eq_1, passM_bind_run]
    rw [PWpResetOk.eq_12] at h
    have ih := processResetContM_pwpResetOk tok orig shParam origTag n k n0
      hnr htp hnd.2 htok horig hmax.2 hsh hlen hρ1t hagr hshV hρ2t hrel h
    by_cases hc : (y == tok && m == 1) = true
    · simp only [hc, ↓reduceIte, passM_pure_run]; rw [PWpResetOk.eq_13]; exact ih
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, passM_pure_run]
      rw [PWpResetOk.eq_12]; exact ih
  | .let_ z ty v k, n0, J, ρ₁, ρ₂, origFields, b, vTok, hnr, htp, hnd, htok, horig, hmax, hsh,
      hlen, hρ1t, hagr, hshV, hρ2t, hrel, h => by
    simp only [codeHasReset, Bool.or_eq_false_iff] at hnr
    by_cases hru : ∃ y ci upd args, v = .reuse y ci upd args
    · rcases hru with ⟨y, ci, upd, args, rfl⟩
      simp only [codeMaxId, valMaxId, Nat.max_lt] at hmax
      simp only [TokenPureWf, Bool.and_eq_true, bne_iff_ne] at htp
      simp only [NoTokenDec1, Bool.and_eq_true, bne_iff_ne] at hnd
      have hargsNoTok : argsUseVar tok args = false := by simpa using htp.1.2
      have hargsEq : ρ₂.evalArgs args = ρ₁.evalArgs args :=
        PValEnv.evalArgs_agree fun x hx => by
          have hxt : x ≠ tok := fun heq => by subst heq; rw [hargsNoTok] at hx; cases hx
          refine hagr x (Classical.byContradiction fun hge => ?_) hxt
          rw [argsUseVar_false_of_gt (Nat.lt_of_lt_of_le hmax.2.1.2 (Nat.not_lt.mp hge))] at hx
          cases hx
      rw [processResetContM.eq_2, passM_bind_run]
      by_cases hyt : (y == tok) = true
      · have hyEq : y = tok := beq_iff_eq.mp hyt
        subst hyEq
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at htp
        have hkNoTok : codeUsesVar y k = false := by simpa using htp.2.1
        have hidK := processResetContM_id_of_not_uses y orig shParam k n0 hnd.2 hkNoTok
        simp only [hidK, beq_self_eq_true, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
        exact processReuseHit_pwpResetOk hargsNoTok hkNoTok hmax.2.2 hsh hlen hρ1t hagr hargsEq
          hshV hρ2t hrel h
      · have hytF := Bool.eq_false_iff.mpr hyt
        simp only [hytF, Bool.false_eq_true, ↓reduceIte] at htp ⊢
        simp only [passM_pure_run]
        rw [PWpResetOk.eq_1] at h ⊢; dsimp only [PVal.wpResetOk] at h ⊢
        have hyNe : y ≠ tok := beq_eq_false_iff_ne.mp hytF
        have hyEq2 : ρ₂ y = ρ₁ y := hagr y hmax.2.1.1 hyNe
        rw [hyEq2, hargsEq]
        rcases h with ⟨c1, c2, c3, c4, hm⟩
        refine ⟨c1, c2, c3, c4, ?_⟩
        cases h1 : ρ₁ y <;> cases h2 : ρ₁.evalArgs args <;> simp [h1, h2] at hm ⊢
        rename_i vs
        cases hmk : PVal.mkCtor ty ci vs <;> simp [hmk] at hm ⊢
        rename_i r
        have hzNeSh : z ≠ shParam := Nat.ne_of_lt hmax.1
        exact processResetContM_pwpResetOk tok orig shParam origTag n k n0 hnr.2 htp.2 hnd.2
          htok horig hmax.2.2 hsh hlen
          (by simp [PValEnv.set, Ne.symm hnd.1, hρ1t])
          (fun x hx _ => by
            by_cases hxz : x = z
            · subst hxz; simp [PValEnv.set]
            · simp [PValEnv.set, hxz, hagr x hx ‹_›])
          (by simp [PValEnv.set, Ne.symm hzNeSh, hshV])
          (by simp [PValEnv.set, Ne.symm hnd.1, hρ2t]) hrel hm
    · have hnru : ∀ y ci u as, v ≠ .reuse y ci u as := fun y ci u as hm => hru ⟨y, ci, u, as, hm⟩
      have hnrst : ∀ m o, v ≠ .reset m o := by
        intro m o hm; subst hm; simp [valIsReset] at hnr
      simp only [codeMaxId, Nat.max_lt] at hmax
      have hvTP : TokenPureWf tok (.let_ z ty v k) =
          (!valUsesVar tok v && ((z == tok) || TokenPureWf tok k)) := by
        cases v <;> first | rfl | (exfalso; exact hnrst _ _ rfl) | (exfalso; exact hnru _ _ _ _ rfl)
      have hvND : NoTokenDec1 tok (.let_ z ty v k) = ((z == tok) || NoTokenDec1 tok k) := by
        cases v <;> first | rfl | (exfalso; exact hnru _ _ _ _ rfl)
      have hvWp : ∀ (ρ : PValEnv) (K : PPost),
          PVal.wpResetOk ar Δ ρ ty v K X = PVal.wp ar Δ ρ ty v K X := by
        intro ρ K
        cases v <;> first | rfl | (exfalso; exact hnrst _ _ rfl) | (exfalso; exact hnru _ _ _ _ rfl)
      rw [hvTP] at htp; rw [hvND] at hnd
      simp only [Bool.and_eq_true] at htp
      have hvNoTok : valUsesVar tok v = false := by simpa using htp.1
      have hvAgr : ∀ x, valUsesVar x v = true → ρ₁ x = ρ₂ x := fun x hx => by
        have hxt : x ≠ tok := fun heq => by subst heq; rw [hvNoTok] at hx; cases hx
        refine (hagr x (Classical.byContradiction fun hge => ?_) hxt).symm
        rw [valUsesVar_false_of_gt (Nat.lt_of_lt_of_le hmax.2.1 (Nat.not_lt.mp hge))] at hx
        cases hx
      rw [processResetContM.eq_3 _ _ _ _ _ _ _ hnru]
      by_cases hzt : (z == tok) = true
      · have hzEq : z = tok := beq_iff_eq.mp hzt
        subst hzEq
        simp only [beq_self_eq_true, ↓reduceIte, passM_pure_run]
        rw [PWpResetOk.eq_1, hvWp] at h ⊢
        refine PVal.wp_conseq (PEnv.le_refl Δ) (fun r hk => ?_) (fun _ hx => hx)
          (PVal.wp_env_agree hvAgr h)
        exact PWpResetOk_env_agree k (fun x hx => by
          by_cases hxz : x = z
          · subst hxz; simp [PValEnv.set]
          · have hltX : x < shParam := Classical.byContradiction fun hge => by
              rw [codeUsesVar_false_of_gt k
                (Nat.lt_of_lt_of_le hmax.2.2 (Nat.not_lt.mp hge))] at hx
              cases hx
            simp [PValEnv.set, hxz, hagr x hltX hxz])
          (fun _ _ _ hj => hj) hk
      · have hztF := Bool.eq_false_iff.mpr hzt
        have hzNeTok : z ≠ tok := beq_eq_false_iff_ne.mp hztF
        have hzNeSh : z ≠ shParam := Nat.ne_of_lt hmax.1
        simp only [hztF, Bool.false_or] at htp hnd
        simp only [hztF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
        rw [PWpResetOk.eq_1, hvWp] at h ⊢
        refine PVal.wp_conseq (PEnv.le_refl Δ) (fun r hk => ?_) (fun _ hx => hx)
          (PVal.wp_env_agree hvAgr h)
        exact processResetContM_pwpResetOk tok orig shParam origTag n k n0 hnr.2 htp.2 hnd
          htok horig hmax.2.2 hsh hlen
          (by simp [PValEnv.set, Ne.symm hzNeTok, hρ1t])
          (fun x hx hxt => by
            by_cases hxz : x = z
            · subst hxz; simp [PValEnv.set]
            · simp [PValEnv.set, hxz, hagr x hx hxt])
          (by simp [PValEnv.set, Ne.symm hzNeSh, hshV])
          (by simp [PValEnv.set, Ne.symm hzNeTok, hρ2t]) hrel hk
  | .jp j ps body k, n0, _, ρ₁, ρ₂, _, _, _, hnr, htp, hnd, htok, horig, hmax, hsh, hlen,
      hρ1t, hagr, hshV, hρ2t, hrel, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [codeHasReset, Bool.or_eq_false_iff] at hnr
    simp only [NoTokenDec1, Bool.and_eq_true] at hnd
    unfold TokenPureWf at htp
    rw [processResetContM.eq_4, passM_bind_run]
    have hpsNoSh : paramsHasId shParam ps = false := paramsHasId_false_of_gt hmax.2.1
    by_cases hpt : ps.any (·.id == tok) = true
    · simp only [hpt, ↓reduceIte, passM_pure_run]
      simp only [hpt, Bool.true_or, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at htp
      have hkTP : TokenPureWf tok k = true := by
        rcases htp with hkT | ⟨⟨hkU, _⟩, _⟩
        · exact hkT
        · exact tokenPureWf_of_not_uses tok k hnd.2 (by simpa using hkU)
      rw [PWpResetOk.eq_2] at h ⊢
      intro Jj hcl
      refine processResetContM_pwpResetOk tok orig shParam origTag n k n0 hnr.2 hkTP hnd.2
        htok horig hmax.2.2.2 hsh hlen hρ1t hagr hshV hρ2t hrel (h Jj fun as hlenAs hb1 => ?_)
      refine hcl as hlenAs (PWpResetOk_env_agree body (fun x hx => ?_) (fun _ _ _ hj => hj) hb1)
      have hltX : x < shParam := Classical.byContradiction fun hge => by
        rw [codeUsesVar_false_of_gt body (Nat.lt_of_lt_of_le hmax.2.2.1 (Nat.not_lt.mp hge))] at hx
        cases hx
      by_cases hxt : x = tok
      · subst hxt
        have hpid : paramsHasId x ps = true := by rw [paramsHasId_eq_any]; exact hpt
        exact PValEnv.bindAll_eq_of_mem hlenAs hpid
      · exact PValEnv.bindAll_agree hlenAs (fun _ => (hagr x hltX hxt).symm)
    · have hptF := Bool.eq_false_iff.mpr hpt
      have hpidTokF : paramsHasId tok ps = false := by rw [paramsHasId_eq_any]; exact hptF
      have hndB : NoTokenDec1 tok body = true := by simpa [hptF] using hnd.1
      simp only [hptF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
      simp only [hptF, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at htp
      rcases htp with ⟨⟨hbU, _⟩, hkTP⟩ | ⟨⟨hkU, _⟩, hbTP⟩
      · have hbUF : codeUsesVar tok body = false := by simpa using hbU
        rw [processResetContM_id_of_not_uses tok orig shParam body _ hndB hbUF]
        dsimp only
        rw [PWpResetOk.eq_2] at h ⊢
        intro Jj hcl
        refine processResetContM_pwpResetOk tok orig shParam origTag n k n0 hnr.2 hkTP hnd.2
          htok horig hmax.2.2.2 hsh hlen hρ1t hagr hshV hρ2t hrel (h Jj fun as hlenAs hb1 => ?_)
        refine hcl as hlenAs (PWpResetOk_env_agree body (fun x hx => ?_) (fun _ _ _ hj => hj) hb1)
        have hxt : x ≠ tok := fun heq => by subst heq; rw [hbUF] at hx; cases hx
        have hltX : x < shParam := Classical.byContradiction fun hge => by
          rw [codeUsesVar_false_of_gt body
            (Nat.lt_of_lt_of_le hmax.2.2.1 (Nat.not_lt.mp hge))] at hx
          cases hx
        exact PValEnv.bindAll_agree hlenAs (fun _ => (hagr x hltX hxt).symm)
      · have hkUF : codeUsesVar tok k = false := by simpa using hkU
        rw [processResetContM_id_of_not_uses tok orig shParam k n0 hnd.2 hkUF]
        dsimp only
        rw [PWpResetOk.eq_2] at h ⊢
        intro Jj hcl
        refine PWpResetOk_env_agree k (fun x hx => by
          have hxt : x ≠ tok := fun heq => by subst heq; rw [hkUF] at hx; cases hx
          have hltX : x < shParam := Classical.byContradiction fun hge => by
            rw [codeUsesVar_false_of_gt k
              (Nat.lt_of_lt_of_le hmax.2.2.2 (Nat.not_lt.mp hge))] at hx
            cases hx
          exact (hagr x hltX hxt).symm)
          (fun _ _ _ hj => hj) (h Jj fun as hlenAs hb1 => hcl as hlenAs ?_)
        exact processResetContM_pwpResetOk tok orig shParam origTag n body n0
          hnr.1 hbTP hndB htok horig hmax.2.2.1 hsh hlen
          (by rw [PValEnv.bindAll_of_not_mem hpidTokF]; exact hρ1t)
          (fun x hx hxt => PValEnv.bindAll_agree hlenAs (fun _ => hagr x hx hxt))
          (by rw [PValEnv.bindAll_of_not_mem hpsNoSh]; exact hshV)
          (by rw [PValEnv.bindAll_of_not_mem hpidTokF]; exact hρ2t) hrel hb1
  | .cases discr alts, n0, J, ρ₁, ρ₂, _, _, _, hnr, htp, hnd, htok, horig, hmax, hsh, hlen,
      hρ1t, hagr, hshV, hρ2t, hrel, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [TokenPureWf, Bool.and_eq_true, bne_iff_ne] at htp
    rw [processResetContM.eq_5, passM_bind_run, passM_pure_run]
    rw [PWpResetOk.eq_4] at h ⊢
    rw [hagr discr hmax.1 htp.1]
    cases ht : (ρ₁ discr).bind PVal.tag? <;> simp [ht] at h ⊢
    have ihA := processResetContAltsM_pwpResetOk (ar := ar) (Δ := Δ) (Q := Q) (X := X)
      tok orig shParam origTag n alts n0 (J := J)
      hnr htp.2 hnd htok horig hmax.2 hsh hlen hρ1t hagr hshV hρ2t hrel
    exact ihA.1 _ ihA.2 h
  | .oset y i a k, n0, _, ρ₁, ρ₂, _, _, _, hnr, htp, hnd, htok, horig, hmax, hsh, hlen,
      hρ1t, hagr, hshV, hρ2t, hrel, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [TokenPureWf, Bool.and_eq_true, bne_iff_ne] at htp
    have haNoTok : argUsesVar tok a = false := by simpa using htp.1.2
    have haEq : ρ₂.evalArg a = ρ₁.evalArg a :=
      PValEnv.evalArg_agree fun x hx => by
        have hxt : x ≠ tok := fun heq => by subst heq; rw [haNoTok] at hx; cases hx
        refine hagr x (Classical.byContradiction fun hge => ?_) hxt
        rw [argUsesVar_false_of_gt (Nat.lt_of_lt_of_le hmax.2.1 (Nat.not_lt.mp hge))] at hx
        cases hx
    rw [processResetContM.eq_6, passM_bind_run, passM_pure_run]
    rw [PWpResetOk.eq_7] at h ⊢
    rw [hagr y hmax.1 htp.1.1, haEq]
    cases h1 : ρ₁ y <;> cases h2 : ρ₁.evalArg a <;> simp [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv <;> simp [hs] at h ⊢
    rename_i xv'
    have hyNeSh : y ≠ shParam := Nat.ne_of_lt hmax.1
    exact processResetContM_pwpResetOk tok orig shParam origTag n k n0 hnr htp.2 hnd
      htok horig hmax.2.2 hsh hlen
      (by simp [PValEnv.set, Ne.symm htp.1.1, hρ1t])
      (fun x hx hxt => by
        by_cases hxy : x = y
        · subst hxy; simp [PValEnv.set]
        · simp [PValEnv.set, hxy, hagr x hx hxt])
      (by simp [PValEnv.set, Ne.symm hyNeSh, hshV])
      (by simp [PValEnv.set, Ne.symm htp.1.1, hρ2t]) hrel h
  | .uset y i w k, n0, _, ρ₁, ρ₂, _, _, _, hnr, htp, hnd, htok, horig, hmax, hsh, hlen,
      hρ1t, hagr, hshV, hρ2t, hrel, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [TokenPureWf, Bool.and_eq_true, bne_iff_ne] at htp
    rw [processResetContM.eq_7, passM_bind_run, passM_pure_run]
    rw [PWpResetOk.eq_8] at h ⊢
    rw [hagr y hmax.1 htp.1.1, hagr w hmax.2.1 htp.1.2]
    cases h1 : ρ₁ y <;> cases h2 : ρ₁ w <;> simp [h1, h2] at h ⊢
    rename_i xv wv
    cases hs : xv.setUsize i wv <;> simp [hs] at h ⊢
    rename_i xv'
    have hyNeSh : y ≠ shParam := Nat.ne_of_lt hmax.1
    exact processResetContM_pwpResetOk tok orig shParam origTag n k n0 hnr htp.2 hnd
      htok horig hmax.2.2 hsh hlen
      (by simp [PValEnv.set, Ne.symm htp.1.1, hρ1t])
      (fun x hx hxt => by
        by_cases hxy : x = y
        · subst hxy; simp [PValEnv.set]
        · simp [PValEnv.set, hxy, hagr x hx hxt])
      (by simp [PValEnv.set, Ne.symm hyNeSh, hshV])
      (by simp [PValEnv.set, Ne.symm htp.1.1, hρ2t]) hrel h
  | .sset y m off w ty k, n0, _, ρ₁, ρ₂, _, _, _, hnr, htp, hnd, htok, horig, hmax, hsh, hlen,
      hρ1t, hagr, hshV, hρ2t, hrel, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [TokenPureWf, Bool.and_eq_true, bne_iff_ne] at htp
    rw [processResetContM.eq_8, passM_bind_run, passM_pure_run]
    rw [PWpResetOk.eq_9] at h ⊢
    rw [hagr y hmax.1 htp.1.1, hagr w hmax.2.1 htp.1.2]
    cases h1 : ρ₁ y <;> cases h2 : ρ₁ w <;> simp [h1, h2] at h ⊢
    rename_i xv wv
    cases hs : xv.setScalar m off ty wv <;> simp [hs] at h ⊢
    rename_i xv'
    have hyNeSh : y ≠ shParam := Nat.ne_of_lt hmax.1
    exact processResetContM_pwpResetOk tok orig shParam origTag n k n0 hnr htp.2 hnd
      htok horig hmax.2.2 hsh hlen
      (by simp [PValEnv.set, Ne.symm htp.1.1, hρ1t])
      (fun x hx hxt => by
        by_cases hxy : x = y
        · subst hxy; simp [PValEnv.set]
        · simp [PValEnv.set, hxy, hagr x hx hxt])
      (by simp [PValEnv.set, Ne.symm hyNeSh, hshV])
      (by simp [PValEnv.set, Ne.symm htp.1.1, hρ2t]) hrel h
  | .setTag y cidx k, n0, _, ρ₁, ρ₂, _, _, _, hnr, htp, hnd, htok, horig, hmax, hsh, hlen,
      hρ1t, hagr, hshV, hρ2t, hrel, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [TokenPureWf, Bool.and_eq_true, bne_iff_ne] at htp
    rw [processResetContM.eq_9, passM_bind_run, passM_pure_run]
    rw [PWpResetOk.eq_10] at h ⊢
    rw [hagr y hmax.1 htp.1]
    cases hs : (ρ₁ y).bind (·.setTag cidx) <;> simp [hs] at h ⊢
    rename_i xv'
    have hyNeSh : y ≠ shParam := Nat.ne_of_lt hmax.1
    exact processResetContM_pwpResetOk tok orig shParam origTag n k n0 hnr htp.2 hnd
      htok horig hmax.2 hsh hlen
      (by simp [PValEnv.set, Ne.symm htp.1, hρ1t])
      (fun x hx hxt => by
        by_cases hxy : x = y
        · subst hxy; simp [PValEnv.set]
        · simp [PValEnv.set, hxy, hagr x hx hxt])
      (by simp [PValEnv.set, Ne.symm hyNeSh, hshV])
      (by simp [PValEnv.set, Ne.symm htp.1, hρ2t]) hrel h
  | .inc _ _ _ k, n0, _, _, _, _, _, _, hnr, htp, hnd, htok, horig, hmax, hsh, hlen,
      hρ1t, hagr, hshV, hρ2t, hrel, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [TokenPureWf, Bool.and_eq_true] at htp
    rw [processResetContM.eq_10, passM_bind_run, passM_pure_run]
    rw [PWpResetOk.eq_11] at h ⊢
    exact processResetContM_pwpResetOk tok orig shParam origTag n k n0 hnr htp.2 hnd
      htok horig hmax.2 hsh hlen hρ1t hagr hshV hρ2t hrel h
  | .del _ k, n0, _, _, _, _, _, _, hnr, htp, hnd, htok, horig, hmax, hsh, hlen,
      hρ1t, hagr, hshV, hρ2t, hrel, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [TokenPureWf, Bool.and_eq_true] at htp
    rw [processResetContM.eq_11, passM_bind_run, passM_pure_run]
    rw [PWpResetOk.eq_13] at h ⊢
    exact processResetContM_pwpResetOk tok orig shParam origTag n k n0 hnr htp.2 hnd
      htok horig hmax.2 hsh hlen hρ1t hagr hshV hρ2t hrel h
  | .jmp j as, _, _, _, _, _, _, _, _, htp, _, _, _, hmax, _, _, _, hagr, _, _, _, h => by
    simp only [processResetContM, passM_pure_run]
    have hasNoTok : argsUseVar tok as = false := by simpa [TokenPureWf] using htp
    exact PWpResetOk_env_agree (.jmp j as) (fun x hx => by
      have hx' : argsUseVar x as = true := by simpa [codeUsesVar] using hx
      have hxt : x ≠ tok := fun heq => by subst heq; rw [hasNoTok] at hx'; cases hx'
      refine (hagr x (Classical.byContradiction fun hge => ?_) hxt).symm
      rw [codeUsesVar_false_of_gt _ (Nat.lt_of_lt_of_le hmax (Nat.not_lt.mp hge))] at hx
      cases hx) (fun _ _ _ hj => hj) h
  | .ret a, _, _, _, _, _, _, _, _, htp, _, _, _, hmax, _, _, _, hagr, _, _, _, h => by
    simp only [processResetContM, passM_pure_run]
    have haNoTok : argUsesVar tok a = false := by simpa [TokenPureWf] using htp
    exact PWpResetOk_env_agree (.ret a) (fun x hx => by
      have hx' : argUsesVar x a = true := by simpa [codeUsesVar] using hx
      have hxt : x ≠ tok := fun heq => by subst heq; rw [haNoTok] at hx'; cases hx'
      refine (hagr x (Classical.byContradiction fun hge => ?_) hxt).symm
      rw [codeUsesVar_false_of_gt _ (Nat.lt_of_lt_of_le hmax (Nat.not_lt.mp hge))] at hx
      cases hx) (fun _ _ _ hj => hj) h
  | .unreach, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by
    simp only [processResetContM, passM_pure_run]; rw [PWpResetOk.eq_6] at h ⊢; exact h

private theorem processResetContAltsM_pwpResetOk {ar : PArity} {Δ : PEnv}
    {Q : PPost} {X : PXPost} (tok orig shParam origTag n : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (n0 : Nat) {J : PJEnv} {ρ₁ ρ₂ : PValEnv}
      {origFields : List PVal} {b : Bool} {vTok : PVal},
      altsHasReset alts = false → altsTokenPureWf tok alts = true →
      altsNoTokenDec1 tok alts = true →
      tok < shParam → orig < shParam → altsMaxId alts < shParam → shParam < n0 →
      origFields.length = n →
      ρ₁ tok = some (.ctor origTag origFields []) →
      (∀ x, x < shParam → x ≠ tok → ρ₂ x = ρ₁ x) →
      ρ₂ shParam = some (PVal.bool b) →
      ρ₂ tok = some vTok →
      TokRel b origTag n vTok →
      (∀ (tag : Nat) {d₁ d₂ : Prop}, (d₁ → d₂) →
        PWpResetOkCtorAlts ar Δ J ρ₁ Q X tag alts d₁ →
        PWpResetOkCtorAlts ar Δ J ρ₂ Q X tag
          ((processResetContAltsM tok orig shParam alts).run n0).1 d₂) ∧
      (PWpResetOkDfltAlts ar Δ J ρ₁ Q X alts →
        PWpResetOkDfltAlts ar Δ J ρ₂ Q X ((processResetContAltsM tok orig shParam alts).run n0).1)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    rw [processResetContAltsM.eq_1, passM_pure_run]
    refine ⟨?_, id⟩
    intro _ _ _ hd h
    rw [PWpResetOkCtorAlts.eq_1] at h ⊢
    exact hd h
  | (pat, bd) :: rest, n0, J, ρ₁, ρ₂, origFields, b, vTok, hnr, htp, hnd, htok, horig, hmax, hsh,
      hlen, hρ1t, hagr, hshV, hρ2t, hrel => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [altsHasReset, Bool.or_eq_false_iff] at hnr
    simp only [altsTokenPureWf, Bool.and_eq_true] at htp
    simp only [altsNoTokenDec1, Bool.and_eq_true] at hnd
    rw [processResetContAltsM.eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    dsimp only
    have hrbLe := (processResetContM_jp_fresh tok orig shParam bd n0).1
    have ihB : PWpResetOk ar Δ J ρ₁ Q X bd →
        PWpResetOk ar Δ J ρ₂ Q X ((processResetContM tok orig shParam bd).run n0).1 :=
      fun hb => processResetContM_pwpResetOk tok orig shParam origTag n bd n0
        hnr.1 htp.1 hnd.1 htok horig hmax.1 hsh hlen hρ1t hagr hshV hρ2t hrel hb
    rcases hrb : (processResetContM tok orig shParam bd).run n0 with ⟨bd', nb⟩
    rw [hrb] at hrbLe ihB
    dsimp only at hrbLe ihB ⊢
    have ihR := processResetContAltsM_pwpResetOk (ar := ar) (Δ := Δ) (Q := Q) (X := X)
      tok orig shParam origTag n rest nb (J := J) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
      hnr.2 htp.2 hnd.2 htok horig hmax.2 (Nat.lt_of_lt_of_le hsh hrbLe) hlen
      hρ1t hagr hshV hρ2t hrel
    refine ⟨?_, fun hdf => ?_⟩
    · intro tag _ _ hd hct
      cases pat with
      | ctor ci _ =>
        rw [PWpResetOkCtorAlts.eq_2] at hct ⊢
        by_cases hci : ci = tag
        · rw [ite_eq_left hci] at hct ⊢; exact ihB hct
        · rw [ite_eq_right hci] at hct ⊢; exact ihR.1 tag hd hct
      | dflt =>
        rw [PWpResetOkCtorAlts.eq_3] at hct ⊢; exact ihR.1 tag hd hct
    · cases pat with
      | dflt => rw [PWpResetOkDfltAlts.eq_2] at hdf ⊢; exact ihB hdf
      | ctor _ _ => rw [PWpResetOkDfltAlts.eq_3] at hdf ⊢; exact ihR.2 hdf
end

mutual
private theorem expandResetReuseM_pwpResetOk {ar : PArity} {Δ : PEnv}
    {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) (seed : Nat) {J : PJEnv} {ρ : PValEnv},
      codeMaxId c < seed → ExpandPureWf c = true →
      PWpResetOk ar Δ J ρ Q X c →
      PWpResetOk ar Δ J ρ Q X ((expandResetReuseM c).run seed).1
  | .let_ tok ty v k, seed, J, ρ, hmax, hwf, h => by
    by_cases hres : ∃ n orig, v = .reset n orig
    · rcases hres with ⟨n, orig, rfl⟩
      simp only [codeMaxId, valMaxId, Nat.max_lt] at hmax
      simp only [ExpandPureWf, Bool.and_eq_true] at hwf
      have hcond : (!ty.isScalar && ty.width == 64 && tok != orig) = true := by
        simp [hwf.1.1.1.1.1.1, hwf.1.1.1.1.1.2, hwf.1.1.1.1.2]
      rw [expandResetReuseM.eq_1, passM_bind_run]
      have hmaxExp := expandResetReuseM_maxId k seed hmax.2.2
      have hwfExp := expandResetReuseM_preserves_pureWf k seed hmax.2.2 hwf.2
      rw [PWpResetOk.eq_1] at h; dsimp only [PVal.wpResetOk] at h
      rcases h with ⟨origTag, origFields, hρOrig, hfsLen, hkWp⟩
      have hkExpWp := expandResetReuseM_pwpResetOk k seed hmax.2.2 hwf.2 hkWp
      rcases hrE : (expandResetReuseM k).run seed with ⟨kExp, nExp⟩
      rw [hrE] at hmaxExp hwfExp hkExpWp
      dsimp only at hmaxExp hwfExp hkExpWp
      simp only [hcond, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
      have hprFresh := processResetContM_jp_fresh tok orig (nExp + 1) kExp (nExp + 1 + 1 + 1 + 1)
      rcases hrP : (processResetContM tok orig (nExp + 1) kExp).run (nExp + 1 + 1 + 1 + 1) with
        ⟨kProc, nProc⟩
      rw [hrP] at hprFresh
      dsimp only at hprFresh ⊢
      have hmaxProc := hprFresh.1
      have hjpFresh : codeUsesJp nExp kProc = false :=
        hprFresh.2 (by omega) (codeUsesJp_false_of_gt kExp hmaxExp.2)
      have htokWf := hwfExp.2.2 tok hmax.1 hwf.1.1.2
      refine PWpResetOk_jp_rule
        (ps := [{ id := tok, ty := ty }, { id := nExp + 1, ty := .uint8 }])
        (fun as => ∃ (b : Bool) (vTok : PVal),
          as = [vTok, PVal.bool b] ∧ TokRel b origTag n vTok)
        (fun as ⟨_, _, has0, _⟩ => by subst has0; rfl)
        (fun Jj as ⟨b, vTok, has0, hrel⟩ => by
          subst has0; dsimp only [PValEnv.bindAll]
          have htokNeSh : tok ≠ nExp + 1 := by have := hmaxExp.1; omega
          let ρ₁' := ρ.set tok (.ctor origTag origFields [])
          let ρ₂' := (ρ.set tok vTok).set (nExp + 1) (PVal.bool b)
          have hkProc := processResetContM_pwpResetOk tok orig (nExp + 1) origTag n kExp
            (nExp + 1 + 1 + 1 + 1) (J := J) (ρ₁ := ρ₁') (ρ₂ := ρ₂')
            hwfExp.1 (htokWf.2 hwf.1.2) htokWf.1
            (by have := hmaxExp.1; omega) (by have := hmaxExp.1; omega)
            (by have := hmaxExp.2; omega) (by omega) hfsLen
            (by simp [ρ₁', PValEnv.set])
            (fun x hx hxt => by
              have hxNeSh : x ≠ nExp + 1 := Nat.ne_of_lt hx
              simp [ρ₁', ρ₂', PValEnv.set, hxNeSh, hxt])
            (by simp [ρ₂', PValEnv.set])
            (by simp [ρ₂', PValEnv.set, htokNeSh]) hrel hkExpWp
          rw [hrP] at hkProc
          exact PWpResetOk_env_agree kProc (fun _ _ => rfl)
            (fun j hj => by
              have hjne : j ≠ nExp := fun heq => by subst heq; rw [hjpFresh] at hj; cases hj
              simp [PJEnv.set, hjne]) hkProc)
        (fun Jj hJ => ?_)
      rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
      refine ⟨by rw [hρOrig]; rfl, fun b => ?_⟩
      let ρSh := ρ.set (nExp + 1 + 1) (PVal.bool b)
      change PWpResetOk ar Δ (J.set nExp Jj) ρSh Q X _
      have horigNeSh : orig ≠ nExp + 1 + 1 := by have := hmaxExp.1; omega
      have hρShOrig : ρSh orig = some (.ctor origTag origFields []) := by
        simp [ρSh, PValEnv.set, horigNeSh, hρOrig]
      rw [PWpResetOk.eq_4]
      have hρShVar : ρSh (nExp + 1 + 1) = some (PVal.bool b) := by simp [ρSh, PValEnv.set]
      rw [hρShVar]
      cases b with
      | false =>
        have ht0 : (PVal.bool false).tag? = some 0 := rfl
        simp only [Option.bind_some, ht0]
        rw [PWpResetOkCtorAlts.eq_2, ite_eq_left rfl]
        have hjmpMax : codeMaxId (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) < nProc := by
          have := hmaxExp.1
          simp only [codeMaxId, maxArgIds, argMaxId, Nat.max_lt]; omega
        refine releaseFieldsM_pwpResetOk orig origTag 0 n nProc origFields ρSh
          (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) hρShOrig (by omega)
          (by have := hmaxExp.1; omega) hjmpMax ?_
        let cleared := writeFieldsAt 0 (List.replicate n .erased) origFields
        rw [PWpResetOk.eq_3]
        have hshNeOrig : nExp + 1 + 1 ≠ orig := Ne.symm horigNeSh
        have hevJ :
            (ρSh.set orig (.ctor origTag cleared [])).evalArgs [.var orig, .var (nExp + 1 + 1)] =
              some [.ctor origTag cleared [], PVal.bool false] := by
          simp [PValEnv.evalArgs, PValEnv.evalArg, ρSh, PValEnv.set, hshNeOrig]
        rw [hevJ]; simp only [PJEnv.set, ↓reduceIte]
        exact hJ _ ⟨false, .ctor origTag cleared [], rfl,
          ⟨cleared, by rw [writeFieldsAt_length, hfsLen], rfl⟩⟩
      | true =>
        have ht1 : (PVal.bool true).tag? = some 1 := rfl
        simp only [Option.bind_some, ht1]
        rw [PWpResetOkCtorAlts.eq_2, ite_eq_right (by decide),
          PWpResetOkCtorAlts.eq_2, ite_eq_left rfl]
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
        rw [hρShOrig]; dsimp only [Option.bind, PVal.box]
        rw [PWpResetOk.eq_12, PWpResetOk.eq_3]
        have hevJ : (ρSh.set (nExp + 1 + 1 + 1) (.ctor origTag origFields [])).evalArgs
            [.erased, .var (nExp + 1 + 1)] = some [.erased, PVal.bool true] := by
          simp [PValEnv.evalArgs, PValEnv.evalArg, ρSh, PValEnv.set]
        rw [hevJ]; simp only [PJEnv.set, ↓reduceIte]
        exact hJ _ ⟨true, .erased, rfl, rfl⟩
    · have hnr : ∀ m o, v ≠ .reset m o := fun m o hm => hres ⟨m, o, hm⟩
      simp only [codeMaxId, Nat.max_lt] at hmax
      rw [expandResetReuseM.eq_2 _ _ _ _ hnr, passM_bind_run, passM_pure_run]
      have hwfK : ExpandPureWf k = true := by
        cases v <;> simp only [ExpandPureWf, Bool.and_eq_true] at hwf <;>
          first | exact hwf.2 | exact hwf
      rw [PWpResetOk.eq_1] at h ⊢
      exact PVal.wpResetOk_conseq (PEnv.le_refl Δ)
        (fun _ hk => expandResetReuseM_pwpResetOk k seed hmax.2.2 hwfK hk) (fun _ hx => hx) h
  | .jp _ _ body k, seed, _, _, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [ExpandPureWf, Bool.and_eq_true] at hwf
    rw [expandResetReuseM.eq_3, passM_bind_run, passM_bind_run, passM_pure_run]
    have hrbLe := (expandResetReuseM_maxId body seed hmax.2.2.1).1
    have ihB := fun {J' ρ'} (hb : PWpResetOk ar Δ J' ρ' Q X body) =>
      expandResetReuseM_pwpResetOk body seed hmax.2.2.1 hwf.1 hb
    rcases hrb : (expandResetReuseM body).run seed with ⟨body', nb⟩
    rw [hrb] at hrbLe ihB
    dsimp only at hrbLe ihB ⊢
    rw [PWpResetOk.eq_2] at h ⊢
    intro Jj hcl
    exact expandResetReuseM_pwpResetOk k nb (Nat.lt_of_lt_of_le hmax.2.2.2 hrbLe) hwf.2
      (h Jj fun as hlen hb => hcl as hlen (ihB hb))
  | .cases y alts, seed, J, ρ, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM.eq_4, passM_bind_run, passM_pure_run]
    rw [PWpResetOk.eq_4] at h ⊢
    cases ht : (ρ y).bind PVal.tag? <;> simp [ht] at h ⊢
    have ih := expandAltsM_pwpResetOk (ar := ar) (Δ := Δ) (Q := Q) (X := X)
      alts seed (J := J) (ρ := ρ) hmax.2 hwf
    exact ih.1 _ ih.2 h
  | .oset y i a k, seed, _, ρ, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM.eq_5, passM_bind_run, passM_pure_run]
    rw [PWpResetOk.eq_7] at h ⊢
    cases h1 : ρ y <;> cases h2 : ρ.evalArg a <;> simp [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv <;> simp [hs] at h ⊢
    exact expandResetReuseM_pwpResetOk k seed hmax.2.2 hwf h
  | .uset y i z k, seed, _, ρ, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM.eq_6, passM_bind_run, passM_pure_run]
    rw [PWpResetOk.eq_8] at h ⊢
    cases h1 : ρ y <;> cases h2 : ρ z <;> simp [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv <;> simp [hs] at h ⊢
    exact expandResetReuseM_pwpResetOk k seed hmax.2.2 hwf h
  | .sset y m off z ty k, seed, _, ρ, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM.eq_7, passM_bind_run, passM_pure_run]
    rw [PWpResetOk.eq_9] at h ⊢
    cases h1 : ρ y <;> cases h2 : ρ z <;> simp [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setScalar m off ty yv <;> simp [hs] at h ⊢
    exact expandResetReuseM_pwpResetOk k seed hmax.2.2 hwf h
  | .setTag y cidx k, seed, _, ρ, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM.eq_8, passM_bind_run, passM_pure_run]
    rw [PWpResetOk.eq_10] at h ⊢
    cases hs : (ρ y).bind (·.setTag cidx) <;> simp [hs] at h ⊢
    exact expandResetReuseM_pwpResetOk k seed hmax.2 hwf h
  | .inc _ _ _ k, seed, _, _, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM.eq_9, passM_bind_run, passM_pure_run]
    rw [PWpResetOk.eq_11] at h ⊢
    exact expandResetReuseM_pwpResetOk k seed hmax.2 hwf h
  | .dec _ _ _ k, seed, _, _, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM.eq_10, passM_bind_run, passM_pure_run]
    rw [PWpResetOk.eq_12] at h ⊢
    exact expandResetReuseM_pwpResetOk k seed hmax.2 hwf h
  | .del _ k, seed, _, _, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM.eq_11, passM_bind_run, passM_pure_run]
    rw [PWpResetOk.eq_13] at h ⊢
    exact expandResetReuseM_pwpResetOk k seed hmax.2 hwf h
  | .jmp _ _, _, _, _, _, _, h | .ret _, _, _, _, _, _, h | .unreach, _, _, _, _, _, h => by
    simp only [expandResetReuseM, passM_pure_run]; exact h

private theorem expandAltsM_pwpResetOk {ar : PArity} {Δ : PEnv}
    {Q : PPost} {X : PXPost} :
    ∀ (alts : List (LcPat × LcCode)) (seed : Nat) {J : PJEnv} {ρ : PValEnv},
      altsMaxId alts < seed → altsExpandPureWf alts = true →
      (∀ (tag : Nat) {d₁ d₂ : Prop}, (d₁ → d₂) →
        PWpResetOkCtorAlts ar Δ J ρ Q X tag alts d₁ →
        PWpResetOkCtorAlts ar Δ J ρ Q X tag ((expandAltsM alts).run seed).1 d₂) ∧
      (PWpResetOkDfltAlts ar Δ J ρ Q X alts →
        PWpResetOkDfltAlts ar Δ J ρ Q X ((expandAltsM alts).run seed).1)
  | [], _, _, _, _, _ => by
    rw [expandAltsM.eq_1, passM_pure_run]
    refine ⟨?_, id⟩
    intro _ _ _ hd h
    rw [PWpResetOkCtorAlts.eq_1] at h ⊢
    exact hd h
  | (pat, b) :: rest, seed, J, ρ, hmax, hwf => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [altsExpandPureWf, Bool.and_eq_true] at hwf
    rw [expandAltsM.eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    dsimp only
    have hrbLe := (expandResetReuseM_maxId b seed hmax.1).1
    have ihB : PWpResetOk ar Δ J ρ Q X b →
        PWpResetOk ar Δ J ρ Q X ((expandResetReuseM b).run seed).1 :=
      fun hb => expandResetReuseM_pwpResetOk b seed hmax.1 hwf.1 hb
    rcases hrb : (expandResetReuseM b).run seed with ⟨b', nb⟩
    rw [hrb] at hrbLe ihB
    dsimp only at hrbLe ihB ⊢
    have ihR := expandAltsM_pwpResetOk (ar := ar) (Δ := Δ) (Q := Q) (X := X)
      rest nb (J := J) (ρ := ρ)
      (Nat.lt_of_lt_of_le hmax.2 hrbLe) hwf.2
    refine ⟨?_, fun hdf => ?_⟩
    · intro tag _ _ hd hct
      cases pat with
      | ctor ci _ =>
        rw [PWpResetOkCtorAlts.eq_2] at hct ⊢
        by_cases hci : ci = tag
        · rw [ite_eq_left hci] at hct ⊢; exact ihB hct
        · rw [ite_eq_right hci] at hct ⊢; exact ihR.1 tag hd hct
      | dflt =>
        rw [PWpResetOkCtorAlts.eq_3] at hct ⊢; exact ihR.1 tag hd hct
    · cases pat with
      | dflt => rw [PWpResetOkDfltAlts.eq_2] at hdf ⊢; exact ihB hdf
      | ctor _ _ => rw [PWpResetOkDfltAlts.eq_3] at hdf ⊢; exact ihR.2 hdf
end

/-- `expandResetReuseAt` preserves Tier-P pure `PWp` for every `NoOrphanReuse` + `ExpandPureWf`
code tree satisfying `PWpResetOk`. -/
theorem expandResetReuseAt_pwp_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {c : LcCode} {seed : Nat}
    (hseed : codeMaxId c < seed) (horph : NoOrphanReuse [] c = true)
    (hwf : ExpandPureWf c = true) (h : PWpResetOk ar Δ J ρ Q X c) :
    PWp ar Δ J ρ Q X (expandResetReuseAt c seed).1 :=
  PWpResetOk_to_PWp_of_noResetReuse _ (expandResetReuseAt_noResetReuse hseed horph)
    (expandResetReuseM_pwpResetOk c seed hseed hwf h)

/-- **`expandResetReuse` Tier-P Soundness**: `expandResetReuse` preserves pure value semantics
`PWp` (across both demonic `isShared` fast-path mutation and slow-path fresh allocation). -/
theorem expandResetReuse_pwp_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {c : LcCode}
    (horph : NoOrphanReuse [] c = true) (hwf : ExpandPureWf c = true)
    (h : PWpResetOk ar Δ J ρ Q X c) :
    PWp ar Δ J ρ Q X (expandResetReuse c) :=
  expandResetReuseAt_pwp_sound (Nat.lt_succ_self _) horph hwf h

/-- Module-level `PWpResetOk` contract for `expandResetReuseMod`. -/
@[expose] def PModuleResetOk (Δ : PEnv) (m : LcModule) : Prop :=
  ∀ d ∈ m.decls, ∀ as Q X,
    as.length = d.params.length → Δ d.name as Q X →
    PWpResetOk (modArityOf m) Δ PJEnv.empty (PValEnv.empty.bindAll d.params as) Q X d.body

/-- Measure-indexed module-level `PWpResetOk` contract for `expandResetReuseMod`. -/
@[expose] def PModuleResetOkIdx (Δ : Nat → PEnv) (m : LcModule) : Prop :=
  (∀ k, PEnv.le (Δ k) (Δ (k + 1))) ∧
  ∀ k, ∀ d ∈ m.decls, ∀ as Q X,
    as.length = d.params.length → Δ k d.name as Q X →
    PWpResetOk (modArityOf m) (match k with | 0 => PEnv.bot | k' + 1 => Δ k')
      PJEnv.empty (PValEnv.empty.bindAll d.params as) Q X d.body

theorem modArityOf_expandResetReuseMod (m : LcModule) :
    modArityOf (expandResetReuseMod m) = modArityOf m := by
  funext f
  dsimp only [modArityOf, expandResetReuseMod]
  generalize m.decls = ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.find?_cons]
    have hnm : (expandResetReuseDecl d).name = d.name := rfl
    have hps : (expandResetReuseDecl d).params = d.params := rfl
    rw [hnm]
    cases d.name == f
    · exact ih
    · simp [hps]

/-- Module-level Tier-P preservation (`PModuleOk`) for `expandResetReuseMod`. -/
theorem expandResetReuse_pModuleOk {Δ : PEnv} {m : LcModule}
    (horph : ∀ d ∈ m.decls, NoOrphanReuse [] d.body = true)
    (hwf : ∀ d ∈ m.decls, ExpandPureWf d.body = true)
    (hm : PModuleResetOk Δ m) :
    PModuleOk Δ (expandResetReuseMod m) := by
  intro d' hd' as Q X hlen hΔ
  rw [modArityOf_expandResetReuseMod]
  dsimp only [expandResetReuseMod] at hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  dsimp only [expandResetReuseDecl] at hlen hΔ ⊢
  have hseed : codeMaxId d.body < declMaxId d + 1 := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  exact expandResetReuseAt_pwp_sound hseed (horph d hd) (hwf d hd) (hm d hd as Q X hlen hΔ)

/-- Measure-indexed module-level Tier-P preservation (`PModuleOkIdx`) for `expandResetReuseMod`. -/
theorem expandResetReuse_pModuleOkIdx {Δ : Nat → PEnv} {m : LcModule}
    (horph : ∀ d ∈ m.decls, NoOrphanReuse [] d.body = true)
    (hwf : ∀ d ∈ m.decls, ExpandPureWf d.body = true)
    (hm : PModuleResetOkIdx Δ m) :
    PModuleOkIdx Δ (expandResetReuseMod m) := by
  refine ⟨hm.1, fun k d' hd' as Q X hlen hΔ => ?_⟩
  rw [modArityOf_expandResetReuseMod]
  dsimp only [expandResetReuseMod] at hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  dsimp only [expandResetReuseDecl] at hlen hΔ ⊢
  have hseed : codeMaxId d.body < declMaxId d + 1 := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  exact expandResetReuseAt_pwp_sound hseed (horph d hd) (hwf d hd) (hm.2 k d hd as Q X hlen hΔ)

end LeanQbe.T.LeanLCNF.Passes.ResetReuse

end
