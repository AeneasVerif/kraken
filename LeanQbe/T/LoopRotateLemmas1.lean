module

public import LeanQbe.T.LoopRotate
public import LeanQbe.T.LoopRotateLemmas0
public import LeanQbe.T.FlatDirectLemmas
public import LeanQbe.T.PassFlatKit
public import LeanQbe.T.OptUtilLemmas
public import LeanQbe.T.Module

/-!
# Direct `TFlat` `callsOkTF` and `wfCheck` Proofs for `LoopRotate`

Proves `callsOkTF` preservation (`rewriteRotWithFlat_callsOk_top`, `loopRotateFlat_callsOk`) and
`wfCheck` preservation (`rewriteRotWithFlat_wfCheck_top`, `loopRotateFlat_wfCheck`) directly on
`TFlat rs → TFlat rs`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace RotImpl

open LoopRotate
open OptFlatPlanKit
open PassFlatKit (listGet?_self_none ctxTypes_len_eq ctxTypes_pushTup)

/-! ## 3. `callsOkTF` Preservation (`rewriteRotWithFlat_callsOk`, `loopRotateFlat_callsOk`) -/

/-- Every `.expand`/`.expandOrKeep` label callback in `inLE` produces `callsOkTF` output. -/
private def RotLblCalls (a : List SigEntry) (x : List Sym) {rs : List Ty}
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × RotLFlat rs ts)) : Prop :=
  ∀ (j : Nat), j < inLD →
    ∀ (ts : List Ty) (p : RotLFlat rs ts), resolveLabel inLD inLE ts j = some p →
      match p with
      | .expand f | .expandOrKeep f _ => ∀ ovd old args, PassFlatKit.callsOkTF a x (f ovd old args)
      | .keep _ | .dead => True

private theorem rotLblCalls_insert {a : List SigEntry} {x : List Sym} {rs : List Ty}
    {inLD : Nat} {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    (hL : RotLblCalls a x inLD inLE) {ts : List Ty} (p : RotLFlat rs ts)
    (hp : match p with
      | .expand f | .expandOrKeep f _ => ∀ ovd old args, PassFlatKit.callsOkTF a x (f ovd old args)
      | .keep _ | .dead => True) :
    RotLblCalls a x (inLD + 1) (inLE.insert inLD ⟨ts, p⟩) := by
  intro j hjlt ts' p' hres
  dsimp only [resolveLabel] at hres
  cases j with
  | zero =>
    rw [show inLD + 1 - 1 - 0 = inLD by omega, Trie.find?_insert_self] at hres
    dsimp only at hres
    cases hcast : castListTy ts ts' p with
    | none => rw [hcast] at hres; cases hres
    | some p'' =>
      rw [hcast] at hres
      have hteq : ts = ts' := by
        unfold castListTy at hcast; split at hcast
        · assumption
        · cases hcast
      subst hteq; rw [PassFlatKit.castListTy_self] at hcast
      injection hcast with h1; subst h1; injection hres with h2; subst h2; exact hp
  | succ j' =>
    have hne : inLD + 1 - 1 - (j' + 1) ≠ inLD := by omega
    rw [Trie.find?_insert_ne _ _ hne] at hres
    have heq : inLD + 1 - 1 - (j' + 1) = inLD - 1 - j' := by omega
    exact hL j' (Nat.lt_of_succ_lt_succ hjlt) ts' p'
      (by dsimp only [resolveLabel]; rw [← heq]; exact hres)

private theorem rotLblCalls_push_keep {a : List SigEntry} {x : List Sym} {rs : List Ty}
    {inLD : Nat} {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)} :
    {sig : List (List Ty)} → (ls : Tup KL sig) → RotLblCalls a x inLD inLE →
    RotLblCalls a x (inLD + sig.length) (insertTupEnv inLD inLE (wrapKeepLabelsFlat (rs := rs) ls))
  | [], (), hL => hL
  | ts :: sig', (j, ls), hL => by
    dsimp only [wrapKeepLabelsFlat, insertTupEnv, List.length_cons]
    have hL1 := rotLblCalls_insert hL (ts := ts) (.keep j) trivial
    simpa [Nat.add_assoc, Nat.add_comm 1 sig'.length] using rotLblCalls_push_keep ls hL1

mutual
private theorem flatExprFlat_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty} :
    (tf : TFlat rs) → (inVD outVD inLD outLD : Nat) →
    (inVE : Trie ((t : Ty) × OptArg K t)) → (inLE : Trie ((ts : List Ty) × RotLFlat rs ts)) →
    {Γ : List Ty} → {Δ : List (List Ty)} → Δ.length = inLD → tf.wfCheck Γ Δ = true →
    RotLblCalls a x inLD inLE → PassFlatKit.callsOkTF a x tf →
    PassFlatKit.callsOkTF a x (flatExprFlat tf inVD inVE inLD inLE outVD outLD)
  | .let_ _ k, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    exact flatExprFlat_callsOk k _ _ _ _ _ _ hΔ hwf.2 hL hc
  | .roAddr _ k, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc
  | .fnAddr _ k, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc =>
    flatExprFlat_callsOk k _ _ _ _ _ _ hΔ hwf hL hc
  | .load _ _ k, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    exact flatExprFlat_callsOk k _ _ _ _ _ _ hΔ hwf.2 hL hc
  | .store _ _ k, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    exact flatExprFlat_callsOk k _ _ _ _ _ _ hΔ hwf.2 hL hc
  | .call _ _ _ k _, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    exact ⟨hc.1, flatExprFlat_callsOk k _ _ _ _ _ _ hΔ hwf.2 hL hc.2⟩
  | .callTable _ _ _ _ k, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    exact ⟨hc.1, flatExprFlat_callsOk k _ _ _ _ _ _ hΔ hwf.2 hL hc.2⟩
  | .callInd _ _ _ k, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    exact flatExprFlat_callsOk k _ _ _ _ _ _ hΔ hwf.2 hL hc
  | .stackalloc _ _ ts body k, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hLb : RotLblCalls (rs := rs) a x 1
        (Trie.empty.insert 0 ⟨ts, (.keep 0 : RotLFlat rs ts)⟩) :=
      rotLblCalls_insert (fun _ h0 => absurd h0 (Nat.not_lt_zero _)) (.keep 0) trivial
    exact ⟨flatExprFlat_callsOk body _ _ _ _ _ _ rfl hwf.1 hLb hc.1,
      flatExprFlat_callsOk k _ _ _ _ _ _ hΔ hwf.2 hL hc.2⟩
  | .jnz _ t e, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    exact ⟨flatExprFlat_callsOk t _ _ _ _ _ _ hΔ hwf.1.2 hL hc.1,
      flatExprFlat_callsOk e _ _ _ _ _ _ hΔ hwf.2 hL hc.2⟩
  | .jump j _, _, outVD, inLD, outLD, _, inLE, _, Δ, hΔ, hwf, hL, _ => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hjlt : j < inLD := by
      cases hget : listGet? Δ j with
      | none => rw [hget] at hwf; cases hwf.1
      | some _ => exact hΔ ▸ PassFlatKit.listGet?_lt_length hget
    dsimp only [flatExprFlat]
    cases hres : resolveLabel inLD inLE _ j with
    | none => trivial
    | some p =>
      have hp := hL j hjlt _ p hres
      cases p with
      | keep _ | dead => trivial
      | expand _ | expandOrKeep _ _ => exact hp outVD outLD _
  | .ret _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .exit _ _, _, _, _, _, _, _, _, _, _, _, _, hc => hc
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .group (sig := sig) bs k, _, _, inLD, outLD, _, inLE, _, Δ, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hΔ' : (pushTypes sig Δ).length = inLD + sig.length := by rw [length_pushTypes, hΔ]
    have hL' := rotLblCalls_push_keep (rs := rs) (Tup.levels sig outLD) hL
    exact ⟨flatBlocksFlat_callsOk bs _ _ _ _ _ _ hΔ' hwf.1 hL' hc.1,
      flatExprFlat_callsOk k _ _ _ _ _ _ hΔ' hwf.2 hL' hc.2⟩

private theorem flatBlocksFlat_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → (inVD outVD inLD outLD : Nat) →
    (inVE : Trie ((t : Ty) × OptArg K t)) → (inLE : Trie ((ts : List Ty) × RotLFlat rs ts)) →
    {Γ : List Ty} → {Δ : List (List Ty)} → Δ.length = inLD → tb.wfCheck Γ Δ = true →
    RotLblCalls a x inLD inLE → PassFlatKit.callsOkBs a x tb →
    PassFlatKit.callsOkBs a x (flatBlocksFlat tb inVD inVE inLD inLE outVD outLD)
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, .cons b bs, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc => by
    obtain ⟨hb, hbs⟩ := wf_cons hwf
    exact ⟨flatExprFlat_callsOk b _ _ _ _ _ _ hΔ hb hL hc.1,
      flatBlocksFlat_callsOk bs _ _ _ _ _ _ hΔ hbs hL hc.2⟩
end

private theorem hdrPeelFlat_callsOk {a : List SigEntry} {x : List Sym} {rs tail : List Ty}
    (dir wantCont : Bool) : (hdr : HdrPlan) → (ms : List (List Bool)) →
    (params : Tup K (stepMasksSig hdr ms tail)) →
    {tf arm : TFlat rs} → {inVD iv' : Nat} →
    {inVE ie' : Trie ((t : Ty) × OptArg K t)} → {Γ : List Ty} → {Δ : List (List Ty)} →
    hdrPeelFlat dir wantCont hdr ms params tf inVD inVE = some (arm, iv', ie') →
    tf.wfCheck Γ Δ = true → PassFlatKit.callsOkTF a x tf →
    ∃ Γ_out, arm.wfCheck Γ_out Δ = true ∧ PassFlatKit.callsOkTF a x arm
  | [], _, _, tf, _, _, _, _, _, Γ, _, hpeel, hwf, hc => by
    cases tf with
    | jnz _ t e =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [hdrPeelFlat] at hpeel; injection hpeel with hpeel; injection hpeel with h1 _
      subst h1; cases wantCont == dir
      · exact ⟨Γ, hwf.2, hc.2⟩
      · exact ⟨Γ, hwf.1.2, hc.1⟩
    | _ => cases hpeel
  | .let_ dts :: ss, ms, params, tf, _, _, _, _, _, _, _, hpeel, hwf, hc => by
    cases tf with
    | let_ op k =>
      rename_i dts'
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [hdrPeelFlat] at hpeel
      cases hdec : tysDecEq dts dts' with
      | isFalse _ => rw [hdec] at hpeel; cases hpeel
      | isTrue heq =>
        subst heq; rw [hdec] at hpeel; dsimp only at hpeel
        exact hdrPeelFlat_callsOk dir wantCont ss ms.tail _ hpeel hwf.2 hc
    | _ => cases hpeel
  | .load t :: ss, ms, params, tf, _, _, _, _, _, _, _, hpeel, hwf, hc => by
    cases tf with
    | load t' _ k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [hdrPeelFlat] at hpeel
      cases hdec : tyDecEq t t' with
      | isFalse _ => rw [hdec] at hpeel; cases hpeel
      | isTrue heq =>
        subst heq; simp only [hdec] at hpeel
        exact hdrPeelFlat_callsOk dir wantCont ss ms.tail _ hpeel hwf.2 hc
    | _ => cases hpeel
  | .test tdir :: ss, ms, params, tf, _, _, _, _, _, _, _, hpeel, hwf, hc => by
    cases tf with
    | jnz _ t e =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [hdrPeelFlat] at hpeel
      cases tdir
      · exact hdrPeelFlat_callsOk dir wantCont ss ms.tail _ hpeel hwf.2 hc.2
      · exact hdrPeelFlat_callsOk dir wantCont ss ms.tail _ hpeel hwf.1.2 hc.1
    | _ => cases hpeel

private theorem hdrEmitFlat_callsOk {a : List SigEntry} {x : List Sym} {rs tailC tailX : List Ty}
    (dir : Bool) (tc : Tup (Arg K) tailC) (tx : Tup (Arg K) tailX) :
    (hdr : HdrPlan) → (cMs xMs : List (List Bool)) → (tf : TFlat rs) →
    (inVD outVD inLD outLD : Nat) →
    (inVE : Trie ((t : Ty) × OptArg K t)) → (inLE : Trie ((ts : List Ty) × RotLFlat rs ts)) →
    {Γ : List Ty} → {Δ : List (List Ty)} → Δ.length = inLD → tf.wfCheck Γ Δ = true →
    RotLblCalls a x inLD inLE → PassFlatKit.callsOkTF a x tf →
    (kC : Nat → Tup (Arg K) (stepMasksSig hdr cMs tailC) → TFlat rs) →
    (kX : TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) → Nat →
      Tup (Arg K) (stepMasksSig hdr xMs tailX) → TFlat rs) →
    (∀ od ra, PassFlatKit.callsOkTF a x (kC od ra)) →
    (∀ ex iv ie od xa {Γx}, ex.wfCheck Γx Δ = true → PassFlatKit.callsOkTF a x ex →
      PassFlatKit.callsOkTF a x (kX ex iv ie od xa)) →
    PassFlatKit.callsOkTF a x
      (hdrEmitFlat dir tc tx hdr cMs xMs tf inVD inVE inLD inLE outVD outLD kC kX)
  | [], _, _, tf, _, _, _, _, _, _, _, _, _, hwf, _, hc, _, _, hkC, hkX => by
    cases tf with
    | jnz _ t e =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      cases dir <;> dsimp only [hdrEmitFlat, PassFlatKit.callsOkTF]
      · exact ⟨hkX t _ _ _ _ hwf.1.2 hc.1, hkC _ _⟩
      · exact ⟨hkC _ _, hkX e _ _ _ _ hwf.2 hc.2⟩
    | _ => trivial
  | .let_ dts :: ss, cMs, xMs, tf, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc, _, _, hkC, hkX => by
    cases tf with
    | let_ op k =>
      rename_i dts'
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [hdrEmitFlat]
      cases hdec : tysDecEq dts dts' with
      | isFalse _ => trivial
      | isTrue heq =>
        subst heq; dsimp only [PassFlatKit.callsOkTF]
        exact hdrEmitFlat_callsOk dir tc tx ss cMs.tail xMs.tail k _ _ _ _ _ _ hΔ hwf.2 hL hc
          _ _ (fun _ _ => hkC _ _) (fun _ _ _ _ _ _ h1 h2 => hkX _ _ _ _ _ h1 h2)
    | _ => trivial
  | .load t :: ss, cMs, xMs, tf, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc, _, _, hkC, hkX => by
    cases tf with
    | load t' a k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [hdrEmitFlat]
      cases hdec : tyDecEq t t' with
      | isFalse _ => trivial
      | isTrue heq =>
        subst heq; dsimp only [PassFlatKit.callsOkTF]
        exact hdrEmitFlat_callsOk dir tc tx ss cMs.tail xMs.tail k _ _ _ _ _ _ hΔ hwf.2 hL hc
          _ _ (fun _ _ => hkC _ _) (fun _ _ _ _ _ _ h1 h2 => hkX _ _ _ _ _ h1 h2)
    | _ => trivial
  | .test tdir :: ss, cMs, xMs, tf, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc, _, _, hkC, hkX => by
    cases tf with
    | jnz _ t e =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      cases tdir <;> dsimp only [hdrEmitFlat, PassFlatKit.callsOkTF]
      · exact ⟨flatExprFlat_callsOk t _ _ _ _ _ _ hΔ hwf.1.2 hL hc.1,
          hdrEmitFlat_callsOk dir tc tx ss cMs.tail xMs.tail e _ _ _ _ _ _ hΔ hwf.2 hL hc.2
            _ _ hkC hkX⟩
      · exact ⟨hdrEmitFlat_callsOk dir tc tx ss cMs.tail xMs.tail t _ _ _ _ _ _ hΔ hwf.1.2 hL hc.1
            _ _ hkC hkX,
          flatExprFlat_callsOk e _ _ _ _ _ _ hΔ hwf.2 hL hc.2⟩
    | _ => trivial

private theorem rewriteRotWithFlat_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty} :
    (allowHdr : Bool) → (plan : RotPlan) → (tf : TFlat rs) →
    (inVD outVD inLD outLD : Nat) →
    (inVE : Trie ((t : Ty) × OptArg K t)) → (inLE : Trie ((ts : List Ty) × RotLFlat rs ts)) →
    {Γ : List Ty} → {Δ : List (List Ty)} → Δ.length = inLD → tf.wfCheck Γ Δ = true →
    RotLblCalls a x inLD inLE → PassFlatKit.callsOkTF a x tf →
    PassFlatKit.callsOkTF a x (rewriteRotWithFlat allowHdr plan tf inVD inVE inLD inLE outVD outLD)
  | _, .leaf, tf, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc =>
    flatExprFlat_callsOk tf _ _ _ _ _ _ hΔ hwf hL hc
  | allowHdr, .letP p, tf, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc => by
    cases tf with
    | let_ _ k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      exact rewriteRotWithFlat_callsOk allowHdr p k _ _ _ _ _ _ hΔ hwf.2 hL hc
    | _ => trivial
  | allowHdr, .loadP p, tf, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc => by
    cases tf with
    | roAddr _ k | fnAddr _ k =>
      exact rewriteRotWithFlat_callsOk allowHdr p k _ _ _ _ _ _ hΔ hwf hL hc
    | load _ _ k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      exact rewriteRotWithFlat_callsOk allowHdr p k _ _ _ _ _ _ hΔ hwf.2 hL hc
    | _ => trivial
  | allowHdr, .storeP p, tf, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc => by
    cases tf with
    | store _ _ k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      exact rewriteRotWithFlat_callsOk allowHdr p k _ _ _ _ _ _ hΔ hwf.2 hL hc
    | _ => trivial
  | allowHdr, .callP p, tf, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc => by
    cases tf with
    | call _ _ _ k _ =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      exact ⟨hc.1, rewriteRotWithFlat_callsOk allowHdr p k _ _ _ _ _ _ hΔ hwf.2 hL hc.2⟩
    | callTable _ _ _ _ k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      exact ⟨hc.1, rewriteRotWithFlat_callsOk allowHdr p k _ _ _ _ _ _ hΔ hwf.2 hL hc.2⟩
    | callInd _ _ _ k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      exact rewriteRotWithFlat_callsOk allowHdr p k _ _ _ _ _ _ hΔ hwf.2 hL hc
    | _ => trivial
  | allowHdr, .jnzP tp ep, tf, _, outVD, inLD, outLD, _, inLE, _, Δ, hΔ, hwf, hL, hc => by
    cases tf with
    | jnz _ t e =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      exact ⟨rewriteRotWithFlat_callsOk allowHdr tp t _ _ _ _ _ _ hΔ hwf.1.2 hL hc.1,
        rewriteRotWithFlat_callsOk allowHdr ep e _ _ _ _ _ _ hΔ hwf.2 hL hc.2⟩
    | stackalloc _ _ ts body k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      have hLb : RotLblCalls (rs := rs) a x 1
          (Trie.empty.insert 0 ⟨ts, (.keep 0 : RotLFlat rs ts)⟩) :=
        rotLblCalls_insert (fun _ h0 => absurd h0 (Nat.not_lt_zero _)) (.keep 0) trivial
      exact ⟨rewriteRotWithFlat_callsOk false tp body _ _ _ _ _ _ rfl hwf.1 hLb hc.1,
        rewriteRotWithFlat_callsOk allowHdr ep k _ _ _ _ _ _ hΔ hwf.2 hL hc.2⟩
    | jump j _ =>
      cases tp with
      | leaf =>
        cases ep with
        | leaf =>
          dsimp only [rewriteRotWithFlat]
          cases allowHdr
          · trivial
          · dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
            have hjlt : j < inLD := by
              cases hget : listGet? Δ j with
              | none => rw [hget] at hwf; cases hwf.1
              | some _ => exact hΔ ▸ PassFlatKit.listGet?_lt_length hget
            cases hres : resolveLabel inLD inLE _ j with
            | none => trivial
            | some p =>
              have hp := hL j hjlt _ p hres
              cases p with
              | keep _ | dead | expandOrKeep _ _ => trivial
              | expand _ => exact hp outVD outLD _
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | allowHdr, .groupKeep bsP kP, tf, _, _, inLD, outLD, _, inLE, _, Δ, hΔ, hwf, hL, hc => by
    cases tf with
    | group bs k =>
      rename_i sig
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      have hΔ' : (pushTypes sig Δ).length = inLD + sig.length := by rw [length_pushTypes, hΔ]
      have hL' := rotLblCalls_push_keep (rs := rs) (Tup.levels sig outLD) hL
      exact ⟨rewriteKeepBFlat_callsOk allowHdr bsP bs _ _ _ _ _ _ hΔ' hwf.1 hL' hc.1,
        rewriteRotWithFlat_callsOk allowHdr kP k _ _ _ _ _ _ hΔ' hwf.2 hL' hc.2⟩
    | _ => trivial
  | allowHdr, .groupRot dir hdr contMasks exitMode contP exitP entryP, tf,
      inVD, outVD, inLD, outLD, inVE, inLE, Γ, Δ, hΔ, hwf, hL, hc => by
    cases tf with
    | group bs k =>
      dsimp only [rewriteRotWithFlat]
      cases bs with
      | nil => trivial
      | cons b bs' =>
        rename_i ts _
        cases bs' with
        | cons _ _ => trivial
        | nil =>
          dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
          obtain ⟨hb, _⟩ := wf_cons hwf.1
          have hΔ1 : (pushTypes [ts] Δ).length = inLD + 1 := by rw [length_pushTypes, hΔ]; rfl
          have hLdead := rotLblCalls_insert hL (ts := ts) .dead trivial
          have emitOk (outLD_l : Nat)
              (mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs)
              (hmk : ∀ J_rot ovd old args,
                PassFlatKit.callsOkTF a x (mkHdrCont J_rot ovd old args)) :
              PassFlatKit.callsOkTF a x
                (if isPartialMasks hdr contMasks then
                  let J_rot := outLD_l; let J_hdr := outLD_l + 1; let outLD' := outLD_l + 2
                  let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
                  let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
                  let xs := splitTail hdr contMasks rotParams
                  let b0 := match hdrPeelFlat dir true hdr contMasks rotParams b
                      (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
                    | some (arm, iv', ie') =>
                      rewriteRotWithFlat true contP arm iv' ie'
                        (inLD + 1) (inLE.insert inLD ⟨ts, .expandOrKeep (mkHdrCont J_rot) J_hdr⟩)
                        outVD_b0 outLD'
                    | none => .hlt
                  let b1 := mkHdrCont J_rot (outVD + ts.length) outLD'
                    (toArgTup (Tup.levels ts outVD))
                  .group (sig := [rotSig hdr contMasks ts, ts]) (.cons b0 (.cons b1 .nil))
                    (rewriteRotWithFlat allowHdr entryP k inVD inVE
                      (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩) outVD outLD')
                else
                  let J_rot := outLD_l; let outLD' := outLD_l + 1
                  let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
                  let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
                  let xs := splitTail hdr contMasks rotParams
                  let b0 := match hdrPeelFlat dir true hdr contMasks rotParams b
                      (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
                    | some (arm, iv', ie') =>
                      rewriteRotWithFlat allowHdr contP arm iv' ie'
                        (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩)
                        outVD_b0 outLD'
                    | none => .hlt
                  .group (sig := [rotSig hdr contMasks ts]) (.cons b0 .nil)
                    (rewriteRotWithFlat allowHdr entryP k inVD inVE
                      (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩)
                      outVD outLD')) := by
            split
            · refine ⟨⟨?_, hmk _ _ _ _, trivial⟩,
                rewriteRotWithFlat_callsOk allowHdr entryP k _ _ _ _ _ _ hΔ1 hwf.2
                  (rotLblCalls_insert hL (.expand (mkHdrCont outLD_l)) (hmk outLD_l)) hc.2⟩
              cases hp : hdrPeelFlat dir true hdr contMasks _ b _ _ with
              | none => trivial
              | some res =>
                rcases res with ⟨arm, iv', ie'⟩
                obtain ⟨_, harmwf, harmc⟩ :=
                  hdrPeelFlat_callsOk dir true hdr contMasks _ hp hb hc.1.1
                exact rewriteRotWithFlat_callsOk true contP arm _ _ _ _ _ _ hΔ1 harmwf
                  (rotLblCalls_insert hL (.expandOrKeep (mkHdrCont outLD_l) _) (hmk outLD_l)) harmc
            · refine ⟨⟨?_, trivial⟩,
                rewriteRotWithFlat_callsOk allowHdr entryP k _ _ _ _ _ _ hΔ1 hwf.2
                  (rotLblCalls_insert hL (.expand (mkHdrCont outLD_l)) (hmk outLD_l)) hc.2⟩
              cases hp : hdrPeelFlat dir true hdr contMasks _ b _ _ with
              | none => trivial
              | some res =>
                rcases res with ⟨arm, iv', ie'⟩
                obtain ⟨_, harmwf, harmc⟩ :=
                  hdrPeelFlat_callsOk dir true hdr contMasks _ hp hb hc.1.1
                exact rewriteRotWithFlat_callsOk allowHdr contP arm _ _ _ _ _ _ hΔ1 harmwf
                  (rotLblCalls_insert hL (.expand (mkHdrCont outLD_l)) (hmk outLD_l)) harmc
          cases exitMode with
          | inline =>
            refine emitOk outLD
              (fun J_rot curVD curLD args =>
                hdrEmitFlat (tailC := ts) (tailX := ts) dir args args hdr contMasks [] b
                  (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                  (inLD + 1) (inLE.insert inLD ⟨ts, .dead⟩) curVD curLD
                  (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                  (fun ex iv ie od _ =>
                    rewriteRotWithFlat allowHdr exitP ex iv ie
                      (inLD + 1) (inLE.insert inLD ⟨ts, .dead⟩) od curLD))
              fun _ _ _ _ =>
                hdrEmitFlat_callsOk dir _ _ hdr contMasks [] b _ _ _ _ _ _ hΔ1 hb hLdead hc.1.1
                  _ _ (fun _ _ => trivial) (fun ex _ _ _ _ _ hwfex hcex =>
                    rewriteRotWithFlat_callsOk allowHdr exitP ex _ _ _ _ _ _ hΔ1 hwfex hLdead hcex)
          | wrap xsMask hMasks =>
            refine ⟨⟨?_, trivial⟩, emitOk (outLD + 1)
              (fun J_rot curVD curLD args =>
                hdrEmitFlat (tailC := ts) (tailX := filterTys ts xsMask)
                  dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks b
                  (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                  (inLD + 1) (inLE.insert inLD ⟨ts, .dead⟩) curVD curLD
                  (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                  (fun _ _ _ od exArgs => .jump (idxLabel curLD outLD) (idxArgs od exArgs)))
              fun _ _ _ _ =>
                hdrEmitFlat_callsOk dir _ _ hdr contMasks hMasks b _ _ _ _ _ _ hΔ1 hb hLdead hc.1.1
                  _ _ (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)⟩
            cases hp : hdrPeelFlat dir false hdr hMasks _ b _ _ with
            | none => trivial
            | some res =>
              rcases res with ⟨arm, iv', ie'⟩
              obtain ⟨_, harmwf, harmc⟩ := hdrPeelFlat_callsOk dir false hdr hMasks _ hp hb hc.1.1
              exact rewriteRotWithFlat_callsOk allowHdr exitP arm _ _ _ _ _ _
                hΔ1 harmwf hLdead harmc
    | _ => trivial
  | allowHdr, .groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP, tf,
      inVD, outVD, inLD, outLD, inVE, inLE, Γ, Δ, hΔ, hwf, hL, hc => by
    cases tf with
    | group bs k =>
      dsimp only [rewriteRotWithFlat]
      cases bs with
      | nil => trivial
      | cons b bs' =>
        rename_i ts _
        cases bs' with
        | cons _ _ => trivial
        | nil =>
          cases hasg : asSingleJoinGroup b with
          | none => simp only [hasg]; trivial
          | some jg =>
            rcases jg with ⟨tsJoin, joinBody, hdrBody⟩
            have hbeq := asSingleJoinGroup_some hasg
            subst hbeq
            dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
            obtain ⟨hb, _⟩ := wf_cons hwf.1
            dsimp only [TFlat.wfCheck] at hb; simp only [Bool.and_eq_true] at hb
            obtain ⟨hjb, _⟩ := wf_cons hb.1
            have hΔ1 : (pushTypes [ts] Δ).length = inLD + 1 := by rw [length_pushTypes, hΔ]; rfl
            have hΔ2 : (pushTypes [tsJoin] (pushTypes [ts] Δ)).length = inLD + 2 := by
              rw [length_pushTypes, hΔ1]; rfl
            have hLdead := rotLblCalls_insert hL (ts := ts) .dead trivial
            have hLjDead := rotLblCalls_insert hLdead (ts := tsJoin) .dead trivial
            have hLjJoin {inLE' : Trie ((ts : List Ty) × RotLFlat rs ts)}
                (args : Tup (Arg K) ts) (hL' : RotLblCalls a x (inLD + 1) inLE') :
                RotLblCalls a x (inLD + 2)
                  (inLE'.insert (inLD + 1) ⟨tsJoin, .expand fun od ld ja =>
                    .jump (idxLabel ld outLD)
                      (idxArgs od (LoopRotate.tupAppend (tupSelectArgs ts joinMask args) ja))⟩) :=
              rotLblCalls_insert hL' (ts := tsJoin) (.expand fun od ld ja =>
                .jump (idxLabel ld outLD)
                  (idxArgs od (LoopRotate.tupAppend (tupSelectArgs ts joinMask args) ja)))
                (fun _ _ _ => trivial)
            have hjoinOk :=
              rewriteRotWithFlat_callsOk allowHdr joinP joinBody
                (inVD + ts.length + tsJoin.length)
                (outVD + (filterTys ts joinMask ++ tsJoin).length) (inLD + 2) (outLD + 1)
                (insertTupEnv (inVD + ts.length)
                  (insertTupEnv inVD inVE
                    (tupWiden ts joinMask
                      (LoopRotate.tupSplit (filterTys ts joinMask)
                        (Tup.levels (filterTys ts joinMask ++ tsJoin) outVD)).1))
                  (someVarsToOpt
                    (LoopRotate.tupSplit (filterTys ts joinMask)
                      (Tup.levels (filterTys ts joinMask ++ tsJoin) outVD)).2))
                ((inLE.insert inLD ⟨ts, .dead⟩).insert (inLD + 1) ⟨tsJoin, .dead⟩)
                hΔ2 hjb hLjDead hc.1.1.1.1
            have emitOk (outLD_l : Nat)
                (mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs)
                (hmk : ∀ J_rot ovd old args,
                  PassFlatKit.callsOkTF a x (mkHdrCont J_rot ovd old args)) :
                PassFlatKit.callsOkTF a x
                  (if isPartialMasks hdr contMasks then
                    let J_rot := outLD_l; let J_hdr := outLD_l + 1; let outLD' := outLD_l + 2
                    let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
                    let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
                    let xs := splitTail hdr contMasks rotParams
                    let xsArgs := toArgTup xs
                    let b0 := match hdrPeelFlat dir true hdr contMasks rotParams hdrBody
                        (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
                      | some (arm, iv', ie') =>
                        rewriteRotWithFlat true contP arm iv' ie' (inLD + 2)
                          ((inLE.insert inLD ⟨ts, .expandOrKeep (mkHdrCont J_rot) J_hdr⟩).insert
                            (inLD + 1) ⟨tsJoin, .expand fun od ld ja =>
                              .jump (idxLabel ld outLD)
                                (idxArgs od
                                  (LoopRotate.tupAppend (tupSelectArgs ts joinMask xsArgs) ja))⟩)
                          outVD_b0 outLD'
                      | none => .hlt
                    let b1 := mkHdrCont J_rot (outVD + ts.length) outLD'
                      (toArgTup (Tup.levels ts outVD))
                    .group (sig := [rotSig hdr contMasks ts, ts]) (.cons b0 (.cons b1 .nil))
                      (rewriteRotWithFlat allowHdr entryP k inVD inVE
                        (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩) outVD outLD')
                  else
                    let J_rot := outLD_l; let outLD' := outLD_l + 1
                    let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
                    let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
                    let xs := splitTail hdr contMasks rotParams
                    let xsArgs := toArgTup xs
                    let b0 := match hdrPeelFlat dir true hdr contMasks rotParams hdrBody
                        (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
                      | some (arm, iv', ie') =>
                        rewriteRotWithFlat allowHdr contP arm iv' ie' (inLD + 2)
                          ((inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩).insert
                            (inLD + 1) ⟨tsJoin, .expand fun od ld ja =>
                              .jump (idxLabel ld outLD)
                                (idxArgs od
                                  (LoopRotate.tupAppend (tupSelectArgs ts joinMask xsArgs) ja))⟩)
                          outVD_b0 outLD'
                      | none => .hlt
                    .group (sig := [rotSig hdr contMasks ts]) (.cons b0 .nil)
                      (rewriteRotWithFlat allowHdr entryP k inVD inVE
                        (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩)
                        outVD outLD')) := by
              split
              · refine ⟨⟨?_, hmk _ _ _ _, trivial⟩,
                  rewriteRotWithFlat_callsOk allowHdr entryP k _ _ _ _ _ _ hΔ1 hwf.2
                    (rotLblCalls_insert hL (.expand (mkHdrCont outLD_l)) (hmk outLD_l)) hc.2⟩
                cases hp : hdrPeelFlat dir true hdr contMasks _ hdrBody _ _ with
                | none => trivial
                | some res =>
                  rcases res with ⟨arm, iv', ie'⟩
                  obtain ⟨_, harmwf, harmc⟩ :=
                    hdrPeelFlat_callsOk dir true hdr contMasks _ hp hb.2 hc.1.1.2
                  exact rewriteRotWithFlat_callsOk true contP arm _ _ _ _ _ _ hΔ2 harmwf
                    (hLjJoin _ (rotLblCalls_insert hL (.expandOrKeep (mkHdrCont outLD_l) _)
                      (hmk outLD_l))) harmc
              · refine ⟨⟨?_, trivial⟩,
                  rewriteRotWithFlat_callsOk allowHdr entryP k _ _ _ _ _ _ hΔ1 hwf.2
                    (rotLblCalls_insert hL (.expand (mkHdrCont outLD_l)) (hmk outLD_l)) hc.2⟩
                cases hp : hdrPeelFlat dir true hdr contMasks _ hdrBody _ _ with
                | none => trivial
                | some res =>
                  rcases res with ⟨arm, iv', ie'⟩
                  obtain ⟨_, harmwf, harmc⟩ :=
                    hdrPeelFlat_callsOk dir true hdr contMasks _ hp hb.2 hc.1.1.2
                  exact rewriteRotWithFlat_callsOk allowHdr contP arm _ _ _ _ _ _ hΔ2 harmwf
                    (hLjJoin _ (rotLblCalls_insert hL (.expand (mkHdrCont outLD_l)) (hmk outLD_l)))
                    harmc
            dsimp only [asSingleJoinGroup]
            refine ⟨⟨hjoinOk, trivial⟩, ?_⟩
            cases exitMode with
            | inline =>
              refine emitOk (outLD + 1)
                (fun J_rot curVD curLD args =>
                  let inLE_h := (inLE.insert inLD ⟨ts, .dead⟩).insert (inLD + 1)
                    ⟨tsJoin, .expand fun od ld ja =>
                      .jump (idxLabel ld outLD)
                        (idxArgs od (LoopRotate.tupAppend (tupSelectArgs ts joinMask args) ja))⟩
                  hdrEmitFlat (tailC := ts) (tailX := ts) dir args args hdr contMasks [] hdrBody
                    (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                    (inLD + 2) inLE_h curVD curLD
                    (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                    (fun ex iv ie od _ =>
                      rewriteRotWithFlat allowHdr exitP ex iv ie (inLD + 2) inLE_h od curLD))
                fun _ _ _ args =>
                  hdrEmitFlat_callsOk dir _ _ hdr contMasks [] hdrBody _ _ _ _ _ _ hΔ2 hb.2
                    (hLjJoin args hLdead) hc.1.1.2 _ _ (fun _ _ => trivial)
                    (fun ex _ _ _ _ _ hwfex hcex =>
                      rewriteRotWithFlat_callsOk allowHdr exitP ex _ _ _ _ _ _ hΔ2 hwfex
                        (hLjJoin args hLdead) hcex)
            | wrap xsMask hMasks =>
              refine ⟨⟨?_, trivial⟩, emitOk (outLD + 1 + 1)
                (fun J_rot curVD curLD args =>
                  let inLE_h := (inLE.insert inLD ⟨ts, .dead⟩).insert (inLD + 1)
                    ⟨tsJoin, .expand fun od ld ja =>
                      .jump (idxLabel ld outLD)
                        (idxArgs od (LoopRotate.tupAppend (tupSelectArgs ts joinMask args) ja))⟩
                  hdrEmitFlat (tailC := ts) (tailX := filterTys ts xsMask)
                    dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks hdrBody
                    (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                    (inLD + 2) inLE_h curVD curLD
                    (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                    (fun _ _ _ od exArgs =>
                      .jump (idxLabel curLD (outLD + 1)) (idxArgs od exArgs)))
                fun _ _ _ args =>
                  hdrEmitFlat_callsOk dir _ _ hdr contMasks hMasks hdrBody _ _ _ _ _ _ hΔ2 hb.2
                    (hLjJoin args hLdead) hc.1.1.2 _ _ (fun _ _ => trivial)
                    (fun _ _ _ _ _ _ _ _ => trivial)⟩
              cases hp : hdrPeelFlat dir false hdr hMasks _ hdrBody _ _ with
              | none => trivial
              | some res =>
                rcases res with ⟨arm, iv', ie'⟩
                obtain ⟨_, harmwf, harmc⟩ :=
                  hdrPeelFlat_callsOk dir false hdr hMasks _ hp hb.2 hc.1.1.2
                exact rewriteRotWithFlat_callsOk allowHdr exitP arm _ _ _ _ _ _ hΔ2 harmwf
                  (hLjJoin _ hLdead) harmc
    | _ => trivial
where
  rewriteKeepBFlat_callsOk (allowHdr : Bool) : (ps : List RotPlan) →
      {sig : List (List Ty)} → (tb : TBlocks rs sig) →
      (inVD outVD inLD outLD : Nat) →
      (inVE : Trie ((t : Ty) × OptArg K t)) → (inLE : Trie ((ts : List Ty) × RotLFlat rs ts)) →
      {Γ : List Ty} → {Δ : List (List Ty)} → Δ.length = inLD → tb.wfCheck Γ Δ = true →
      RotLblCalls a x inLD inLE → PassFlatKit.callsOkBs a x tb →
      PassFlatKit.callsOkBs a x
        (rewriteRotWithFlat.rewriteKeepBFlat allowHdr ps tb inVD inVE inLD inLE outVD outLD)
    | [], _, tb, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc =>
      flatBlocksFlat_callsOk tb _ _ _ _ _ _ hΔ hwf hL hc
    | _ :: _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
    | p :: ps, _, .cons b bs, _, _, _, _, _, _, _, _, hΔ, hwf, hL, hc => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      exact ⟨rewriteRotWithFlat_callsOk allowHdr p b _ _ _ _ _ _ hΔ hb hL hc.1,
        rewriteKeepBFlat_callsOk allowHdr ps bs _ _ _ _ _ _ hΔ hbs hL hc.2⟩


theorem rewriteRotWithFlat_callsOk_top {a : List SigEntry} {x : List Sym} {as rs : List Ty}
    (plan : RotPlan) (tf : TFlat rs) (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (hc : PassFlatKit.callsOkTF a x tf) :
    PassFlatKit.callsOkTF a x
      (rewriteRotWithFlat false plan tf as.length
        (insertTupEnv 0 .empty (someVarsToOpt (Tup.levels as 0))) 0 .empty as.length 0) :=
  rewriteRotWithFlat_callsOk false plan tf _ _ _ _ _ _ rfl hwf
    (fun _ h => absurd h (Nat.not_lt_zero _)) hc

theorem loopRotateFlat_callsOk {a : List SigEntry} {x : List Sym} {as rs : List Ty}
    (tf : TFlat rs) (cfg : RotConfig := defaultRotConfig)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) (hc : PassFlatKit.callsOkTF a x tf) :
    PassFlatKit.callsOkTF a x (loopRotateFlat as tf cfg) := by
  dsimp only [loopRotateFlat]
  split
  · split
    · exact rewriteRotWithFlat_callsOk false _ tf _ _ 0 0 _ .empty rfl hwf
        (fun _ h0 => absurd h0 (Nat.not_lt_zero _)) hc
    · exact hc
  · exact hc

/-! ## 4. `wfCheck` Preservation (`rewriteRotWithFlat_wfCheck`, `loopRotateFlat_wfCheck`) -/

/-- Well-scopedness invariant for `RotLFlat` label environments. -/
private def LEnvWf {rs : List Ty} (Γ' : List Ty) (Δ Δ' : List (List Ty))
    (inLD outLD : Nat) (inLE : Trie ((ts : List Ty) × RotLFlat rs ts)) : Prop :=
  Δ.length = inLD ∧ Δ'.length = outLD ∧
  ∀ (ts : List Ty) (j : Nat), j < Δ.length → listGet? Δ j = some ts →
    ∃ p : RotLFlat rs ts, inLE.find? (inLD - 1 - j) = some ⟨ts, p⟩ ∧
      match p with
      | .keep outLbl => outLbl < outLD ∧ listGet? Δ' (outLD - 1 - outLbl) = some ts
      | .expand f =>
        ∀ (Γc : List Ty) (Δc : List (List Ty)) (args : Tup (Arg K) ts),
          VExtends Γ' Γc → LExtends Δ' Δc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          (f Γc.length Δc.length args).wfCheck Γc Δc = true
      | .expandOrKeep f lHdr =>
        (lHdr < outLD ∧ listGet? Δ' (outLD - 1 - lHdr) = some ts) ∧
        ∀ (Γc : List Ty) (Δc : List (List Ty)) (args : Tup (Arg K) ts),
          VExtends Γ' Γc → LExtends Δ' Δc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          (f Γc.length Δc.length args).wfCheck Γc Δc = true
      | .dead => True

private theorem LEnvWf.cons {rs : List Ty} {Γ' : List Ty} {Δ Δ' : List (List Ty)}
    {inLD outLD : Nat} {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    (hL : LEnvWf Γ' Δ Δ' inLD outLD inLE) {ts : List Ty} (p : RotLFlat rs ts)
    (hp : match p with
      | .keep outLbl => outLbl < outLD ∧ listGet? Δ' (outLD - 1 - outLbl) = some ts
      | .expand f =>
        ∀ (Γc : List Ty) (Δc : List (List Ty)) (args : Tup (Arg K) ts),
          VExtends Γ' Γc → LExtends Δ' Δc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          (f Γc.length Δc.length args).wfCheck Γc Δc = true
      | .expandOrKeep f lHdr =>
        (lHdr < outLD ∧ listGet? Δ' (outLD - 1 - lHdr) = some ts) ∧
        ∀ (Γc : List Ty) (Δc : List (List Ty)) (args : Tup (Arg K) ts),
          VExtends Γ' Γc → LExtends Δ' Δc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          (f Γc.length Δc.length args).wfCheck Γc Δc = true
      | .dead => True) :
    LEnvWf Γ' (ts :: Δ) Δ' (inLD + 1) outLD (inLE.insert inLD ⟨ts, p⟩) := by
  refine ⟨by rw [List.length_cons, hL.1], hL.2.1, fun ts' j hj hget => ?_⟩
  cases j with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    refine ⟨p, ?_, hp⟩
    rw [show inLD + 1 - 1 - 0 = inLD by omega, Trie.find?_insert_self]
  | succ i =>
    dsimp only [listGet?] at hget; simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
    obtain ⟨p', hfP, hbp'⟩ := hL.2.2 ts' i hj hget
    have hne : inLD - 1 - i ≠ inLD := by have := hL.1; omega
    refine ⟨p', ?_, hbp'⟩
    rw [show inLD + 1 - 1 - (i + 1) = inLD - 1 - i by omega, Trie.find?_insert_ne _ _ hne]
    exact hfP

private theorem LEnvWf.ext {rs : List Ty} {Γ' Γc : List Ty} {Δ Δ' Δc : List (List Ty)}
    {inLD : Nat} {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    (hL : LEnvWf Γ' Δ Δ' inLD Δ'.length inLE)
    (hVext : VExtends Γ' Γc) (hLext : LExtends Δ' Δc) :
    LEnvWf Γc Δ Δc inLD Δc.length inLE := by
  refine ⟨hL.1, rfl, fun ts j hj hget => ?_⟩
  obtain ⟨p, hfP, hp⟩ := hL.2.2 ts j hj hget
  refine ⟨p, hfP, ?_⟩
  cases p with
  | keep outLbl => exact ⟨Nat.lt_of_lt_of_le hp.1 hLext.1, (hLext.2 outLbl hp.1).trans hp.2⟩
  | expand _ =>
    intro Γ2 Δ2 args hV2 hL2 hc2
    exact hp Γ2 Δ2 args (hVext.trans hV2) (hLext.trans hL2) hc2
  | expandOrKeep _ lHdr =>
    exact ⟨⟨Nat.lt_of_lt_of_le hp.1.1 hLext.1, (hLext.2 lHdr hp.1.1).trans hp.1.2⟩,
      fun Γ2 Δ2 args hV2 hL2 hc2 => hp.2 Γ2 Δ2 args (hVext.trans hV2) (hLext.trans hL2) hc2⟩
  | dead => trivial

private theorem LEnvWf.push_Vout {rs : List Ty} {Γ' : List Ty} {Δ Δ' : List (List Ty)}
    {inLD outLD : Nat} {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    (hL : LEnvWf Γ' Δ Δ' inLD outLD inLE) (ts : List Ty) :
    LEnvWf (pushTypes ts Γ') Δ Δ' inLD outLD inLE := by
  have hL0 : LEnvWf Γ' Δ Δ' inLD Δ'.length inLE := hL.2.1 ▸ hL
  simpa [hL.2.1] using hL0.ext (PassFlatKit.LvlExtends.pushTypes_right ts Γ')
    (PassFlatKit.LvlExtends.refl Δ')

private theorem LEnvWf.push_keep {rs : List Ty} {Γ' : List Ty} {Δ Δ' : List (List Ty)}
    {inLD outLD : Nat} {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)} :
    (sig : List (List Ty)) → LEnvWf Γ' Δ Δ' inLD outLD inLE →
    LEnvWf Γ' (pushTypes sig Δ) (pushTypes sig Δ') (inLD + sig.length) (outLD + sig.length)
      (insertTupEnv inLD inLE (wrapKeepLabelsFlat (Tup.levels sig outLD)))
  | [], hL => hL
  | ts :: sig', hL => by
    dsimp only [Tup.levels, wrapKeepLabelsFlat, pushTypes, insertTupEnv]
    have hL0 : LEnvWf Γ' Δ Δ' inLD Δ'.length inLE := hL.2.1 ▸ hL
    have hL1 : LEnvWf Γ' Δ (ts :: Δ') inLD (outLD + 1) inLE := by
      simpa [hL.2.1, Nat.add_comm 1 outLD] using
        hL0.ext (PassFlatKit.LvlExtends.refl Γ') (PassFlatKit.LvlExtends.cons_right ts Δ')
    have hL2 := hL1.cons (.keep outLD) ⟨Nat.lt_succ_self _, by
      rw [Nat.add_sub_cancel, Nat.sub_self]; rfl⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig'.length] using
      LEnvWf.push_keep sig' hL2

mutual
private theorem flatExprFlat_wfCheck {rs : List Ty} :
    (tf : TFlat rs) → {Γ Γ' : List Ty} → {Δ Δ' : List (List Ty)} →
    {inVD outVD inLD outLD : Nat} → {inVE : Trie ((t : Ty) × OptArg K t)} →
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)} →
    VEnvWf Γ Γ' inVD outVD inVE → LEnvWf Γ' Δ Δ' inLD outLD inLE → tf.wfCheck Γ Δ = true →
    (flatExprFlat tf inVD inVE inLD inLE outVD outLD).wfCheck Γ' Δ' = true
  | .let_ (ts := ts) _ k, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [flatExprFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
    exact ⟨checkArgs_flatOpt_resolve hV hwf.1,
      flatExprFlat_wfCheck k (hV.push_fresh ts) (hL.push_Vout ts) hwf.2⟩
  | .roAddr _ k, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf
  | .fnAddr _ k, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf =>
    flatExprFlat_wfCheck k
      (by simpa [Tup.levels, someVarsToOpt, pushTypes, insertTupEnv] using hV.push_fresh [i64])
      (by simpa [pushTypes] using hL.push_Vout [i64]) hwf
  | .load t _ k, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [flatExprFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
    exact ⟨checkArg_flatOpt_resolve hV hwf.1,
      flatExprFlat_wfCheck k
        (by simpa [Tup.levels, someVarsToOpt, pushTypes, insertTupEnv] using hV.push_fresh [t])
        (by simpa [pushTypes] using hL.push_Vout [t]) hwf.2⟩
  | .store _ _ k, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [flatExprFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
    exact ⟨⟨checkArg_flatOpt_resolve hV hwf.1.1, checkArg_flatOpt_resolve hV hwf.1.2⟩,
      flatExprFlat_wfCheck k hV hL hwf.2⟩
  | .call _ bs _ k _, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [flatExprFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
    exact ⟨checkArgs_flatOpt_resolve hV hwf.1,
      flatExprFlat_wfCheck k (hV.push_fresh bs) (hL.push_Vout bs) hwf.2⟩
  | .callTable _ bs _ _ k, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf
  | .callInd _ bs _ k, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [flatExprFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
    exact ⟨⟨checkArg_flatOpt_resolve hV hwf.1.1, checkArgs_flatOpt_resolve hV hwf.1.2⟩,
      flatExprFlat_wfCheck k (hV.push_fresh bs) (hL.push_Vout bs) hwf.2⟩
  | .stackalloc _ _ ts body k, Γ, Γ', _, _, inVD, outVD, _, _, inVE, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [flatExprFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
    have hVb : VEnvWf (i64 :: Γ) (i64 :: Γ') (inVD + 1) (outVD + 1)
        (inVE.insert inVD ⟨i64, some (.var outVD)⟩) := by
      simpa [Tup.levels, someVarsToOpt, pushTypes, insertTupEnv] using hV.push_fresh [i64]
    have hL0 : LEnvWf (rs := rs) (i64 :: Γ') [] [ts] 0 1 .empty :=
      ⟨rfl, rfl, fun _ _ h0 _ => absurd h0 (Nat.not_lt_zero _)⟩
    have hLb := hL0.cons (.keep 0) ⟨Nat.zero_lt_one, rfl⟩
    exact ⟨flatExprFlat_wfCheck body hVb hLb hwf.1,
      flatExprFlat_wfCheck k (hV.push_fresh ts) (hL.push_Vout ts) hwf.2⟩
  | .jnz _ t e, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [flatExprFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
    exact ⟨⟨checkArg_flatOpt_resolve hV hwf.1.1, flatExprFlat_wfCheck t hV hL hwf.1.2⟩,
      flatExprFlat_wfCheck e hV hL hwf.2⟩
  | .jump (ts := ts) j _, _, Γ', Δ, Δ', _, _, _, outLD, _, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hargs := checkArgs_flatOpt_resolve hV hwf.2
    cases hget : listGet? Δ j with
    | none => simp [hget] at hwf
    | some ts' =>
      have hjlt : j < Δ.length := PassFlatKit.listGet?_lt_length hget
      rw [hget] at hwf
      have hts : ts' = ts := by
        have h1 := hwf.1; dsimp only at h1
        cases hdec : listTyDecEq ts' ts with
        | isTrue heq => exact heq | isFalse _ => rw [hdec] at h1; cases h1
      subst hts
      obtain ⟨p, hfP, hp⟩ := hL.2.2 ts' j hjlt hget
      dsimp only [flatExprFlat, resolveLabel]; rw [hfP]; dsimp only
      rw [PassFlatKit.castListTy_self]
      cases p with
      | keep outLbl =>
        dsimp only [TFlat.wfCheck, idxLabel]
        simp only [hp.1, ↓reduceIte, hp.2, listTyDecEq_self_isTrue, Bool.true_and]; exact hargs
      | expand _ =>
        have hVeq := hV.2.1; have hLeq := hL.2.1; rw [← hVeq] at hargs
        rw [← hVeq, ← hLeq]
        exact hp Γ' Δ' _ (PassFlatKit.LvlExtends.refl Γ') (PassFlatKit.LvlExtends.refl Δ') hargs
      | expandOrKeep _ _ =>
        have hVeq := hV.2.1; have hLeq := hL.2.1; rw [← hVeq] at hargs
        rw [← hVeq, ← hLeq]
        exact hp.2 Γ' Δ' _ (PassFlatKit.LvlExtends.refl Γ') (PassFlatKit.LvlExtends.refl Δ') hargs
      | dead => rfl
  | .ret _, _, _, _, _, _, _, _, _, _, _, hV, _, hwf => checkArgs_flatOpt_resolve hV hwf
  | .exit _ _, _, _, _, _, _, _, _, _, _, _, hV, _, hwf => checkArgs_flatOpt_resolve hV hwf
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .group (sig := sig) bs k, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [flatExprFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
    exact ⟨flatBlocksFlat_wfCheck bs hV (LEnvWf.push_keep sig hL) hwf.1,
      flatExprFlat_wfCheck k hV (LEnvWf.push_keep sig hL) hwf.2⟩

private theorem flatBlocksFlat_wfCheck {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → {Γ Γ' : List Ty} →
    {Δ Δ' : List (List Ty)} → {inVD outVD inLD outLD : Nat} →
    {inVE : Trie ((t : Ty) × OptArg K t)} → {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)} →
    VEnvWf Γ Γ' inVD outVD inVE → LEnvWf Γ' Δ Δ' inLD outLD inLE → tb.wfCheck Γ Δ = true →
    (flatBlocksFlat tb inVD inVE inLD inLE outVD outLD).wfCheck Γ' Δ' = true
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, .cons (ts := ts) b bs, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    obtain ⟨hb, hbs⟩ := wf_cons hwf
    dsimp only [flatBlocksFlat, TBlocks.wfCheck]; simp only [Bool.and_eq_true]
    exact ⟨flatExprFlat_wfCheck b (hV.push_fresh ts) (hL.push_Vout ts) hb,
      flatBlocksFlat_wfCheck bs hV hL hbs⟩
end

private theorem hdrPeelFlat_wfCheck {rs tail : List Ty} (dir wantCont : Bool) :
    (hdr : HdrPlan) → (ms : List (List Bool)) → (params : Tup K (stepMasksSig hdr ms tail)) →
    {tf arm : TFlat rs} → {Γ Γ' : List Ty} → {Δ : List (List Ty)} →
    {inVD outVD iv' : Nat} → {inVE ie' : Trie ((t : Ty) × OptArg K t)} →
    hdrPeelFlat dir wantCont hdr ms params tf inVD inVE = some (arm, iv', ie') →
    tf.wfCheck Γ Δ = true → VEnvWf Γ Γ' inVD outVD inVE → LevelsWf Γ' params →
    ∃ Γ_out, arm.wfCheck Γ_out Δ = true ∧ VEnvWf Γ_out Γ' iv' outVD ie'
  | [], _, _, tf, _, Γ, _, _, _, _, _, _, _, hpeel, hwf, hV, _ => by
    cases tf with
    | jnz _ t e =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [hdrPeelFlat] at hpeel; injection hpeel with hpeel
      injection hpeel with h1 h2; injection h2 with h2 h3; subst h1; subst h2; subst h3
      cases wantCont == dir
      · exact ⟨Γ, hwf.2, hV⟩
      · exact ⟨Γ, hwf.1.2, hV⟩
    | _ => cases hpeel
  | .let_ dts :: ss, ms, params, tf, _, _, _, _, _, _, _, _, _, hpeel, hwf, hV, hpar => by
    cases tf with
    | let_ op k =>
      rename_i dts'
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [hdrPeelFlat] at hpeel
      cases hdec : tysDecEq dts dts' with
      | isFalse _ => rw [hdec] at hpeel; cases hpeel
      | isTrue heq =>
        subst heq; rw [hdec] at hpeel; dsimp only at hpeel
        obtain ⟨hl, hr⟩ := LevelsWf.split (filterTys dts (ms.headD [])) hpar
        exact hdrPeelFlat_wfCheck dir wantCont ss ms.tail _ hpeel hwf.2
          (hV.push_widen dts (ms.headD []) _ hl) hr
    | _ => cases hpeel
  | .load t :: ss, ms, params, tf, _, Γ, Γ', _, inVD, outVD, _, inVE, _, hpeel, hwf, hV, hpar => by
    cases tf with
    | load t' _ k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [hdrPeelFlat] at hpeel
      cases hdec : tyDecEq t t' with
      | isFalse _ => rw [hdec] at hpeel; cases hpeel
      | isTrue heq =>
        subst heq; simp only [hdec] at hpeel
        obtain ⟨hl, hr⟩ := LevelsWf.split (filterTys [t] (ms.headD [])) hpar
        have hV' : VEnvWf (t :: Γ) Γ' (inVD + 1) outVD
            (inVE.insert inVD ⟨t,
              (tupWiden [t] (ms.headD [])
                (LoopRotate.tupSplit (filterTys [t] (ms.headD [])) params).1).1⟩) := by
          simpa [pushTypes, insertTupEnv, List.length_singleton] using
            hV.push_widen [t] (ms.headD []) _ hl
        exact hdrPeelFlat_wfCheck dir wantCont ss ms.tail _ hpeel hwf.2 hV' hr
    | _ => cases hpeel
  | .test tdir :: ss, ms, params, tf, _, _, _, _, _, _, _, _, _, hpeel, hwf, hV, hpar => by
    cases tf with
    | jnz _ t e =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [hdrPeelFlat] at hpeel
      cases tdir
      · exact hdrPeelFlat_wfCheck dir wantCont ss ms.tail _ hpeel hwf.2 hV hpar
      · exact hdrPeelFlat_wfCheck dir wantCont ss ms.tail _ hpeel hwf.1.2 hV hpar
    | _ => cases hpeel

private theorem hdrEmitFlat_wfCheck {rs tailC tailX : List Ty} (dir : Bool)
    (tc : Tup (Arg K) tailC) (tx : Tup (Arg K) tailX) :
    (hdr : HdrPlan) → (cMs xMs : List (List Bool)) → (tf : TFlat rs) →
    {Γ Γ' : List Ty} → {Δ Δ' : List (List Ty)} → {inVD outVD inLD outLD : Nat} →
    {inVE : Trie ((t : Ty) × OptArg K t)} → {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)} →
    VEnvWf Γ Γ' inVD outVD inVE → LEnvWf Γ' Δ Δ' inLD outLD inLE → tf.wfCheck Γ Δ = true →
    checkArgs Γ' (idxArgs outVD tc) = true → checkArgs Γ' (idxArgs outVD tx) = true →
    (kC : Nat → Tup (Arg K) (stepMasksSig hdr cMs tailC) → TFlat rs) →
    (kX : TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) → Nat →
      Tup (Arg K) (stepMasksSig hdr xMs tailX) → TFlat rs) →
    (∀ Γc ra, VExtends Γ' Γc → checkArgs Γc (idxArgs Γc.length ra) = true →
      (kC Γc.length ra).wfCheck Γc Δ' = true) →
    (∀ ex Γx Γc iv ie xa, VExtends Γ' Γc → VEnvWf Γx Γc iv Γc.length ie →
      ex.wfCheck Γx Δ = true → checkArgs Γc (idxArgs Γc.length xa) = true →
      (kX ex iv ie Γc.length xa).wfCheck Γc Δ' = true) →
    (hdrEmitFlat dir tc tx hdr cMs xMs tf inVD inVE inLD inLE outVD outLD kC kX).wfCheck
      Γ' Δ' = true
  | [], _, _, tf, _, Γ', _, _, _, _, _, _, _, _, hV, _, hwf, htc, htx, _, _, hkC, hkX => by
    cases tf with
    | jnz _ t e =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      have hVeq := hV.2.1; rw [← hVeq] at htc htx ⊢
      cases dir <;> dsimp only [hdrEmitFlat]
      · simp only [Bool.false_eq_true, ↓reduceIte, TFlat.wfCheck, Bool.and_eq_true]
        exact ⟨⟨checkArg_flatOpt_resolve (hVeq ▸ hV) hwf.1.1,
          hkX t _ Γ' _ _ _ (PassFlatKit.LvlExtends.refl Γ') (hVeq ▸ hV) hwf.1.2 htx⟩,
          hkC Γ' _ (PassFlatKit.LvlExtends.refl Γ') htc⟩
      · simp only [↓reduceIte, TFlat.wfCheck, Bool.and_eq_true]
        exact ⟨⟨checkArg_flatOpt_resolve (hVeq ▸ hV) hwf.1.1,
          hkC Γ' _ (PassFlatKit.LvlExtends.refl Γ') htc⟩,
          hkX e _ Γ' _ _ _ (PassFlatKit.LvlExtends.refl Γ') (hVeq ▸ hV) hwf.2 htx⟩
    | _ => rfl
  | .let_ dts :: ss, cMs, xMs, tf, Γ, Γ', _, _, _, outVD, _, _, _, _,
      hV, hL, hwf, htc, htx, _, _, hkC, hkX => by
    cases tf with
    | let_ op k =>
      rename_i dts'
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [hdrEmitFlat]
      cases hdec : tysDecEq dts dts' with
      | isFalse _ => rfl
      | isTrue heq =>
        subst heq; dsimp only [TFlat.wfCheck]; simp only [Bool.and_eq_true]
        refine ⟨checkArgs_flatOpt_resolve hV hwf.1, ?_⟩
        have hV' := hV.push_fresh dts
        have hExt1 : VExtends Γ' (pushTypes dts Γ') := PassFlatKit.LvlExtends.pushTypes_right dts Γ'
        have hlen1 : (pushTypes dts Γ').length = outVD + dts.length := by
          rw [length_pushTypes, hV.2.1]
        have htc' : checkArgs (pushTypes dts Γ') (idxArgs (outVD + dts.length) tc) = true := by
          rw [← hlen1]; exact checkArgs_idxArgs_ext hExt1 (hV.2.1 ▸ htc)
        have htx' : checkArgs (pushTypes dts Γ') (idxArgs (outVD + dts.length) tx) = true := by
          rw [← hlen1]; exact checkArgs_idxArgs_ext hExt1 (hV.2.1 ▸ htx)
        have hys1 : checkArgs (pushTypes dts Γ')
            (idxArgs (pushTypes dts Γ').length (toArgTup (Tup.levels dts outVD))) = true :=
          (hV.2.1 ▸ LevelsWf.of_pushTypes dts Γ').toArgTup_checkArgs
        refine hdrEmitFlat_wfCheck dir tc tx ss cMs.tail xMs.tail k hV' (hL.push_Vout dts) hwf.2
          htc' htx' _ _ (fun Γc rest hExt2 hrest => ?_)
          (fun ex Γx Γc iv ie rest hExt2 hVx hex hrest => ?_)
        · refine hkC Γc _ (hExt1.trans hExt2) ?_
          rw [idxArgs_tupAppend, checkArgs_tupAppend, Bool.and_eq_true]
          exact ⟨checkArgs_tupSelectArgs dts _ (checkArgs_idxArgs_ext hExt2 hys1), hrest⟩
        · refine hkX ex Γx Γc iv ie _ (hExt1.trans hExt2) hVx hex ?_
          rw [idxArgs_tupAppend, checkArgs_tupAppend, Bool.and_eq_true]
          exact ⟨checkArgs_tupSelectArgs dts _ (checkArgs_idxArgs_ext hExt2 hys1), hrest⟩
    | _ => rfl
  | .load t :: ss, cMs, xMs, tf, Γ, Γ', Δ, Δ', inVD, outVD, inLD, outLD, inVE, inLE,
      hV, hL, hwf, htc, htx, _, _, hkC, hkX => by
    cases tf with
    | load t' _ k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [hdrEmitFlat]
      cases hdec : tyDecEq t t' with
      | isFalse _ => rfl
      | isTrue heq =>
        subst heq; dsimp only [TFlat.wfCheck]; simp only [Bool.and_eq_true]
        refine ⟨checkArg_flatOpt_resolve hV hwf.1, ?_⟩
        have hV' : VEnvWf (t :: Γ) (t :: Γ') (inVD + 1) (outVD + 1)
            (inVE.insert inVD ⟨t, some (.var outVD)⟩) := by
          simpa [Tup.levels, someVarsToOpt, pushTypes, insertTupEnv] using hV.push_fresh [t]
        have hL' : LEnvWf (t :: Γ') Δ Δ' inLD outLD inLE := by
          simpa [pushTypes] using hL.push_Vout [t]
        have hExt1 : VExtends Γ' (t :: Γ') := PassFlatKit.LvlExtends.cons_right t Γ'
        have hlen1 : (t :: Γ').length = outVD + 1 := by rw [List.length_cons, hV.2.1]
        have htc' : checkArgs (t :: Γ') (idxArgs (outVD + 1) tc) = true := by
          rw [← hlen1]; exact checkArgs_idxArgs_ext hExt1 (hV.2.1 ▸ htc)
        have htx' : checkArgs (t :: Γ') (idxArgs (outVD + 1) tx) = true := by
          rw [← hlen1]; exact checkArgs_idxArgs_ext hExt1 (hV.2.1 ▸ htx)
        have hys1 : checkArgs (t :: Γ')
            (idxArgs (ts := [t]) (t :: Γ').length ((.var outVD : Arg K t), ())) = true := by
          simpa [Tup.levels, toArgTup, pushTypes] using
            (hV.2.1 ▸ LevelsWf.of_pushTypes [t] Γ').toArgTup_checkArgs
        refine hdrEmitFlat_wfCheck dir tc tx ss cMs.tail xMs.tail k hV' hL' hwf.2 htc' htx' _ _
          (fun Γc rest hExt2 hrest => ?_) (fun ex Γx Γc iv ie rest hExt2 hVx hex hrest => ?_)
        · refine hkC Γc _ (hExt1.trans hExt2) ?_
          rw [idxArgs_tupAppend, checkArgs_tupAppend, Bool.and_eq_true]
          exact ⟨checkArgs_tupSelectArgs [t] _ (checkArgs_idxArgs_ext hExt2 hys1), hrest⟩
        · refine hkX ex Γx Γc iv ie _ (hExt1.trans hExt2) hVx hex ?_
          rw [idxArgs_tupAppend, checkArgs_tupAppend, Bool.and_eq_true]
          exact ⟨checkArgs_tupSelectArgs [t] _ (checkArgs_idxArgs_ext hExt2 hys1), hrest⟩
    | _ => rfl
  | .test tdir :: ss, cMs, xMs, tf, _, _, _, _, _, _, _, _, _, _,
      hV, hL, hwf, htc, htx, _, _, hkC, hkX => by
    cases tf with
    | jnz _ t e =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      cases tdir <;> dsimp only [hdrEmitFlat]
      · simp only [Bool.false_eq_true, ↓reduceIte, TFlat.wfCheck, Bool.and_eq_true]
        exact ⟨⟨checkArg_flatOpt_resolve hV hwf.1.1, flatExprFlat_wfCheck t hV hL hwf.1.2⟩,
          hdrEmitFlat_wfCheck dir tc tx ss cMs.tail xMs.tail e hV hL hwf.2 htc htx _ _ hkC hkX⟩
      · simp only [↓reduceIte, TFlat.wfCheck, Bool.and_eq_true]
        exact ⟨⟨checkArg_flatOpt_resolve hV hwf.1.1,
          hdrEmitFlat_wfCheck dir tc tx ss cMs.tail xMs.tail t hV hL hwf.1.2 htc htx _ _ hkC hkX⟩,
          flatExprFlat_wfCheck e hV hL hwf.2⟩
    | _ => rfl

private theorem groupRotJoin_wfCheck {rs : List Ty} (allowHdr dir : Bool) (hdr : HdrPlan)
    (contMasks : List (List Bool)) (exitMode : ExitMode) (joinMask : List Bool)
    (joinP contP exitP entryP : RotPlan)
    (ih_join : ∀ (tf : TFlat rs) {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)}
      {inVD outVD inLD outLD : Nat} {inVE : Trie ((t : Ty) × OptArg K t)}
      {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)},
      VEnvWf Γ Γ' inVD outVD inVE → LEnvWf Γ' Δ Δ' inLD outLD inLE → tf.wfCheck Γ Δ = true →
      (rewriteRotWithFlat allowHdr joinP tf inVD inVE inLD inLE outVD outLD).wfCheck Γ' Δ' = true)
    (ih_cont : ∀ (allow' : Bool) (tf : TFlat rs) {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)}
      {inVD outVD inLD outLD : Nat} {inVE : Trie ((t : Ty) × OptArg K t)}
      {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)},
      VEnvWf Γ Γ' inVD outVD inVE → LEnvWf Γ' Δ Δ' inLD outLD inLE → tf.wfCheck Γ Δ = true →
      (rewriteRotWithFlat allow' contP tf inVD inVE inLD inLE outVD outLD).wfCheck Γ' Δ' = true)
    (ih_exit : ∀ (tf : TFlat rs) {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)}
      {inVD outVD inLD outLD : Nat} {inVE : Trie ((t : Ty) × OptArg K t)}
      {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)},
      VEnvWf Γ Γ' inVD outVD inVE → LEnvWf Γ' Δ Δ' inLD outLD inLE → tf.wfCheck Γ Δ = true →
      (rewriteRotWithFlat allowHdr exitP tf inVD inVE inLD inLE outVD outLD).wfCheck Γ' Δ' = true)
    (ih_entry : ∀ (tf : TFlat rs) {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)}
      {inVD outVD inLD outLD : Nat} {inVE : Trie ((t : Ty) × OptArg K t)}
      {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)},
      VEnvWf Γ Γ' inVD outVD inVE → LEnvWf Γ' Δ Δ' inLD outLD inLE → tf.wfCheck Γ Δ = true →
      (rewriteRotWithFlat allowHdr entryP tf inVD inVE inLD inLE outVD outLD).wfCheck Γ' Δ' = true)
    (tf : TFlat rs) {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    (hV : VEnvWf Γ Γ' inVD outVD inVE) (hL : LEnvWf Γ' Δ Δ' inLD outLD inLE)
    (hwf : tf.wfCheck Γ Δ = true) :
    (rewriteRotWithFlat allowHdr
      (.groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP)
      tf inVD inVE inLD inLE outVD outLD).wfCheck Γ' Δ' = true := by
  cases tf with
  | group bs k =>
    cases bs with
    | nil => dsimp only [rewriteRotWithFlat]; rfl
    | cons b bs' =>
      rename_i ts _
      cases bs' with
      | cons _ _ => dsimp only [rewriteRotWithFlat]; rfl
      | nil =>
        cases hasg : asSingleJoinGroup b with
        | none => dsimp only [rewriteRotWithFlat]; rw [hasg]; rfl
        | some jg =>
          rcases jg with ⟨tsJoin, joinBody, hdrBody⟩
          have hbeq := asSingleJoinGroup_some hasg
          subst hbeq
          dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
          obtain ⟨hb, _⟩ := wf_cons hwf.1
          dsimp only [TFlat.wfCheck] at hb; simp only [Bool.and_eq_true] at hb
          obtain ⟨hjb, _⟩ := wf_cons hb.1
          let jSig := filterTys ts joinMask ++ tsJoin
          let Δ_j := jSig :: Δ'
          have hLj_len : Δ_j.length = outLD + 1 := by simp [Δ_j, hL.2.1]
          have hL0 : LEnvWf Γ' Δ Δ' inLD Δ'.length inLE := hL.2.1 ▸ hL
          have hLj : LEnvWf Γ' Δ Δ_j inLD Δ_j.length inLE :=
            hL0.ext (PassFlatKit.LvlExtends.refl Γ') (PassFlatKit.LvlExtends.cons_right jSig Δ')
          have hJj_lt : outLD < Δ_j.length := by rw [hLj_len]; omega
          have hJj_get : listGet? Δ_j (Δ_j.length - 1 - outLD) = some jSig := by
            rw [hLj_len, show outLD + 1 - 1 - outLD = 0 by omega]; rfl
          have mkJoinWf {Γ_cap : List Ty} {Δ_cap : List (List Ty)}
              (hLextJ : LExtends Δ_j Δ_cap) {args : Tup (Arg K) ts}
              (hargs : checkArgs Γ_cap (idxArgs Γ_cap.length args) = true) :
              ∀ (Γc : List Ty) (Δc : List (List Ty)) (ja : Tup (Arg K) tsJoin),
                VExtends Γ_cap Γc → LExtends Δ_cap Δc →
                checkArgs Γc (idxArgs Γc.length ja) = true →
                (TFlat.jump (rs := rs) (idxLabel Δc.length outLD)
                  (idxArgs Γc.length
                    (LoopRotate.tupAppend (tupSelectArgs ts joinMask args) ja))).wfCheck
                  Γc Δc = true := by
            intro Γc Δc ja hVc hLc hja
            dsimp only [TFlat.wfCheck, idxLabel]
            have hLall := hLextJ.trans hLc
            have hlt' : outLD < Δc.length := Nat.lt_of_lt_of_le hJj_lt hLall.1
            have hget' : listGet? Δc (Δc.length - 1 - outLD) = some jSig :=
              (hLall.2 outLD hJj_lt).trans hJj_get
            simp only [hlt', ↓reduceIte, hget', jSig, listTyDecEq_self_isTrue, Bool.true_and]
            rw [idxArgs_tupAppend, checkArgs_tupAppend, Bool.and_eq_true]
            exact ⟨checkArgs_tupSelectArgs ts joinMask (checkArgs_idxArgs_ext hVc hargs), hja⟩
          have hjoinWf :
              (rewriteRotWithFlat allowHdr joinP joinBody
                (inVD + ts.length + tsJoin.length)
                (insertTupEnv (inVD + ts.length)
                  (insertTupEnv inVD inVE
                    (tupWiden ts joinMask
                      (LoopRotate.tupSplit (filterTys ts joinMask)
                        (Tup.levels jSig outVD)).1))
                  (someVarsToOpt
                    (LoopRotate.tupSplit (filterTys ts joinMask)
                      (Tup.levels jSig outVD)).2))
                (inLD + 2)
                ((inLE.insert inLD ⟨ts, .dead⟩).insert (inLD + 1) ⟨tsJoin, .dead⟩)
                (outVD + jSig.length) (outLD + 1)).wfCheck (pushTypes jSig Γ') Δ_j = true := by
            let Γ_j := pushTypes jSig Γ'
            have hpar := hV.2.1 ▸ LevelsWf.of_pushTypes jSig Γ'
            obtain ⟨hl, hr⟩ := LevelsWf.split (filterTys ts joinMask) hpar
            have hVext : VEnvWf Γ Γ_j inVD (outVD + jSig.length) inVE := by
              have hlen : Γ_j.length = outVD + jSig.length := by
                rw [length_pushTypes, hV.2.1]
              rw [← hlen]
              exact (hV.2.1 ▸ hV).extend_out (PassFlatKit.LvlExtends.pushTypes_right jSig Γ')
            have hV2 := (hVext.push_widen ts joinMask _ hl).push_someVars _ hr
            have hL2 := ((hLj_len ▸ hLj.cons (ts := ts) .dead trivial).cons
              (ts := tsJoin) .dead trivial).push_Vout jSig
            exact ih_join joinBody hV2 hL2 hjb
          have emitWf {Δ_l : List (List Ty)} (hLextJ : LExtends Δ_j Δ_l)
              (hL_l : LEnvWf Γ' Δ Δ_l inLD Δ_l.length inLE)
              (mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs)
              (hmk : ∀ (Δ_loop : List (List Ty)) (J_rot : Nat),
                LExtends Δ_l Δ_loop → J_rot < Δ_loop.length →
                listGet? Δ_loop (Δ_loop.length - 1 - J_rot) = some (rotSig hdr contMasks ts) →
                ∀ Γc Δc args, VExtends Γ' Γc → LExtends Δ_loop Δc →
                  checkArgs Γc (idxArgs Γc.length args) = true →
                  (mkHdrCont J_rot Γc.length Δc.length args).wfCheck Γc Δc = true) :
              (if isPartialMasks hdr contMasks then
                let J_rot := Δ_l.length; let J_hdr := Δ_l.length + 1; let outLD' := Δ_l.length + 2
                let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
                let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
                let xs := splitTail hdr contMasks rotParams
                let xsArgs := toArgTup xs
                let b0 := match hdrPeelFlat dir true hdr contMasks rotParams hdrBody
                    (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
                  | some (arm, iv', ie') =>
                    rewriteRotWithFlat true contP arm iv' ie' (inLD + 2)
                      ((inLE.insert inLD ⟨ts, .expandOrKeep (mkHdrCont J_rot) J_hdr⟩).insert
                        (inLD + 1) ⟨tsJoin, .expand fun od ld ja =>
                          .jump (idxLabel ld outLD)
                            (idxArgs od
                              (LoopRotate.tupAppend (tupSelectArgs ts joinMask xsArgs) ja))⟩)
                      outVD_b0 outLD'
                  | none => .hlt
                let b1 := mkHdrCont J_rot (outVD + ts.length) outLD'
                  (toArgTup (Tup.levels ts outVD))
                TFlat.group (sig := [rotSig hdr contMasks ts, ts]) (.cons b0 (.cons b1 .nil))
                  (rewriteRotWithFlat allowHdr entryP k inVD inVE
                    (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩) outVD outLD')
              else
                let J_rot := Δ_l.length; let outLD' := Δ_l.length + 1
                let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
                let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
                let xs := splitTail hdr contMasks rotParams
                let xsArgs := toArgTup xs
                let b0 := match hdrPeelFlat dir true hdr contMasks rotParams hdrBody
                    (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
                  | some (arm, iv', ie') =>
                    rewriteRotWithFlat allowHdr contP arm iv' ie' (inLD + 2)
                      ((inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩).insert
                        (inLD + 1) ⟨tsJoin, .expand fun od ld ja =>
                          .jump (idxLabel ld outLD)
                            (idxArgs od
                              (LoopRotate.tupAppend (tupSelectArgs ts joinMask xsArgs) ja))⟩)
                      outVD_b0 outLD'
                  | none => .hlt
                TFlat.group (sig := [rotSig hdr contMasks ts]) (.cons b0 .nil)
                  (rewriteRotWithFlat allowHdr entryP k inVD inVE
                    (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩)
                    outVD outLD')).wfCheck
                Γ' Δ_l = true := by
            split
            · let Δ_loop := ts :: rotSig hdr contMasks ts :: Δ_l
              have hLext2 : LExtends Δ_l Δ_loop :=
                (PassFlatKit.LvlExtends.cons_right _ Δ_l).trans
                  (PassFlatKit.LvlExtends.cons_right _ _)
              have hlen2 : Δ_loop.length = Δ_l.length + 2 := by simp [Δ_loop]
              have hJr_lt : Δ_l.length < Δ_loop.length := by rw [hlen2]; omega
              have hJr_get : listGet? Δ_loop (Δ_loop.length - 1 - Δ_l.length) =
                  some (rotSig hdr contMasks ts) := by
                rw [hlen2, show Δ_l.length + 2 - 1 - Δ_l.length = 1 by omega]; rfl
              have hJh_lt : Δ_l.length + 1 < Δ_loop.length := by rw [hlen2]; omega
              have hJh_get : listGet? Δ_loop (Δ_loop.length - 1 - (Δ_l.length + 1)) = some ts := by
                rw [hlen2, show Δ_l.length + 2 - 1 - (Δ_l.length + 1) = 0 by omega]; rfl
              have hL_loop : LEnvWf Γ' Δ Δ_loop inLD (Δ_l.length + 2) inLE := by
                simpa [hlen2] using hL_l.ext (PassFlatKit.LvlExtends.refl Γ') hLext2
              have hL_ek := hL_loop.cons (.expandOrKeep (mkHdrCont Δ_l.length) (Δ_l.length + 1))
                ⟨⟨hlen2 ▸ hJh_lt, hlen2 ▸ hJh_get⟩, hmk Δ_loop Δ_l.length hLext2 hJr_lt hJr_get⟩
              have hL_ex := hL_loop.cons (.expand (mkHdrCont Δ_l.length))
                (hmk Δ_loop Δ_l.length hLext2 hJr_lt hJr_get)
              dsimp only [TFlat.wfCheck, TBlocks.wfCheck, pushTypes]
              simp only [Bool.and_eq_true, Bool.and_true]
              refine ⟨⟨?_, ?_⟩, ih_entry k hV hL_ex hwf.2⟩
              · cases hp : hdrPeelFlat dir true hdr contMasks _ hdrBody _ _ with
                | none => rfl
                | some res =>
                  rcases res with ⟨arm, iv', ie'⟩
                  let Γ_b0 := pushTypes (rotSig hdr contMasks ts) Γ'
                  have hpar := hV.2.1 ▸ LevelsWf.of_pushTypes (rotSig hdr contMasks ts) Γ'
                  have hxs := LevelsWf.splitTail hdr contMasks hpar
                  have hVext : VEnvWf Γ Γ_b0 inVD
                      (outVD + (rotSig hdr contMasks ts).length) inVE := by
                    have hlen : Γ_b0.length = outVD + (rotSig hdr contMasks ts).length := by
                      rw [length_pushTypes, hV.2.1]
                    rw [← hlen]
                    exact (hV.2.1 ▸ hV).extend_out
                      (PassFlatKit.LvlExtends.pushTypes_right (rotSig hdr contMasks ts) Γ')
                  have hVb0 := hVext.push_someVars _ hxs
                  obtain ⟨Γ_out, harmwf, hVarm⟩ :=
                    hdrPeelFlat_wfCheck dir true hdr contMasks _ hp hb.2 hVb0 hpar
                  have hLb0 := (hL_ek.push_Vout (rotSig hdr contMasks ts)).cons
                    (ts := tsJoin)
                    (.expand fun od ld ja =>
                      .jump (idxLabel ld outLD)
                        (idxArgs od (LoopRotate.tupAppend
                          (tupSelectArgs ts joinMask (toArgTup
                            (splitTail hdr contMasks (Tup.levels (rotSig hdr contMasks ts) outVD))))
                          ja)))
                    (mkJoinWf (hLextJ.trans hLext2) hxs.toArgTup_checkArgs)
                  exact ih_cont true arm hVarm hLb0 harmwf
              · have hlen1 : (pushTypes ts Γ').length = outVD + ts.length := by
                  rw [length_pushTypes, hV.2.1]
                have hargs1 := (hV.2.1 ▸ LevelsWf.of_pushTypes ts Γ').toArgTup_checkArgs
                simpa [hlen1, hlen2] using
                  hmk Δ_loop Δ_l.length hLext2 hJr_lt hJr_get (pushTypes ts Γ') Δ_loop
                    (toArgTup (Tup.levels ts outVD)) (PassFlatKit.LvlExtends.pushTypes_right ts Γ')
                    (PassFlatKit.LvlExtends.refl Δ_loop) hargs1
            · let Δ_loop := rotSig hdr contMasks ts :: Δ_l
              have hLext1 : LExtends Δ_l Δ_loop := PassFlatKit.LvlExtends.cons_right _ Δ_l
              have hlen1 : Δ_loop.length = Δ_l.length + 1 := by simp [Δ_loop]
              have hJr_lt : Δ_l.length < Δ_loop.length := by rw [hlen1]; omega
              have hJr_get : listGet? Δ_loop (Δ_loop.length - 1 - Δ_l.length) =
                  some (rotSig hdr contMasks ts) := by
                rw [hlen1, show Δ_l.length + 1 - 1 - Δ_l.length = 0 by omega]; rfl
              have hL_loop : LEnvWf Γ' Δ Δ_loop inLD (Δ_l.length + 1) inLE := by
                simpa [hlen1] using hL_l.ext (PassFlatKit.LvlExtends.refl Γ') hLext1
              have hL_ex := hL_loop.cons (.expand (mkHdrCont Δ_l.length))
                (hmk Δ_loop Δ_l.length hLext1 hJr_lt hJr_get)
              dsimp only [TFlat.wfCheck, TBlocks.wfCheck, pushTypes]
              simp only [Bool.and_eq_true, Bool.and_true]
              refine ⟨?_, ih_entry k hV hL_ex hwf.2⟩
              cases hp : hdrPeelFlat dir true hdr contMasks _ hdrBody _ _ with
              | none => rfl
              | some res =>
                rcases res with ⟨arm, iv', ie'⟩
                let Γ_b0 := pushTypes (rotSig hdr contMasks ts) Γ'
                have hpar := hV.2.1 ▸ LevelsWf.of_pushTypes (rotSig hdr contMasks ts) Γ'
                have hxs := LevelsWf.splitTail hdr contMasks hpar
                have hVext : VEnvWf Γ Γ_b0 inVD
                    (outVD + (rotSig hdr contMasks ts).length) inVE := by
                  have hlen : Γ_b0.length = outVD + (rotSig hdr contMasks ts).length := by
                    rw [length_pushTypes, hV.2.1]
                  rw [← hlen]
                  exact (hV.2.1 ▸ hV).extend_out
                    (PassFlatKit.LvlExtends.pushTypes_right (rotSig hdr contMasks ts) Γ')
                have hVb0 := hVext.push_someVars _ hxs
                obtain ⟨Γ_out, harmwf, hVarm⟩ :=
                  hdrPeelFlat_wfCheck dir true hdr contMasks _ hp hb.2 hVb0 hpar
                have hLb0 := (hL_ex.push_Vout (rotSig hdr contMasks ts)).cons
                  (ts := tsJoin)
                  (.expand fun od ld ja =>
                    .jump (idxLabel ld outLD)
                      (idxArgs od (LoopRotate.tupAppend
                        (tupSelectArgs ts joinMask (toArgTup
                          (splitTail hdr contMasks (Tup.levels (rotSig hdr contMasks ts) outVD))))
                        ja)))
                  (mkJoinWf (hLextJ.trans hLext1) hxs.toArgTup_checkArgs)
                exact ih_cont allowHdr arm hVarm hLb0 harmwf
          dsimp only [rewriteRotWithFlat]; rw [hasg]
          dsimp only [TFlat.wfCheck, TBlocks.wfCheck, pushTypes]
          simp only [Bool.and_eq_true, Bool.and_true]
          refine ⟨hjoinWf, ?_⟩
          cases exitMode with
          | inline =>
            rw [← hLj_len]
            refine emitWf (PassFlatKit.LvlExtends.refl Δ_j) hLj
              (fun J_rot curVD curLD args =>
                let inLE_h := (inLE.insert inLD ⟨ts, .dead⟩).insert (inLD + 1)
                  ⟨tsJoin, .expand fun od ld ja =>
                    .jump (idxLabel ld outLD)
                      (idxArgs od (LoopRotate.tupAppend (tupSelectArgs ts joinMask args) ja))⟩
                hdrEmitFlat (tailC := ts) (tailX := ts) dir args args hdr contMasks [] hdrBody
                  (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                  (inLD + 2) inLE_h curVD curLD
                  (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                  (fun ex iv ie od _ =>
                    rewriteRotWithFlat allowHdr exitP ex iv ie (inLD + 2) inLE_h od curLD))
              fun Δ_loop J_rot hLextL hJr_lt hJr_get Γc Δc args hVext hLext hargs => ?_
            have hVc := ((hV.2.1 ▸ hV).extend_out hVext).push_someArgs args hargs
            have hLc := ((hLj.ext hVext (hLextL.trans hLext)).cons (ts := ts) .dead trivial).cons
              (ts := tsJoin)
              (.expand fun od ld ja =>
                .jump (idxLabel ld outLD)
                  (idxArgs od (LoopRotate.tupAppend (tupSelectArgs ts joinMask args) ja)))
              (mkJoinWf (hLextL.trans hLext) hargs)
            refine hdrEmitFlat_wfCheck dir args args hdr contMasks [] hdrBody
              hVc hLc hb.2 hargs hargs
              _ _ (fun Γ2 ra _ hra => ?_) (fun ex _ Γ2 _ _ _ hV2 hVx hex _ => ?_)
            · dsimp only [TFlat.wfCheck, idxLabel]
              have hlt' : J_rot < Δc.length := Nat.lt_of_lt_of_le hJr_lt hLext.1
              have hget' : listGet? Δc (Δc.length - 1 - J_rot) = some (rotSig hdr contMasks ts) :=
                (hLext.2 J_rot hJr_lt).trans hJr_get
              simp only [hlt', ↓reduceIte, hget', listTyDecEq_self_isTrue, Bool.true_and]; exact hra
            · exact ih_exit ex hVx (hLc.ext hV2 (PassFlatKit.LvlExtends.refl Δc)) hex
          | wrap xsMask hMasks =>
            let Δ_w := exitSig hdr hMasks xsMask ts :: Δ_j
            have hLw_len : Δ_w.length = outLD + 1 + 1 := by simp [Δ_w, hLj_len]
            have hLextJw : LExtends Δ_j Δ_w := PassFlatKit.LvlExtends.cons_right _ Δ_j
            have hLw : LEnvWf Γ' Δ Δ_w inLD Δ_w.length inLE :=
              hLj.ext (PassFlatKit.LvlExtends.refl Γ') hLextJw
            have hJe_lt : outLD + 1 < Δ_w.length := by rw [hLw_len]; omega
            have hJe_get : listGet? Δ_w (Δ_w.length - 1 - (outLD + 1)) =
                some (exitSig hdr hMasks xsMask ts) := by
              rw [hLw_len, show outLD + 1 + 1 - 1 - (outLD + 1) = 0 by omega]; rfl
            dsimp only [TFlat.wfCheck, TBlocks.wfCheck, pushTypes]
            simp only [Bool.and_eq_true, Bool.and_true]
            refine ⟨?_, ?_⟩
            · cases hp : hdrPeelFlat dir false hdr hMasks _ hdrBody _ _ with
              | none => rfl
              | some res =>
                rcases res with ⟨arm, iv', ie'⟩
                let Γ_ex := pushTypes (exitSig hdr hMasks xsMask ts) Γ'
                have hpar := hV.2.1 ▸ LevelsWf.of_pushTypes (exitSig hdr hMasks xsMask ts) Γ'
                have hxt := LevelsWf.splitTail hdr hMasks hpar
                have hVext : VEnvWf Γ Γ_ex inVD
                    (outVD + (exitSig hdr hMasks xsMask ts).length) inVE := by
                  have hlen : Γ_ex.length = outVD + (exitSig hdr hMasks xsMask ts).length := by
                    rw [length_pushTypes, hV.2.1]
                  rw [← hlen]
                  exact (hV.2.1 ▸ hV).extend_out
                    (PassFlatKit.LvlExtends.pushTypes_right (exitSig hdr hMasks xsMask ts) Γ')
                have hVex := hVext.push_widen ts xsMask _ hxt
                obtain ⟨Γ_out, harmwf, hVarm⟩ :=
                  hdrPeelFlat_wfCheck dir false hdr hMasks _ hp hb.2 hVex hpar
                have hLex := ((hLw_len ▸ hLw.cons (ts := ts) .dead trivial).push_Vout _).cons
                  (ts := tsJoin)
                  (.expand fun od ld ja =>
                    .jump (idxLabel ld outLD)
                      (idxArgs od (LoopRotate.tupAppend
                        (tupSelectArgs ts joinMask (optVarsToArgs
                          (tupWiden ts xsMask (splitTail hdr hMasks
                            (Tup.levels (exitSig hdr hMasks xsMask ts) outVD))))) ja)))
                  (mkJoinWf hLextJw (checkArgs_optVarsToArgs_tupWiden ts xsMask _ hxt))
                exact ih_exit arm hVarm hLex harmwf
            · rw [← hLw_len]
              refine emitWf hLextJw hLw
                (fun J_rot curVD curLD args =>
                  let inLE_h := (inLE.insert inLD ⟨ts, .dead⟩).insert (inLD + 1)
                    ⟨tsJoin, .expand fun od ld ja =>
                      .jump (idxLabel ld outLD)
                        (idxArgs od (LoopRotate.tupAppend (tupSelectArgs ts joinMask args) ja))⟩
                  hdrEmitFlat (tailC := ts) (tailX := filterTys ts xsMask)
                    dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks hdrBody
                    (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                    (inLD + 2) inLE_h curVD curLD
                    (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                    (fun _ _ _ od exArgs =>
                      .jump (idxLabel curLD (outLD + 1)) (idxArgs od exArgs)))
                fun Δ_loop J_rot hLextL hJr_lt hJr_get Γc Δc args hVext hLext hargs => ?_
              have hVc := ((hV.2.1 ▸ hV).extend_out hVext).push_someArgs args hargs
              have hLc := ((hLw.ext hVext (hLextL.trans hLext)).cons (ts := ts) .dead trivial).cons
                (ts := tsJoin)
                (.expand fun od ld ja =>
                  .jump (idxLabel ld outLD)
                    (idxArgs od (LoopRotate.tupAppend (tupSelectArgs ts joinMask args) ja)))
                (mkJoinWf (hLextJw.trans (hLextL.trans hLext)) hargs)
              refine hdrEmitFlat_wfCheck dir args (tupSelectArgs ts xsMask args)
                hdr contMasks hMasks
                hdrBody hVc hLc hb.2 hargs (checkArgs_tupSelectArgs ts xsMask hargs) _ _
                (fun Γ2 ra _ hra => ?_) (fun _ _ Γ2 _ _ xa _ _ _ hxa => ?_)
              · dsimp only [TFlat.wfCheck, idxLabel]
                have hlt' : J_rot < Δc.length := Nat.lt_of_lt_of_le hJr_lt hLext.1
                have hget' : listGet? Δc (Δc.length - 1 - J_rot) = some (rotSig hdr contMasks ts) :=
                  (hLext.2 J_rot hJr_lt).trans hJr_get
                simp only [hlt', ↓reduceIte, hget', listTyDecEq_self_isTrue, Bool.true_and]
                exact hra
              · dsimp only [TFlat.wfCheck, idxLabel]
                have hLextAll := hLextL.trans hLext
                have hlt' : outLD + 1 < Δc.length := Nat.lt_of_lt_of_le hJe_lt hLextAll.1
                have hget' : listGet? Δc (Δc.length - 1 - (outLD + 1)) =
                    some (exitSig hdr hMasks xsMask ts) :=
                  (hLextAll.2 (outLD + 1) hJe_lt).trans hJe_get
                simp only [hlt', ↓reduceIte, hget', listTyDecEq_self_isTrue, Bool.true_and]
                exact hxa
  | _ => rfl

private theorem rewriteRotWithFlat_wfCheck {rs : List Ty} :
    (allowHdr : Bool) → (plan : RotPlan) → (tf : TFlat rs) →
    {Γ Γ' : List Ty} → {Δ Δ' : List (List Ty)} → {inVD outVD inLD outLD : Nat} →
    {inVE : Trie ((t : Ty) × OptArg K t)} → {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)} →
    VEnvWf Γ Γ' inVD outVD inVE → LEnvWf Γ' Δ Δ' inLD outLD inLE → tf.wfCheck Γ Δ = true →
    (rewriteRotWithFlat allowHdr plan tf inVD inVE inLD inLE outVD outLD).wfCheck Γ' Δ' = true
  | _, .leaf, tf, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => flatExprFlat_wfCheck tf hV hL hwf
  | allowHdr, .letP p, tf, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    cases tf with
    | let_ op k =>
      rename_i ts
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [rewriteRotWithFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
      exact ⟨checkArgs_flatOpt_resolve hV hwf.1,
        rewriteRotWithFlat_wfCheck allowHdr p k (hV.push_fresh ts) (hL.push_Vout ts) hwf.2⟩
    | _ => rfl
  | allowHdr, .loadP p, tf, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    cases tf with
    | roAddr _ k | fnAddr _ k =>
      exact rewriteRotWithFlat_wfCheck allowHdr p k
        (by simpa [Tup.levels, someVarsToOpt, pushTypes, insertTupEnv] using hV.push_fresh [i64])
        (by simpa [pushTypes] using hL.push_Vout [i64]) hwf
    | load t _ k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [rewriteRotWithFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
      exact ⟨checkArg_flatOpt_resolve hV hwf.1,
        rewriteRotWithFlat_wfCheck allowHdr p k
          (by simpa [Tup.levels, someVarsToOpt, pushTypes, insertTupEnv] using hV.push_fresh [t])
          (by simpa [pushTypes] using hL.push_Vout [t]) hwf.2⟩
    | _ => rfl
  | allowHdr, .storeP p, tf, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    cases tf with
    | store _ _ k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [rewriteRotWithFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
      exact ⟨⟨checkArg_flatOpt_resolve hV hwf.1.1, checkArg_flatOpt_resolve hV hwf.1.2⟩,
        rewriteRotWithFlat_wfCheck allowHdr p k hV hL hwf.2⟩
    | _ => rfl
  | allowHdr, .callP p, tf, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    cases tf with
    | call _ bs _ k _ =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [rewriteRotWithFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
      exact ⟨checkArgs_flatOpt_resolve hV hwf.1,
        rewriteRotWithFlat_wfCheck allowHdr p k (hV.push_fresh bs) (hL.push_Vout bs) hwf.2⟩
    | callTable _ bs _ _ k | callInd _ bs _ k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [rewriteRotWithFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
      exact ⟨⟨checkArg_flatOpt_resolve hV hwf.1.1, checkArgs_flatOpt_resolve hV hwf.1.2⟩,
        rewriteRotWithFlat_wfCheck allowHdr p k (hV.push_fresh bs) (hL.push_Vout bs) hwf.2⟩
    | _ => rfl
  | allowHdr, .jnzP tp ep, tf, Γ, Γ', Δ, Δ', inVD, outVD, _, outLD, inVE, _, hV, hL, hwf => by
    cases tf with
    | jnz _ t e =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [rewriteRotWithFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
      exact ⟨⟨checkArg_flatOpt_resolve hV hwf.1.1,
        rewriteRotWithFlat_wfCheck allowHdr tp t hV hL hwf.1.2⟩,
        rewriteRotWithFlat_wfCheck allowHdr ep e hV hL hwf.2⟩
    | stackalloc _ _ ts body k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [rewriteRotWithFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
      have hVb : VEnvWf (i64 :: Γ) (i64 :: Γ') (inVD + 1) (outVD + 1)
          (inVE.insert inVD ⟨i64, some (.var outVD)⟩) := by
        simpa [Tup.levels, someVarsToOpt, pushTypes, insertTupEnv] using hV.push_fresh [i64]
      have hL0 : LEnvWf (rs := rs) (i64 :: Γ') [] [ts] 0 1 .empty :=
        ⟨rfl, rfl, fun _ _ h0 _ => absurd h0 (Nat.not_lt_zero _)⟩
      have hLb := hL0.cons (.keep 0) ⟨Nat.zero_lt_one, rfl⟩
      exact ⟨rewriteRotWithFlat_wfCheck false tp body hVb hLb hwf.1,
        rewriteRotWithFlat_wfCheck allowHdr ep k (hV.push_fresh ts) (hL.push_Vout ts) hwf.2⟩
    | jump j args =>
      rename_i ts
      cases tp with
      | leaf =>
        cases ep with
        | leaf =>
          dsimp only [rewriteRotWithFlat]
          cases allowHdr
          · rfl
          · dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
            have hargs := checkArgs_flatOpt_resolve hV hwf.2
            cases hget : listGet? Δ j with
            | none => simp [hget] at hwf
            | some ts' =>
              have hjlt : j < Δ.length := PassFlatKit.listGet?_lt_length hget
              rw [hget] at hwf
              have hts : ts' = ts := by
                have h1 := hwf.1; dsimp only at h1
                cases hdec : listTyDecEq ts' ts with
                | isTrue heq => exact heq | isFalse _ => rw [hdec] at h1; cases h1
              subst hts
              obtain ⟨p, hfP, hp⟩ := hL.2.2 ts' j hjlt hget
              dsimp only [resolveLabel]; rw [hfP]; dsimp only; rw [PassFlatKit.castListTy_self]
              cases p with
              | keep outLbl =>
                dsimp only [idxLabel]; simp only [hp.1, ↓reduceIte]
                dsimp only [TFlat.wfCheck]
                simp only [hp.2, listTyDecEq_self_isTrue, Bool.true_and]
                exact hargs
              | expand _ =>
                have hVeq := hV.2.1; have hLeq := hL.2.1; rw [← hVeq] at hargs
                rw [← hVeq, ← hLeq]
                exact hp Γ' Δ' _ (PassFlatKit.LvlExtends.refl Γ')
                  (PassFlatKit.LvlExtends.refl Δ') hargs
              | expandOrKeep _ lHdr =>
                dsimp only [idxLabel]; simp only [hp.1.1, ↓reduceIte]
                dsimp only [TFlat.wfCheck]
                simp only [hp.1.2, listTyDecEq_self_isTrue, Bool.true_and]
                exact hargs
              | dead => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | allowHdr, .groupKeep bsP kP, tf, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    cases tf with
    | group bs k =>
      rename_i sig
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [rewriteRotWithFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
      exact ⟨rewriteKeepBFlat_wfCheck allowHdr bsP bs hV (LEnvWf.push_keep sig hL) hwf.1,
        rewriteRotWithFlat_wfCheck allowHdr kP k hV (LEnvWf.push_keep sig hL) hwf.2⟩
    | _ => rfl
  | allowHdr, .groupRot dir hdr contMasks exitMode contP exitP entryP, tf,
      Γ, Γ', Δ, Δ', inVD, outVD, inLD, outLD, inVE, inLE, hV, hL, hwf => by
    cases tf with
    | group bs k =>
      dsimp only [rewriteRotWithFlat]
      cases bs with
      | nil => rfl
      | cons b bs' =>
        rename_i ts _
        cases bs' with
        | cons _ _ => rfl
        | nil =>
          dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
          obtain ⟨hb, _⟩ := wf_cons hwf.1
          have emitWf {Δ_l : List (List Ty)} (hL_l : LEnvWf Γ' Δ Δ_l inLD Δ_l.length inLE)
              (mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs)
              (hmk : ∀ (Δ_loop : List (List Ty)) (J_rot : Nat),
                LExtends Δ_l Δ_loop → J_rot < Δ_loop.length →
                listGet? Δ_loop (Δ_loop.length - 1 - J_rot) = some (rotSig hdr contMasks ts) →
                ∀ Γc Δc args, VExtends Γ' Γc → LExtends Δ_loop Δc →
                  checkArgs Γc (idxArgs Γc.length args) = true →
                  (mkHdrCont J_rot Γc.length Δc.length args).wfCheck Γc Δc = true) :
              (if isPartialMasks hdr contMasks then
                let J_rot := Δ_l.length; let J_hdr := Δ_l.length + 1; let outLD' := Δ_l.length + 2
                let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
                let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
                let xs := splitTail hdr contMasks rotParams
                let b0 := match hdrPeelFlat dir true hdr contMasks rotParams b
                    (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
                  | some (arm, iv', ie') =>
                    rewriteRotWithFlat true contP arm iv' ie'
                      (inLD + 1) (inLE.insert inLD ⟨ts, .expandOrKeep (mkHdrCont J_rot) J_hdr⟩)
                      outVD_b0 outLD'
                  | none => .hlt
                let b1 := mkHdrCont J_rot (outVD + ts.length) outLD'
                  (toArgTup (Tup.levels ts outVD))
                TFlat.group (sig := [rotSig hdr contMasks ts, ts]) (.cons b0 (.cons b1 .nil))
                  (rewriteRotWithFlat allowHdr entryP k inVD inVE
                    (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩) outVD outLD')
              else
                let J_rot := Δ_l.length; let outLD' := Δ_l.length + 1
                let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
                let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
                let xs := splitTail hdr contMasks rotParams
                let b0 := match hdrPeelFlat dir true hdr contMasks rotParams b
                    (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
                  | some (arm, iv', ie') =>
                    rewriteRotWithFlat allowHdr contP arm iv' ie'
                      (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩)
                      outVD_b0 outLD'
                  | none => .hlt
                TFlat.group (sig := [rotSig hdr contMasks ts]) (.cons b0 .nil)
                  (rewriteRotWithFlat allowHdr entryP k inVD inVE
                    (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩)
                    outVD outLD')).wfCheck
                Γ' Δ_l = true := by
            split
            · let Δ_loop := ts :: rotSig hdr contMasks ts :: Δ_l
              have hLext2 : LExtends Δ_l Δ_loop :=
                (PassFlatKit.LvlExtends.cons_right _ Δ_l).trans
                  (PassFlatKit.LvlExtends.cons_right _ _)
              have hlen2 : Δ_loop.length = Δ_l.length + 2 := by simp [Δ_loop]
              have hJr_lt : Δ_l.length < Δ_loop.length := by rw [hlen2]; omega
              have hJr_get : listGet? Δ_loop (Δ_loop.length - 1 - Δ_l.length) =
                  some (rotSig hdr contMasks ts) := by
                rw [hlen2, show Δ_l.length + 2 - 1 - Δ_l.length = 1 by omega]; rfl
              have hJh_lt : Δ_l.length + 1 < Δ_loop.length := by rw [hlen2]; omega
              have hJh_get : listGet? Δ_loop (Δ_loop.length - 1 - (Δ_l.length + 1)) = some ts := by
                rw [hlen2, show Δ_l.length + 2 - 1 - (Δ_l.length + 1) = 0 by omega]; rfl
              have hL_loop : LEnvWf Γ' Δ Δ_loop inLD (Δ_l.length + 2) inLE := by
                simpa [hlen2] using hL_l.ext (PassFlatKit.LvlExtends.refl Γ') hLext2
              have hL_ek := hL_loop.cons (.expandOrKeep (mkHdrCont Δ_l.length) (Δ_l.length + 1))
                ⟨⟨hlen2 ▸ hJh_lt, hlen2 ▸ hJh_get⟩, hmk Δ_loop Δ_l.length hLext2 hJr_lt hJr_get⟩
              have hL_ex := hL_loop.cons (.expand (mkHdrCont Δ_l.length))
                (hmk Δ_loop Δ_l.length hLext2 hJr_lt hJr_get)
              dsimp only [TFlat.wfCheck, TBlocks.wfCheck, pushTypes]
              simp only [Bool.and_eq_true, Bool.and_true]
              refine ⟨⟨?_, ?_⟩, rewriteRotWithFlat_wfCheck allowHdr entryP k hV hL_ex hwf.2⟩
              · cases hp : hdrPeelFlat dir true hdr contMasks _ b _ _ with
                | none => rfl
                | some res =>
                  rcases res with ⟨arm, iv', ie'⟩
                  let Γ_b0 := pushTypes (rotSig hdr contMasks ts) Γ'
                  have hpar := hV.2.1 ▸ LevelsWf.of_pushTypes (rotSig hdr contMasks ts) Γ'
                  have hVext : VEnvWf Γ Γ_b0 inVD
                      (outVD + (rotSig hdr contMasks ts).length) inVE := by
                    have hlen : Γ_b0.length = outVD + (rotSig hdr contMasks ts).length := by
                      rw [length_pushTypes, hV.2.1]
                    rw [← hlen]
                    exact (hV.2.1 ▸ hV).extend_out
                      (PassFlatKit.LvlExtends.pushTypes_right (rotSig hdr contMasks ts) Γ')
                  have hVb0 := hVext.push_someVars _ (LevelsWf.splitTail hdr contMasks hpar)
                  obtain ⟨Γ_out, harmwf, hVarm⟩ :=
                    hdrPeelFlat_wfCheck dir true hdr contMasks _ hp hb hVb0 hpar
                  exact rewriteRotWithFlat_wfCheck true contP arm hVarm (hL_ek.push_Vout _) harmwf
              · have hlen1 : (pushTypes ts Γ').length = outVD + ts.length := by
                  rw [length_pushTypes, hV.2.1]
                have hargs1 := (hV.2.1 ▸ LevelsWf.of_pushTypes ts Γ').toArgTup_checkArgs
                simpa [hlen1, hlen2] using
                  hmk Δ_loop Δ_l.length hLext2 hJr_lt hJr_get (pushTypes ts Γ') Δ_loop
                    (toArgTup (Tup.levels ts outVD)) (PassFlatKit.LvlExtends.pushTypes_right ts Γ')
                    (PassFlatKit.LvlExtends.refl Δ_loop) hargs1
            · let Δ_loop := rotSig hdr contMasks ts :: Δ_l
              have hLext1 : LExtends Δ_l Δ_loop := PassFlatKit.LvlExtends.cons_right _ Δ_l
              have hlen1 : Δ_loop.length = Δ_l.length + 1 := by simp [Δ_loop]
              have hJr_lt : Δ_l.length < Δ_loop.length := by rw [hlen1]; omega
              have hJr_get : listGet? Δ_loop (Δ_loop.length - 1 - Δ_l.length) =
                  some (rotSig hdr contMasks ts) := by
                rw [hlen1, show Δ_l.length + 1 - 1 - Δ_l.length = 0 by omega]; rfl
              have hL_loop : LEnvWf Γ' Δ Δ_loop inLD (Δ_l.length + 1) inLE := by
                simpa [hlen1] using hL_l.ext (PassFlatKit.LvlExtends.refl Γ') hLext1
              have hL_ex := hL_loop.cons (.expand (mkHdrCont Δ_l.length))
                (hmk Δ_loop Δ_l.length hLext1 hJr_lt hJr_get)
              dsimp only [TFlat.wfCheck, TBlocks.wfCheck, pushTypes]
              simp only [Bool.and_eq_true, Bool.and_true]
              refine ⟨?_, rewriteRotWithFlat_wfCheck allowHdr entryP k hV hL_ex hwf.2⟩
              cases hp : hdrPeelFlat dir true hdr contMasks _ b _ _ with
              | none => rfl
              | some res =>
                rcases res with ⟨arm, iv', ie'⟩
                let Γ_b0 := pushTypes (rotSig hdr contMasks ts) Γ'
                have hpar := hV.2.1 ▸ LevelsWf.of_pushTypes (rotSig hdr contMasks ts) Γ'
                have hVext : VEnvWf Γ Γ_b0 inVD
                    (outVD + (rotSig hdr contMasks ts).length) inVE := by
                  have hlen : Γ_b0.length = outVD + (rotSig hdr contMasks ts).length := by
                    rw [length_pushTypes, hV.2.1]
                  rw [← hlen]
                  exact (hV.2.1 ▸ hV).extend_out
                    (PassFlatKit.LvlExtends.pushTypes_right (rotSig hdr contMasks ts) Γ')
                have hVb0 := hVext.push_someVars _ (LevelsWf.splitTail hdr contMasks hpar)
                obtain ⟨Γ_out, harmwf, hVarm⟩ :=
                  hdrPeelFlat_wfCheck dir true hdr contMasks _ hp hb hVb0 hpar
                exact rewriteRotWithFlat_wfCheck allowHdr contP arm hVarm (hL_ex.push_Vout _) harmwf
          cases exitMode with
          | inline =>
            have hL0 : LEnvWf Γ' Δ Δ' inLD Δ'.length inLE := hL.2.1 ▸ hL
            rw [← hL.2.1]
            refine emitWf hL0
              (fun J_rot curVD curLD args =>
                hdrEmitFlat (tailC := ts) (tailX := ts) dir args args hdr contMasks [] b
                  (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                  (inLD + 1) (inLE.insert inLD ⟨ts, .dead⟩) curVD curLD
                  (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                  (fun ex iv ie od _ =>
                    rewriteRotWithFlat allowHdr exitP ex iv ie
                      (inLD + 1) (inLE.insert inLD ⟨ts, .dead⟩) od curLD))
              fun Δ_loop J_rot hLextL hJr_lt hJr_get Γc Δc args hVext hLext hargs => ?_
            have hVc := ((hV.2.1 ▸ hV).extend_out hVext).push_someArgs args hargs
            have hLc := (hL0.ext hVext (hLextL.trans hLext)).cons (ts := ts) .dead trivial
            refine hdrEmitFlat_wfCheck dir args args hdr contMasks [] b hVc hLc hb hargs hargs _ _
              (fun Γ2 ra _ hra => ?_) (fun ex _ Γ2 _ _ _ hV2 hVx hex _ => ?_)
            · dsimp only [TFlat.wfCheck, idxLabel]
              have hlt' : J_rot < Δc.length := Nat.lt_of_lt_of_le hJr_lt hLext.1
              have hget' : listGet? Δc (Δc.length - 1 - J_rot) = some (rotSig hdr contMasks ts) :=
                (hLext.2 J_rot hJr_lt).trans hJr_get
              simp only [hlt', ↓reduceIte, hget', listTyDecEq_self_isTrue, Bool.true_and]; exact hra
            · exact rewriteRotWithFlat_wfCheck allowHdr exitP ex hVx
                (hLc.ext hV2 (PassFlatKit.LvlExtends.refl Δc)) hex
          | wrap xsMask hMasks =>
            let Δ_w := exitSig hdr hMasks xsMask ts :: Δ'
            have hLw_len : Δ_w.length = outLD + 1 := by simp [Δ_w, hL.2.1]
            have hL0 : LEnvWf Γ' Δ Δ' inLD Δ'.length inLE := hL.2.1 ▸ hL
            have hLw : LEnvWf Γ' Δ Δ_w inLD Δ_w.length inLE :=
              hL0.ext (PassFlatKit.LvlExtends.refl Γ') (PassFlatKit.LvlExtends.cons_right _ Δ')
            have hJe_lt : outLD < Δ_w.length := by rw [hLw_len]; omega
            have hJe_get : listGet? Δ_w (Δ_w.length - 1 - outLD) =
                some (exitSig hdr hMasks xsMask ts) := by
              rw [hLw_len, show outLD + 1 - 1 - outLD = 0 by omega]; rfl
            dsimp only [TFlat.wfCheck, TBlocks.wfCheck, pushTypes]
            simp only [Bool.and_eq_true, Bool.and_true]
            refine ⟨?_, ?_⟩
            · cases hp : hdrPeelFlat dir false hdr hMasks _ b _ _ with
              | none => rfl
              | some res =>
                rcases res with ⟨arm, iv', ie'⟩
                let Γ_ex := pushTypes (exitSig hdr hMasks xsMask ts) Γ'
                have hpar := hV.2.1 ▸ LevelsWf.of_pushTypes (exitSig hdr hMasks xsMask ts) Γ'
                have hVext : VEnvWf Γ Γ_ex inVD
                    (outVD + (exitSig hdr hMasks xsMask ts).length) inVE := by
                  have hlen : Γ_ex.length = outVD + (exitSig hdr hMasks xsMask ts).length := by
                    rw [length_pushTypes, hV.2.1]
                  rw [← hlen]
                  exact (hV.2.1 ▸ hV).extend_out
                    (PassFlatKit.LvlExtends.pushTypes_right (exitSig hdr hMasks xsMask ts) Γ')
                have hVex := hVext.push_widen ts xsMask _ (LevelsWf.splitTail hdr hMasks hpar)
                obtain ⟨Γ_out, harmwf, hVarm⟩ :=
                  hdrPeelFlat_wfCheck dir false hdr hMasks _ hp hb hVex hpar
                exact rewriteRotWithFlat_wfCheck allowHdr exitP arm hVarm
                  ((hLw_len ▸ hLw.cons (ts := ts) .dead trivial).push_Vout _) harmwf
            · rw [← hLw_len]
              refine emitWf hLw
                (fun J_rot curVD curLD args =>
                  hdrEmitFlat (tailC := ts) (tailX := filterTys ts xsMask)
                    dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks b
                    (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                    (inLD + 1) (inLE.insert inLD ⟨ts, .dead⟩) curVD curLD
                    (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                    (fun _ _ _ od exArgs => .jump (idxLabel curLD outLD) (idxArgs od exArgs)))
                fun Δ_loop J_rot hLextL hJr_lt hJr_get Γc Δc args hVext hLext hargs => ?_
              have hVc := ((hV.2.1 ▸ hV).extend_out hVext).push_someArgs args hargs
              have hLc := (hLw.ext hVext (hLextL.trans hLext)).cons (ts := ts) .dead trivial
              refine hdrEmitFlat_wfCheck dir args (tupSelectArgs ts xsMask args)
                hdr contMasks hMasks b
                hVc hLc hb hargs (checkArgs_tupSelectArgs ts xsMask hargs) _ _
                (fun Γ2 ra _ hra => ?_) (fun _ _ Γ2 _ _ xa _ _ _ hxa => ?_)
              · dsimp only [TFlat.wfCheck, idxLabel]
                have hlt' : J_rot < Δc.length := Nat.lt_of_lt_of_le hJr_lt hLext.1
                have hget' : listGet? Δc (Δc.length - 1 - J_rot) = some (rotSig hdr contMasks ts) :=
                  (hLext.2 J_rot hJr_lt).trans hJr_get
                simp only [hlt', ↓reduceIte, hget', listTyDecEq_self_isTrue, Bool.true_and]
                exact hra
              · dsimp only [TFlat.wfCheck, idxLabel]
                have hLextAll := hLextL.trans hLext
                have hlt' : outLD < Δc.length := Nat.lt_of_lt_of_le hJe_lt hLextAll.1
                have hget' : listGet? Δc (Δc.length - 1 - outLD) =
                    some (exitSig hdr hMasks xsMask ts) :=
                  (hLextAll.2 outLD hJe_lt).trans hJe_get
                simp only [hlt', ↓reduceIte, hget', listTyDecEq_self_isTrue, Bool.true_and]
                exact hxa
    | _ => rfl
  | allowHdr, .groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP, tf,
      _, _, _, _, _, _, _, _, _, _, hV, hL, hwf =>
    groupRotJoin_wfCheck allowHdr dir hdr contMasks exitMode joinMask joinP contP exitP entryP
      (rewriteRotWithFlat_wfCheck allowHdr joinP) (fun a => rewriteRotWithFlat_wfCheck a contP)
      (rewriteRotWithFlat_wfCheck allowHdr exitP) (rewriteRotWithFlat_wfCheck allowHdr entryP)
      tf hV hL hwf
where
  rewriteKeepBFlat_wfCheck (allowHdr : Bool) : (ps : List RotPlan) →
      {sig : List (List Ty)} → (tb : TBlocks rs sig) →
      {Γ Γ' : List Ty} → {Δ Δ' : List (List Ty)} → {inVD outVD inLD outLD : Nat} →
      {inVE : Trie ((t : Ty) × OptArg K t)} → {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)} →
      VEnvWf Γ Γ' inVD outVD inVE → LEnvWf Γ' Δ Δ' inLD outLD inLE → tb.wfCheck Γ Δ = true →
      (rewriteRotWithFlat.rewriteKeepBFlat allowHdr ps tb inVD inVE inLD inLE outVD outLD).wfCheck
        Γ' Δ' = true
    | [], _, tb, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => flatBlocksFlat_wfCheck tb hV hL hwf
    | _ :: _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
    | p :: ps, _, .cons (ts := ts) b bs, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      dsimp only [rewriteRotWithFlat.rewriteKeepBFlat, TBlocks.wfCheck]
      simp only [Bool.and_eq_true]
      exact ⟨rewriteRotWithFlat_wfCheck allowHdr p b (hV.push_fresh ts) (hL.push_Vout ts) hb,
        rewriteKeepBFlat_wfCheck allowHdr ps bs hV hL hbs⟩


theorem rewriteRotWithFlat_wfCheck_top {as rs : List Ty} (plan : RotPlan) (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (rewriteRotWithFlat false plan tf as.length
      (insertTupEnv 0 .empty (someVarsToOpt (Tup.levels as 0))) 0 .empty as.length 0).wfCheck
      (pushTypes as []) [] = true :=
  rewriteRotWithFlat_wfCheck false plan tf (VEnvWf.init as)
    ⟨rfl, rfl, fun _ _ h0 _ => absurd h0 (Nat.not_lt_zero _)⟩ hwf

theorem loopRotateFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (cfg : RotConfig := defaultRotConfig) (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (loopRotateFlat as tf cfg).wfCheck (pushTypes as []) [] = true := by
  dsimp only [loopRotateFlat]
  split
  · split
    · exact rewriteRotWithFlat_wfCheck false _ tf (VEnvWf.init as)
        ⟨rfl, rfl, fun _ _ h0 _ => absurd h0 (Nat.not_lt_zero _)⟩ hwf
    · exact hwf
  · exact hwf

end RotImpl
end LeanQbe.T
